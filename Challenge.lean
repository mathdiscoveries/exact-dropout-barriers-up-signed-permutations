/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Matrix

/-!
# Exact dropout loss barriers between deep linear networks: the statements

A deep linear network with `L ≥ 2` hidden layers learns the identity map of `ℝ^d` while the units of
its hidden layers are multiplied by random masks. This file determines the least peak loss along a
path between any two weight tuples, when the second may be replaced by a hidden signed permutation of
itself. Sections 1 to 6 are the definitions. Section 7 states the main theorem, and Section 8 states
the theorems around it.

Layers are numbered from `0`. So the hidden layer `j + 1` of the written text is `j : Fin L` here, with
width `n j` and mask variance `a j`.
-/

@[expose] public section

namespace ExactDropoutLossBarriersBetweenArbitraryDeep

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder

universe u

noncomputable section

/-! ## 1. The network and its loss -/

/-- The data of the problem: the number `L ≥ 2` of hidden layers, the input and output dimension
`d ≥ 2`, the hidden widths `n j ≥ 2`, and the mask variances `a j > 0`. -/
structure Network where
  /-- The number of hidden layers. -/
  L : ℕ
  /-- The dimension of the input and of the output. -/
  d : ℕ
  /-- The widths of the hidden layers. -/
  n : Fin L → ℕ
  /-- The variances of the masks. -/
  a : Fin L → ℝ
  two_le_L : 2 ≤ L
  two_le_d : 2 ≤ d
  two_le_n : ∀ j, 2 ≤ n j
  a_pos : ∀ j, 0 < a j

/-- The layer sizes with the input in front: `dim 0 = d`, and `dim (j + 1) = n j` for the hidden layer
`j`. -/
abbrev Network.dim (N : Network) : Fin (N.L + 1) → ℕ :=
  Fin.cons N.d N.n

/-- The weight space. A tuple `W` has a hidden weight `W.1 j` of size `n j × dim j` for each hidden
layer `j`, where `dim j` is the size of the layer before it, and an output weight `W.2` of size
`d × dim L`. It carries the product topology, which is that of the Euclidean space of all entries. -/
abbrev Weights (N : Network) : Type :=
  (∀ j : Fin N.L, Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.castSucc)) ℝ) ×
    Matrix (Fin N.d) (Fin (N.dim (Fin.last N.L))) ℝ

/-- The matrix `W_{L+1} D_L W_L ⋯ D_1 W_1` of the masked network, where `D_j` is the diagonal matrix with
the entries `D j`. With all entries of `D` equal to `1` it is the unmasked product. -/
def maskedProduct (N : Network) (D : ∀ j : Fin N.L, Fin (N.n j) → ℝ) (W : Weights N) :
    Matrix (Fin N.d) (Fin N.d) ℝ :=
  W.2 * Fin.induction (motive := fun j => Matrix (Fin (N.dim j)) (Fin N.d) ℝ)
    (1 : Matrix (Fin N.d) (Fin N.d) ℝ)
    (fun j Y => (Matrix.diagonal (D j) :
      Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ) * (W.1 j * Y)) (Fin.last N.L)

/-- The moment conditions on the random masks `ξ j ω i` (layer `j`, unit `i`): the layers are independent,
the entries are square integrable with mean `1`, the entries of layer `j` have variance `a j`, and two
different entries of one layer are uncorrelated. -/
structure IsMaskFamily (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  layers_independent : iIndepFun ξ μ
  square_integrable : ∀ j i, MemLp (fun ω => ξ j ω i) 2 μ
  mean_one : ∀ j i, ∫ ω, ξ j ω i ∂μ = 1
  variance : ∀ j i, ∫ ω, (ξ j ω i - 1) ^ 2 ∂μ = N.a j
  uncorrelated : ∀ j i i', i ≠ i' → ∫ ω, (ξ j ω i - 1) * (ξ j ω i' - 1) ∂μ = 0

/-- Rescaled Bernoulli masks: all entries of all layers are independent random variables, and an entry of
layer `j` is `1 + a j` with probability `1 / (1 + a j)` and `0` with probability `a j / (1 + a j)`. -/
structure IsBernoulliMaskFamily (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  measurable : ∀ j i, Measurable (fun ω => ξ j ω i)
  entries_independent :
    iIndepFun (fun (e : (j : Fin N.L) × Fin (N.n j)) (ω : Ω) => ξ e.1 ω e.2) μ
  probability_kept : ∀ j i, μ {ω | ξ j ω i = 1 + N.a j} = ENNReal.ofReal (1 / (1 + N.a j))
  probability_zero : ∀ j i, μ {ω | ξ j ω i = 0} = ENNReal.ofReal (N.a j / (1 + N.a j))

/-- The loss `R(W) = E ‖W_{L+1} D_L W_L ⋯ D_1 W_1 - I_d‖²`, where the squared Frobenius norm is the sum
of the squares of the entries. -/
def loss (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (W : Weights N) : ℝ :=
  ∫ ω, ∑ i, ∑ k,
    (maskedProduct N (fun j => ξ j ω) W i k - (1 : Matrix (Fin N.d) (Fin N.d) ℝ) i k) ^ 2 ∂μ

/-! ## 2. Hidden signed permutations and paths -/

/-- The signed permutation matrix with the entry `s i` at `(i, σ i)` and `0` elsewhere. -/
def signedPermMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤˣ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => if σ i = k then ((s i : ℤ) : ℝ) else 0

/-- A hidden symmetry: a permutation and a choice of signs for the units of every hidden layer. -/
abbrev HiddenSymmetry (N : Network) : Type :=
  ∀ j : Fin N.L, Equiv.Perm (Fin (N.n j)) × (Fin (N.n j) → ℤˣ)

/-- The matrices `P_j` of a hidden symmetry, with the identity matrix at the input. -/
def symmetryMatrix (N : Network) (P : HiddenSymmetry N) (j : Fin (N.L + 1)) :
    Matrix (Fin (N.dim j)) (Fin (N.dim j)) ℝ :=
  Fin.cases (motive := fun j => Matrix (Fin (N.dim j)) (Fin (N.dim j)) ℝ)
    (1 : Matrix (Fin N.d) (Fin N.d) ℝ) (fun j => signedPermMatrix (P j).1 (P j).2) j

/-- The action `(P W)_j = P_j W_j P_{j-1}ᵀ`, with the identity matrix at the input and at the output. -/
def act (N : Network) (P : HiddenSymmetry N) (W : Weights N) : Weights N :=
  (fun j => symmetryMatrix N P j.succ * W.1 j * (symmetryMatrix N P j.castSucc).transpose,
    W.2 * (symmetryMatrix N P (Fin.last N.L)).transpose)

/-- `x` is the maximum of the loss along the path `γ`. -/
def IsPathPeak (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) {W W' : Weights N} (γ : Path W W') (x : ℝ) : Prop :=
  IsGreatest (Set.range fun s => loss N μ ξ (γ s)) x

/-- The height `H(W, W')`: the infimum of the maxima of the loss along the continuous paths in the whole
weight space from `W` to a hidden signed permutation `P W'` of `W'`, over all `P`. -/
def mergeHeight (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (W W' : Weights N) : ℝ :=
  sInf {x | ∃ (P : HiddenSymmetry N) (γ : Path W (act N P W')), IsPathPeak N μ ξ γ x}

/-- `W` and `W'` are joined at level `h` modulo hidden signed permutations: a path from `W` to some
`P W'` has loss at most `h` at every point. -/
def JoinedModSymm (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (h : ℝ) (W W' : Weights N) : Prop :=
  ∃ (P : HiddenSymmetry N) (γ : Path W (act N P W')), ∀ s, loss N μ ξ (γ s) ≤ h

/-! ## 3. Rank levels -/

/-- The gain `f(x) = ∏_j x_j / (x_j + a_j)`, used for `x_j ≥ 0`. -/
def gain (N : Network) (x : Fin N.L → ℝ) : ℝ := ∏ j, x j / (x j + N.a j)

/-- The largest possible rank `D = min(d, n_1, …, n_L)`. -/
def maxRank (N : Network) : ℕ := sInf (insert N.d (Set.range N.n))

/-- The loss `R_r = d - r f(n/r)` of the family `E_r`, used for `1 ≤ r ≤ D`. -/
def rankLoss (N : Network) (r : ℕ) : ℝ := N.d - r * gain N (fun j => N.n j / r)

/-- The family `E_r`, used for `1 ≤ r ≤ D`. With `c_j = n_j / r` and `g = f(c)`, it consists of the tuples
`W_1 = F_1 Uᵀ`, `W_j = F_j F_{j-1}ᵀ / c_{j-1}` for `2 ≤ j ≤ L`, and `W_{L+1} = g U F_Lᵀ / c_L`, where `U`
has orthonormal columns, and every `F_j` has rows of norm one and satisfies `F_jᵀ F_j = c_j I_r`. The
two `Fin.cases` and `Fin.cons` terms put `U` in the place of `F_0` and `1` in the place of `c_0`. -/
def uniformFamily (N : Network) (r : ℕ) : Set (Weights N) :=
  {W | ∃ (U : Matrix (Fin N.d) (Fin r) ℝ) (F : ∀ j : Fin N.L, Matrix (Fin (N.n j)) (Fin r) ℝ),
    U.transpose * U = 1 ∧
    (∀ j i, ∑ l, F j i l ^ 2 = 1) ∧
    (∀ j, (F j).transpose * F j = ((N.n j : ℝ) / r) • (1 : Matrix (Fin r) (Fin r) ℝ)) ∧
    (∀ j : Fin N.L, W.1 j =
      ((Fin.cons 1 (fun i => (N.n i : ℝ) / r) : Fin (N.L + 1) → ℝ) j.castSucc)⁻¹ •
        (F j * (Fin.cases (motive := fun j => Matrix (Fin (N.dim j)) (Fin r) ℝ) U F
          j.castSucc).transpose)) ∧
    W.2 = (gain N (fun j => N.n j / r) /
        (Fin.cons 1 (fun i => (N.n i : ℝ) / r) : Fin (N.L + 1) → ℝ) (Fin.last N.L)) •
      (U * (Fin.cases (motive := fun j => Matrix (Fin (N.dim j)) (Fin r) ℝ) U F
        (Fin.last N.L)).transpose)}

/-! ## 4. The barrier between rank `k - 1` and rank `k` -/

/-- The equations of the allocation at the parameter `z`, for `k ≥ 2`: in every layer
`0 ≤ t_j ≤ b_j`, `(k - 1) b_j + t_j = n_j` and `t_j (t_j + a_j) = z b_j (b_j + a_j)`. -/
def IsAllocation (N : Network) (k : ℕ) (z : ℝ) (b t : Fin N.L → ℝ) : Prop :=
  ∀ j, 0 ≤ t j ∧ t j ≤ b j ∧ ((k : ℝ) - 1) * b j + t j = N.n j ∧
    t j * (t j + N.a j) = z * (b j * (b j + N.a j))

/-- The pair `(b, t)` that solves `IsAllocation N k z b t`, used for `2 ≤ k` and `0 ≤ z ≤ 1`. By
`barrier_heights` it exists and is unique there for `k ≤ D`. -/
def allocation (N : Network) (k : ℕ) (z : ℝ) : (Fin N.L → ℝ) × (Fin N.L → ℝ) :=
  Classical.epsilon fun q : (Fin N.L → ℝ) × (Fin N.L → ℝ) => IsAllocation N k z q.1 q.2

/-- The gain `G_k(z) = (k - 1) f(b) + f(t)` along the allocations `(b, t)`, used for `0 ≤ z ≤ 1`. -/
def edgeGain (N : Network) (k : ℕ) (z : ℝ) : ℝ :=
  ((k : ℝ) - 1) * gain N (allocation N k z).1 + gain N (allocation N k z).2

/-- The height `H_k = d - min G_k`, with the minimum over `0 ≤ z ≤ 1`. By `barrier_heights` the minimum
is attained for `2 ≤ k ≤ D`. -/
def barrier (N : Network) (k : ℕ) : ℝ := N.d - sInf (edgeGain N k '' Set.Icc 0 1)

/-- The number `B_k = ∑_j a_j / (2 n_j / k + a_j)`, used for `2 ≤ k ≤ D`. By `barrier_heights`, `H_k` is above
both `R_{k-1}` and `R_k` when `B_k < 1`, and equals `R_k` when `B_k ≥ 1`. -/
def strictness (N : Network) (k : ℕ) : ℝ := ∑ j, N.a j / (2 * N.n j / k + N.a j)

/-- The parameter `z_k` in `(0, 1)` with `f(t) = z_k f(b)`, used for `2 ≤ k ≤ D` and `B_k < 1`. By
`barrier_heights` it exists and is unique there. -/
def criticalParameter (N : Network) (k : ℕ) : ℝ :=
  Classical.epsilon fun z : ℝ => z ∈ Set.Ioo (0 : ℝ) 1 ∧
    gain N (allocation N k z).2 = z * gain N (allocation N k z).1

/-- The vector `t^k`, the small part of the allocation at `z_k`. -/
def criticalPoint (N : Network) (k : ℕ) : Fin N.L → ℝ := (allocation N k (criticalParameter N k)).2

/-- The gradient `p^k = ∇f(t^k)`: its entry `j` is the partial derivative of `f` in the direction of the
coordinate `j` at `t^k`. -/
def price (N : Network) (k : ℕ) (j : Fin N.L) : ℝ :=
  fderiv ℝ (gain N) (criticalPoint N k) (Pi.single j 1)

/-! ## 5. The tests on the endpoints -/

/-- A tuple is live if every row of every hidden weight is nonzero. -/
def IsLive (N : Network) (W : Weights N) : Prop := ∀ (j : Fin N.L) i, W.1 j i ≠ 0

/-- The unit `i` of layer `m` has a zero incoming row. This never holds at the input, `m = 0`. -/
def IsZeroUnit (N : Network) (W : Weights N) (m : Fin (N.L + 1)) : Fin (N.dim m) → Prop :=
  Fin.cases (motive := fun m => Fin (N.dim m) → Prop) (fun _ => False) (fun j i => W.1 j i = 0) m

/-- One step of the repair, at the hidden layer `j`, from `X` to `Y`. Nonzero rows of layer `j` stay, and
zero rows of layer `j` are replaced by any nonzero rows. In the next weight, which is a hidden one or
the output weight, the columns of the units of layer `j` with a zero row in `X` become zero. All other
entries stay. -/
def IsRepairStep (N : Network) (j : Fin N.L) (X Y : Weights N) : Prop :=
  (∀ i, (X.1 j i ≠ 0 → Y.1 j i = X.1 j i) ∧ (X.1 j i = 0 → Y.1 j i ≠ 0)) ∧
  (∀ l : Fin N.L, l ≠ j → ∀ i k,
    (l.castSucc = j.succ ∧ IsZeroUnit N X l.castSucc k → Y.1 l i k = 0) ∧
    (¬ (l.castSucc = j.succ ∧ IsZeroUnit N X l.castSucc k) → Y.1 l i k = X.1 l i k)) ∧
  (∀ i k,
    (Fin.last N.L = j.succ ∧ IsZeroUnit N X (Fin.last N.L) k → Y.2 i k = 0) ∧
    (¬ (Fin.last N.L = j.succ ∧ IsZeroUnit N X (Fin.last N.L) k) → Y.2 i k = X.2 i k))

/-- `V` results from `W` by the sequential repair: one step at every hidden layer, in increasing order.
The nonzero rows that replace zero rows are free choices. -/
def IsRepair (N : Network) (W V : Weights N) : Prop :=
  ∃ X : Fin (N.L + 1) → Weights N, X 0 = W ∧ X (Fin.last N.L) = V ∧
    ∀ j : Fin N.L, IsRepairStep N j (X j.castSucc) (X j.succ)

/-- The Euclidean norms of the rows of a matrix, the diagonal of `S_j`. -/
def rowNorm {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ := √(∑ k, Z i k ^ 2)

/-- The matrix `S⁻¹ Z` with the rows of `Z` divided by their norms, used when no row is zero. -/
def unitRows {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i k => Z i k / rowNorm Z i

/-- The matrices `K_0 = I_d` and `K_j = S_j (A_j A_jᵀ + a_j I)^{1/2}`, where `Z_j = W_j K_{j-1}`, the diagonal
matrix `S_j` holds the norms of the rows of `Z_j`, and `A_j = S_j⁻¹ Z_j`. The root is the positive one. -/
def covarianceRoot (N : Network) (W : Weights N) (j : Fin (N.L + 1)) :
    Matrix (Fin (N.dim j)) (Fin (N.dim j)) ℝ :=
  Fin.induction (motive := fun j => Matrix (Fin (N.dim j)) (Fin (N.dim j)) ℝ)
    (1 : Matrix (Fin N.d) (Fin N.d) ℝ)
    (fun j K => Matrix.diagonal (rowNorm (W.1 j * K)) *
      CFC.sqrt (unitRows (W.1 j * K) * (unitRows (W.1 j * K)).transpose +
        N.a j • (1 : Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.succ)) ℝ))) j

/-- The matrix `A_j = S_j⁻¹ W_j K_{j-1}`, whose rows have norm one for a live tuple. -/
def normalizedWeight (N : Network) (W : Weights N) (j : Fin N.L) :
    Matrix (Fin (N.dim j.succ)) (Fin (N.dim j.castSucc)) ℝ :=
  unitRows (W.1 j * covarianceRoot N W j.castSucc)

/-- The vector `x_k(W) = (σ_k(A_j)²)_j` for `k ≥ 1`, where `σ_1 ≥ σ_2 ≥ …` are the singular values with
multiplicities. Mathlib numbers them from `0`. -/
def spectralVector (N : Network) (k : ℕ) (W : Weights N) (j : Fin N.L) : ℝ :=
  (Matrix.toEuclideanLin (normalizedWeight N W j)).singularValues (k - 1) ^ 2

/-- The test `ε_k(W) = 1`, that is `p^k · x_k(W) > p^k · t^k`. It is used for live `W`, `2 ≤ k ≤ D` and
`B_k < 1`. -/
def TestBit (N : Network) (k : ℕ) (W : Weights N) : Prop :=
  ∑ j, price N k j * criticalPoint N k j < ∑ j, price N k j * spectralVector N k W j

/-! ## 6. Sublevel sets and the rank graph -/

/-- The sublevel set `{R ≤ h}`. -/
abbrev Sublevel (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (h : ℝ) : Type :=
  {W : Weights N // loss N μ ξ W ≤ h}

/-- The components of `{R ≤ h}` modulo hidden signed permutations: the quotient by the relation
`JoinedModSymm`, which is an equivalence relation on `{R ≤ h}` by `sublevel_classification`. -/
abbrev SublevelComponents (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (h : ℝ) : Type :=
  Quot fun W W' : Sublevel N μ ξ h => JoinedModSymm N μ ξ h W.1 W'.1

/-- The map of components that the inclusion `{R ≤ h} ⊆ {R ≤ h'}` induces for `h ≤ h'`. -/
def sublevelInclusion (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) {h h' : ℝ} (hh : h ≤ h') :
    SublevelComponents N μ ξ h → SublevelComponents N μ ξ h' :=
  Quot.map (fun W => ⟨W.1, le_trans W.2 hh⟩)
    (fun _ _ H => Exists.elim H fun P H' => Exists.elim H' fun γ hγ =>
      ⟨P, γ, fun s => le_trans (hγ s) hh⟩)

/-- The vertices of the rank graph at level `h`: the ranks `1 ≤ r ≤ D` with `R_r ≤ h`. -/
abbrev RankVertex (N : Network) (h : ℝ) : Type :=
  {r : ℕ // 1 ≤ r ∧ r ≤ maxRank N ∧ rankLoss N r ≤ h}

/-- The rank graph at level `h`: the ranks `k - 1` and `k` are adjacent if `H_k ≤ h`. -/
def rankGraph (N : Network) (h : ℝ) : SimpleGraph (RankVertex N h) where
  Adj r s := (s.1 = r.1 + 1 ∧ barrier N s.1 ≤ h) ∨ (r.1 = s.1 + 1 ∧ barrier N r.1 ≤ h)
  symm := ⟨fun _ _ H => Or.symm H⟩
  loopless := ⟨fun _ H => Or.elim H (fun e => Nat.succ_ne_self _ e.1.symm)
    (fun e => Nat.succ_ne_self _ e.1.symm)⟩

/-- The map of graph components that the inclusion of the rank graphs induces for `h ≤ h'`. -/
def rankGraphInclusion (N : Network) {h h' : ℝ} (hh : h ≤ h') :
    (rankGraph N h).ConnectedComponent → (rankGraph N h').ConnectedComponent :=
  SimpleGraph.ConnectedComponent.map
    { toFun := fun r => ⟨r.1, r.2.1, r.2.2.1, le_trans r.2.2.2 hh⟩
      map_rel' := fun H => Or.imp (fun e => ⟨e.1, le_trans e.2 hh⟩)
        (fun e => ⟨e.1, le_trans e.2 hh⟩) H }

/-- The network of the exact instance: `L = 2`, `d = n_1 = n_2 = 4` and `a_1 = a_2 = 2`. -/
def exactNetwork : Network where
  L := 2
  d := 4
  n := fun _ => 4
  a := fun _ => 2
  two_le_L := le_refl 2
  two_le_d := Nat.le_add_left 2 2
  two_le_n := fun _ => Nat.le_add_left 2 2
  a_pos := fun _ => two_pos

/-! ## 7. The main theorem -/

/-- **The endpoint barrier formula.** Let `W` and `W'` be any two weight tuples, and let `V` and `V'` be
live tuples that result from them by any choices in the sequential repair. Consider the largest of
`R(W)`, `R(W')` and the barriers `H_k` with `2 ≤ k ≤ D` and `B_k < 1` whose tests differ at `V` and `V'`.

* It is the least level `h` at which a continuous path from `W` to some hidden signed permutation of
  `W'` stays in `{R ≤ h}`.
* It is the height `H(W, W')`, and some path attains this infimum. -/
theorem endpoint_barrier_formula (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ)
    (W W' V V' : Weights N) (hV : IsRepair N W V) (hV' : IsRepair N W' V') :
    IsLeast {h : ℝ | ∃ (P : HiddenSymmetry N) (γ : Path W (act N P W')),
        ∀ s, loss N μ ξ (γ s) ≤ h}
      (sSup ({loss N μ ξ W, loss N μ ξ W'} ∪ {h : ℝ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ maxRank N ∧
        strictness N k < 1 ∧ ¬ (TestBit N k V ↔ TestBit N k V') ∧ h = barrier N k})) ∧
    mergeHeight N μ ξ W W' =
      sSup ({loss N μ ξ W, loss N μ ξ W'} ∪ {h : ℝ | ∃ k : ℕ, 2 ≤ k ∧ k ≤ maxRank N ∧
        strictness N k < 1 ∧ ¬ (TestBit N k V ↔ TestBit N k V') ∧ h = barrier N k}) ∧
    ∃ (P : HiddenSymmetry N) (γ : Path W (act N P W')),
      IsPathPeak N μ ξ γ (mergeHeight N μ ξ W W') := by
  sorry

/-! ## 8. The theorems around it -/

/-- **Bernoulli masks.** Independent entries that are `1 + a_j` with probability `1 / (1 + a_j)` and `0`
otherwise satisfy the moment conditions. -/
theorem bernoulli_masks (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsBernoulliMaskFamily N μ ξ) :
    IsMaskFamily N μ ξ := by
  sorry

/-- **The repair.** Every tuple `W` has a repair. Every repair of `W` is live and has the same loss as
`W`, and a live tuple is its own only repair. -/
theorem repair_facts (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) (W : Weights N) :
    (∃ V, IsRepair N W V) ∧
    ∀ V, IsRepair N W V → IsLive N V ∧ loss N μ ξ V = loss N μ ξ W ∧ (IsLive N W → V = W) := by
  sorry

/-- **The tests below a strict barrier.** Let `2 ≤ k ≤ D`, `B_k < 1` and `R(W) < H_k`. Then the test at
`k` has no equality at any repair of `W`, and it has the same outcome at any two repairs of `W`. -/
theorem test_independent_of_repair (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) (k : ℕ) (hk : 2 ≤ k)
    (hkD : k ≤ maxRank N) (hB : strictness N k < 1) (W V V' : Weights N)
    (hW : loss N μ ξ W < barrier N k) (hV : IsRepair N W V) (hV' : IsRepair N W V') :
    ∑ j, price N k j * spectralVector N k V j ≠ ∑ j, price N k j * criticalPoint N k j ∧
    (TestBit N k V ↔ TestBit N k V') := by
  sorry

/-- **The rank levels.** For `1 ≤ r ≤ D` the family `E_r` is nonempty, and each of its tuples has loss
`R_r` and an unmasked product of rank `r`. -/
theorem rank_levels (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) (r : ℕ) (hr : 1 ≤ r)
    (hrD : r ≤ maxRank N) :
    (uniformFamily N r).Nonempty ∧
    ∀ W ∈ uniformFamily N r,
      loss N μ ξ W = rankLoss N r ∧ (maskedProduct N (fun _ _ => 1) W).rank = r := by
  sorry

/-- **The barrier heights.** Let `2 ≤ k ≤ D`.

* For `0 ≤ z ≤ 1` the pair `allocation N k z` is the only solution of the allocation equations.
* `G_k` has exactly one minimizer on `[0, 1]`.
* If `B_k < 1`, then `z_k` is the only `z` in `(0, 1)` with `f(t) = z f(b)`, it is the minimizer, and
  `H_k > max(R_{k-1}, R_k)`.
* If `B_k ≥ 1`, then `1` is the minimizer, and `H_k = R_k > R_{k-1}`. -/
theorem barrier_heights (N : Network) (k : ℕ) (hk : 2 ≤ k) (hkD : k ≤ maxRank N) :
    (∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ b t : Fin N.L → ℝ,
      IsAllocation N k z b t ↔ allocation N k z = (b, t)) ∧
    (∃! z : ℝ, z ∈ Set.Icc (0 : ℝ) 1 ∧ IsMinOn (edgeGain N k) (Set.Icc 0 1) z) ∧
    (strictness N k < 1 →
      (∀ z ∈ Set.Ioo (0 : ℝ) 1, gain N (allocation N k z).2 = z * gain N (allocation N k z).1 ↔
        z = criticalParameter N k) ∧
      criticalParameter N k ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsMinOn (edgeGain N k) (Set.Icc 0 1) (criticalParameter N k) ∧
      max (rankLoss N (k - 1)) (rankLoss N k) < barrier N k) ∧
    (1 ≤ strictness N k →
      IsMinOn (edgeGain N k) (Set.Icc 0 1) 1 ∧
      barrier N k = rankLoss N k ∧ rankLoss N (k - 1) < rankLoss N k) := by
  sorry

/-- **The components of the sublevel sets.** For every real `h`, being joined at level `h` modulo hidden
signed permutations is an equivalence relation on `{R ≤ h}`. There are bijections, one for every `h`,
from the components of the rank graph at level `h` to the components of `{R ≤ h}` modulo hidden signed
permutations. They send the component of every vertex `r` to the component that contains all of `E_r`,
and they commute with the maps that the inclusions induce for `h ≤ h'`. -/
theorem sublevel_classification (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) :
    (∀ h : ℝ, Equivalence fun W W' : Sublevel N μ ξ h => JoinedModSymm N μ ξ h W.1 W'.1) ∧
    ∃ φ : ∀ h : ℝ, (rankGraph N h).ConnectedComponent → SublevelComponents N μ ξ h,
      (∀ h, Function.Bijective (φ h)) ∧
      (∀ (h : ℝ) (r : RankVertex N h) (W : Sublevel N μ ξ h), W.1 ∈ uniformFamily N r.1 →
        φ h ((rankGraph N h).connectedComponentMk r) = Quot.mk _ W) ∧
      ∀ (h h' : ℝ) (hh : h ≤ h') (c : (rankGraph N h).ConnectedComponent),
        φ h' (rankGraphInclusion N hh c) = sublevelInclusion N μ ξ hh (φ h c) := by
  sorry

/-- **Ordinary path components and the global minimum.** Every tuple `W` with `R(W) ≤ h` is joined within
`{R ≤ h}`, by a path without any symmetry, to a tuple of some family `E_r` with `1 ≤ r ≤ D`. The loss has
a minimum over the whole weight space, and it is the least of `R_1, …, R_D`. -/
theorem components_meet_uniform_families (N : Network) {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) :
    (∀ (h : ℝ) (W : Weights N), loss N μ ξ W ≤ h →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ maxRank N ∧ ∃ V ∈ uniformFamily N r, ∃ γ : Path W V,
        ∀ s, loss N μ ξ (γ s) ≤ h) ∧
    ∃ m : ℝ, IsLeast (Set.range (loss N μ ξ)) m ∧
      IsLeast (rankLoss N '' Set.Icc 1 (maxRank N)) m := by
  sorry

/-- **The free endpoint law.** For `1 ≤ r < q ≤ D`, the least maximum of the loss along an ordinary path
from a tuple of `E_q` to a tuple of `E_r` exists, and it is the largest `H_k` with `r < k ≤ q`. The two
endpoints are free in their families, and no symmetry is used. -/
theorem free_endpoint_law (N : Network) {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin N.L, Ω → Fin (N.n j) → ℝ) (hξ : IsMaskFamily N μ ξ) (r q : ℕ) (hr : 1 ≤ r)
    (hrq : r < q) (hq : q ≤ maxRank N) :
    IsLeast {x : ℝ | ∃ W ∈ uniformFamily N q, ∃ W' ∈ uniformFamily N r, ∃ γ : Path W W',
      IsPathPeak N μ ξ γ x} (sSup (barrier N '' Set.Ioc r q)) := by
  sorry

/-- **The exact instance.** Let `L = 2`, `d = n_1 = n_2 = 4` and `a_1 = a_2 = 2`. Take any tuple of `E_4` and
any tuple of `E_1`, and multiply only the output weight of each by `9/10`. Both results have loss
`89/25`, and the height between them is `57/16`. The least maximum of the loss along an ordinary path
from a tuple of `E_4` to a tuple of `E_1` is also `57/16`. -/
theorem exact_instance {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ j : Fin exactNetwork.L, Ω → Fin (exactNetwork.n j) → ℝ)
    (hξ : IsMaskFamily exactNetwork μ ξ) (V V' : Weights exactNetwork)
    (hV : V ∈ uniformFamily exactNetwork 4) (hV' : V' ∈ uniformFamily exactNetwork 1) :
    loss exactNetwork μ ξ (V.1, (9 / 10 : ℝ) • V.2) = 89 / 25 ∧
    loss exactNetwork μ ξ (V'.1, (9 / 10 : ℝ) • V'.2) = 89 / 25 ∧
    mergeHeight exactNetwork μ ξ (V.1, (9 / 10 : ℝ) • V.2) (V'.1, (9 / 10 : ℝ) • V'.2) = 57 / 16 ∧
    IsLeast {x : ℝ | ∃ W ∈ uniformFamily exactNetwork 4, ∃ W' ∈ uniformFamily exactNetwork 1,
      ∃ γ : Path W W', IsPathPeak exactNetwork μ ξ γ x} (57 / 16) := by
  sorry

end

end ExactDropoutLossBarriersBetweenArbitraryDeep
