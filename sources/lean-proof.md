# How the Lean proof follows the written proof

`proof.md` holds the written proof. All 10 compared theorems are proved in the library, and none assumes a
cited result. This file says where the Lean argument takes another route, and then names for each step of the
text the Lean theorem that proves it or stands in its place.

Names below have the prefix `ExactDropoutLossBarriersBetweenArbitraryDeep.`, and files lie in the folder
`ExactDropoutLossBarriersBetweenArbitraryDeep/`.

## Notation

- Layers are numbered from `0`: the hidden layer `j + 1` of the text is `j : Fin L`.
- A `HiddenTuple N` is a list `A` of matrices of the sizes of the hidden weights. `UnitRowTuple N A` says that
  all rows have norm one. `tupleGain N A` is `‖Z‖²` with `Z = T_L ⋯ T_1` and `T_j = (A_j A_jᵀ + a_j I)^{-1/2} A_j`.
- `GainAbove N g` is the set of the `A` with unit rows and gain at least `g`, the set `𝓐_g` of the text.
- `weightsOf A S` is the tuple of weights (2) of the text, and `unitWeights A` is the case in which all `S_j`
  are identity matrices.
- `squaredSingular A i` is the square of the singular value number `i` of `A`, counted from `0`, and
  `spectrumRow A i` is the list of these numbers over the layers.
- `Channels A U x` says that the columns of the matrices `U_0, …, U_L` are orthonormal, and that `A_j` maps the
  column `i` of `U_{j-1}` to `√x_{ij}` times the column `i` of `U_j`, and `A_jᵀ` maps it back with the same factor.
  So a channel is a singular vector that runs through all layers. In Lean `U` is indexed from the input.
- `JoinedIn T x y` is Mathlib's statement that a continuous path from `x` to `y` stays in `T`.

## Where the Lean proof differs

1. **Paths instead of components.** The text shows that sets are connected, and it turns this into paths by
   cited facts on semialgebraic sets. Lean builds the paths and uses none of these facts.

2. **An ascent on tuples instead of spectra.** The text projects the sets `𝓐_η` to lists of spectra. It shows
   that the fibers are connected modulo symmetry, by the alignment lemma, and it then finds a uniform spectrum
   in every component of the set of lists. Lean works with the tuples `A` themselves. `Improvable A` says that
   some path of tuples with unit rows starts at `A`, never has a gain below that of `A`, and ends at a strictly
   larger gain. From every `A` with unit rows a path of tuples with unit rows, on which the gain never falls below
   that of `A`, leads to a tuple that is not improvable (`exists_not_improvable`). Its gain may be equal to that
   of `A`. For that tuple
   the first derivative under a rotation in a hidden layer vanishes, and a finite rotation gives no increase.
   So its gain is made up of channels (`exists_channels`). Then the scalar arguments of Section 5 of the text
   show that all channels have the list `n / r` (`uniform_of_not_improvable`).

3. **Moves of spectra along explicit lists.** When the text moves a list of spectra, Lean moves the tuple.
   Each layer moves on a line of lists with a monotone parameter. For such a path of lists
   `λ_j`, each with the sum `n_j`, there are orthogonal matrices `Q_j` for which `Q_j diag(λ_j) Q_jᵀ` has unit
   diagonal. They can be chosen continuously on each side of every point (`exists_local_section`,
   `hasLocalSections_of_monotone`). With the connectivity of the sets `𝓠(H)` they are joined to one path
   (`exists_lift`), and the channels move along with it (`exists_move`, `exists_channel_move`).

4. **Chains of isotropic lines.** For the connectivity of `𝓠(H)` the text moves the first row. The isotropic
   lines are those of the form of `H - I`, which has trace zero because `H` has trace `N`. In dimension at least
   four Lean finds for such a form a chain of at most four isotropic lines in which neighbours are orthogonal, so
   that no path of lines is needed. In dimension three it uses such chains if the form is degenerate, and a closed
   curve of isotropic lines if it is not.

5. **The bound (4) by Ky Fan's inequality.** The text derives it from the alignment lemma. Lean proves it by
   induction on the layers.

6. **Neighborhoods instead of polygons.** For the test along a path the text replaces the path by a polygon of
   live tuples. Lean shows that every tuple with loss below `H_k` has a neighborhood in which all live tuples
   have the same test (`exists_eventually_testBit`). Then it uses that the range of a path is connected.

## Step by step

"Same" means that the Lean theorem proves the step by the argument of the text. "Replaced" means that Lean
proves something else that does the work of the step. The last column says what.

### Section 1: normalization

| Step of `proof.md` | Lean theorem | File | Status |
|---|---|---|---|
| The recursions for `N_j` and `C_j` | `IsMaskFamily.prefix_moments` | `Moments.lean` | Same. |
| `R = d - 2 tr(V N_L) + tr(V C_L Vᵀ)` | `loss_eq` | `Moments.lean` | Same. |
| `R` is continuous and invariant under the symmetries | `continuous_loss`, `loss_act` | `WeightPaths.lean`, `Symmetry.lean` | Same. |
| Making a tuple live along a path of constant loss | `IsRepairStep.joinedIn`, `IsRepair.joinedIn` | `WeightPaths.lean` | Same. |
| The result is live | `IsRepair.isLive`, `repair_facts` | `WeightPaths.lean` | Same. |
| `K_j = S_j J_j` is invertible, `C_j = K_j K_jᵀ`, `N_L = K_L Z` | `isUnit_scaledRoot_det`, `Factors.second`, `Factors.mean`, `factors_of_isLive` | `Normal.lean` | Same. |
| Formula (1) | `Factors.loss_eq` | `Normal.lean` | Same. |
| Formula (2) | `factors_weightsOf`, `loss_weightsOf` | `Normal.lean` | Same. |
| These operations are continuous | `continuousOn_weightsOf`, `continuousAt_covarianceRoot`, `continuousAt_unitRows` | `Normal.lean`, `TestPaths.lean` | Same. The second is for live tuples, and the third for matrices without a zero row. |
| Path to the optimal output, then to `S_j = I` | `Factors.joinedIn`, `joinedIn_scales` | `WeightPaths.lean` | Same. |
| The constructions respect the group action | `Factors.act`, `normalizedWeight_act` | `Symmetry.lean` | Same, the second for live tuples. |
| The spectra map is continuous | `continuous_squaredSingular` | `Spectral.lean` | Replaced by a proof from Ky Fan's inequality. |
| Facts on semialgebraic sets and on quotients by a finite group | `JoinedModSymm.of_joinedIn`, `JoinedModSymm.symm`, `JoinedModSymm.trans` | `Symmetry.lean` | Replaced, see point 1. These theorems say that being joined up to a symmetry can be reversed and composed. |

### Section 2: two connectivity lemmas

| Step of `proof.md` | Lean theorem | File | Status |
|---|---|---|---|
| `𝓠(H)` is not empty | `exists_isotropic`, `exists_isoFrame`, `exists_unitDiag` | `Frames.lean`, `UnitDiagonal.lean` | Same, by induction on the dimension. The last one is for a diagonal matrix `H`, the only case that is used. |
| `𝓠(H)` is connected modulo signs of the rows for `H = I` | `joinedIn_orthonormal`, `linked_of_form_zero` | `Rotations.lean`, `Frames.lean` | Same, by plane rotations. |
| Dimensions one and two | `allLinked` | `FramesThree.lean` | Same statement. |
| The isotropic lines in dimension at least three | `linked_of_orthogonal`, `linked_of_pos_complement`, `linked_three_generic`, `linked_three_degenerate` | `Frames.lean`, `FramesLarge.lean`, `FramesThree.lean` | Replaced, see point 4. |
| `𝓠(H)` is connected modulo left signed permutations | `allLinked`, `unitDiag_joined` | `FramesThree.lean`, `UnitDiagonal.lean` | Replaced by a stronger form: a path in `𝓠(H)` joins any element to a signed permutation of any other. The second theorem is for a diagonal matrix `H`. |
| Alignment lemma, the trace formula and the first derivative | `hasDerivAt_trace_rotIn`, `gram_commute` | `Rotate.lean` | Replaced. The function is the gain itself, as a function of a rotation at one hidden layer. The two matrices that commute are `PᵀP` and `R Rᵀ`, for the products `P` of the later and `R` of the earlier factors. |
| Alignment lemma, the rotation of two coordinates | `trace_rotIn_of_eigen`, `gram_ordered` | `Rotate.lean` | Replaced by the same rotation for two joint eigenvectors of these matrices. |
| Alignment lemma, local maxima are ordered eigenbases | `inputGram_scalar`, `exists_channels` | `Stuck.lean` | Replaced. A tuple with unit rows that is not improvable has channels with positive lists whose gains add up to its gain. |
| Alignment lemma, the value of the maximum | `tupleGain_le_sum` | `Spectral.lean` | Replaced, see point 5. |
| Alignment lemma, connectedness of nonempty superlevel sets modulo right signs, and approximation by simple spectra | `exists_not_improvable`, `exists_uniform` | `Ascent.lean`, `Uniform.lean` | Replaced, see point 2. The lemma itself is not stated. |

### Section 3: the spectra map

| Step of `proof.md` | Lean theorem | File | Status |
|---|---|---|---|
| The singular decompositions of all `A_j`, formula (3) | `exists_eigen_completion`, `EigenBases`, `movedTuple_spec` | `Moves.lean` | Replaced. Lean needs eigenbases of the matrices `A_j A_jᵀ` that contain given channels, and the tuple after a change of the eigenvalues. |
| `d - R(W) ≤ ‖Z‖²` for live weights | `Factors.le_loss` | `Normal.lean` | Same. |
| `‖Z‖² ≤ Φ(x)`, the second half of (4) | `tupleGain_le_sum` | `Spectral.lean` | Replaced, see point 5. The sum runs over `n_L` positions, and those beyond `D` contribute zero. |
| `𝓐_η` maps onto `X_η` | `exists_uniform_tuple`, `channelTuple_unit`, `Channels.sum_gain_le` | `Uniform.lean`, `Channels.lean` | Replaced. Lean needs tuples only for uniform lists, and it obtains the others by moves. |
| The fibers are connected modulo symmetry, with (5) and the determinant argument | `joinedIn_uniformFamily`, `exists_uniform` | `FamilyPaths.lean`, `Uniform.lean` | Replaced, see point 2. The first joins two tuples of `E_r` up to a symmetry, within `E_r`. The second joins a tuple with unit rows to one with equal channels `n / r` for some `r`, and the spectra may change on the way. |
| One orbit of components over a component of `X_η` | `exists_lift`, `exists_move` | `Lift.lean`, `Moves.lean` | Replaced, see point 3. Lean lifts the paths of lists that occur in the proof. |
| `E_r` is nonempty | `exists_uniform_tuple`, `uniformFamily_nonempty` | `Uniform.lean`, `Families.lean` | Same. |
| `S_j = s_j I`, `A_j = F_j U_{j-1}ᵀ`, `Z = √g U_L Uᵀ`, `V K_L = Zᵀ` | `FamilyData.tuple_eq`, `FamilyData.factors`, `FamilyData.fullTransfer_eq`, `FamilyData.output` | `Families.lean` | Same. |
| Spectra, loss and rank of `E_r` | `spectralVector_of_mem`, `loss_of_mem`, `rank_of_mem`, `rank_levels` | `Tests.lean`, `Families.lean` | Same. |
| `E_r` is invariant under the symmetries | `act_mem` | `FamilyPaths.lean` | Same. |
| From tuples with a uniform spectrum to `E_r` | `joinedIn_unitWeights_of_gain`, `joinedIn_family` | `WeightPaths.lean`, `Families.lean` | Replaced. By the first, a path of tuples `A` with unit rows and gain at least `g` gives a path of weights with loss at most `d - g`. The second starts at a tuple with unit rows and `r` channels `n / r`, and joins its weights with `S_j = I` to `E_r` at the loss `R_r`. A uniform spectrum alone does not give such channels. |

### Section 4: the scalar curves

| Step of `proof.md` | Lean theorem | File | Status |
|---|---|---|---|
| The solutions `(b, t)` exist and are unique | `exists_isAllocation`, `isAllocation_iff` | `Allocation.lean` | Same statement, by the intermediate value theorem and a comparison. |
| Continuity and the derivatives of `b` and `t` | `continuousOn_allocation_snd`, `continuousOn_allocation_fst`, `hasDerivAt_allocation_snd`, `hasDerivAt_allocation_fst`, `smallSlope_pos` | `Edge.lean` | Same formulas, from the explicit root of a quadratic equation. The continuity is on `[0, 1]`, the derivatives are for `0 < z < 1`, and `smallSlope`, the formula for the derivative of `t`, is positive on `[0, 1]`. |
| `Q < 1` near zero, because `L ≥ 2` | `exists_edgeLog_neg` | `Edge.lean` | Replaced. `edgeLog` is `log Q`, and Lean finds one point of `(0, 1)` with `Q < 1`, which is enough. |
| `Q(1) = 1` | `edgeLog_one` | `Edge.lean` | Same. |
| The formula for `G_k'` | `hasDerivAt_edgeGain` | `Edge.lean` | Replaced by the form `G_k' = c (f(t) - z f(b))` with some `c > 0`. |
| The formula for `z (log Q)'`, and `δ_j` increases | `unimodal_edgeLog`, `edgeDenominator_lt`, `edgeSlope_one` | `Edge.lean` | Same. |
| One interior zero for `B_k < 1`, none for `B_k ≥ 1` | `exists_stationary`, `edgeGain_lt_of_stationary`, `strictAntiOn_edgeGain` | `Edge.lean` | Same. |
| The values of `G_k` at `0` and `1`, and the comparisons | `edgeGain_zero`, `edgeGain_one`, `barrier_heights` | `Edge.lean` | Same. |
| The curve joins `e_{k-1}` to `e_k`, and an edge joins the families | `joinedIn_edge` | `FamilyPaths.lean` | Same curve. Lean moves a tuple of `E_k` along it and ends in `E_{k-1}`. |

### Section 5: every component contains a uniform spectrum

| Step of `proof.md` | Lean theorem | File | Status |
|---|---|---|---|
| The maximizer of `f` at a given cost, formula (6) | `gain_le_curve`, `exists_curve_cost` | `Prices.lean` | Same: `curve N β λ` is `u(λ)` with `β_j = a_j / p_j`. The function `V_p` is not defined. |
| Formula (7) and the shape of `V_p'` | `hasDerivAt_log_gain_curve`, `unimodal_curve` | `Scalar.lean` | Replaced by the same statement for `log (f(u(λ)) / λ)` as a function of `λ`. |
| Positive solutions of `∇f(x) = p` lie on the curve, and there are at most two | `curve_eq_of_stationary`, `slope_of_two` | `Scalar.lean` | Replaced. For two solutions with `f(x) < f(y)` the sum of `a_j / (2 x_j + a_j)` is above one, and the sum of `a_j / (2 y_j + a_j)` is below one. This excludes a third one. |
| A local maximum on a component of `X_η` | `exists_not_improvable` | `Ascent.lean` | Replaced, see point 2. |
| Sorting the lists | `uniform_of_not_improvable` | `Uniform.lean` | Not needed: the lists of the channels are not ordered. |
| No amount outside the active columns | `sum_eq_of_not_improvable` | `Uniform.lean` | Same, for the channels. |
| Equal gradients in the active columns | `partial_eq_of_not_improvable` | `Uniform.lean` | Same, for the channels. |
| No two copies of the smaller list `t` | `exists_split_increase`, `no_split_of_not_improvable` | `Scalar.lean`, `Uniform.lean` | Same. |
| One copy of `t` contradicts the strict minimum in Section 4 | `uniform_of_not_improvable`, with `edgeGain_lt_of_stationary` | `Uniform.lean`, `Edge.lean` | Same. |
| `B_r < 1` at a maximum with `r > 1` | none | | Not needed. No later step of the text uses this remark. |
| Every ordinary path component meets some `E_r` | `exists_uniform`, `exists_family`, `components_meet_uniform_families` | `Uniform.lean`, `Components.lean` | Same statement. |

### Section 6: the two sides of a missing edge

| Step of `proof.md` | Lean theorem | File | Status |
|---|---|---|---|
| `b` and `t^k` have the common gradient `p^k`, and `f(t^k) < f(b)` | `pricePair` | `Tests.lean` | Same. |
| `f(x) ≤ p · x` for `p · x ≤ T` | `PricePair.gain_le_chord`, `PricePair.gain_lt_cost` | `Prices.lean`, `Tests.lean` | Replaced by the sharper bound `f(x) T ≤ (p · x) f(t)` and by `f(t) < T`. |
| `f(x) ≤ f(b) + p · x - S` for `p · x ≥ T` | `PricePair.gain_le_tangent` | `Prices.lean` | Same. |
| The bound (8), and no equality below `H_k` | `gain_le_of_test_eq`, `testMargin_ne_zero` | `Tests.lean` | Same. |
| The test at `k` is constant along live paths strictly below `H_k`, for `B_k < 1` | `continuousAt_testMargin`, `testBit_segment` | `TestPaths.lean` | Same, for segments of live tuples with loss below `H_k`. |
| The test at `k` is the same at two live ends of any path strictly below `H_k`, for `B_k < 1` | `frequently_generic`, `exists_eventually_testBit`, `testBit_iff_of_joinedIn` | `TestPaths.lean` | Replaced, see point 6. |
| The test at `k` does not depend on the repair if `R(W) < H_k` and `B_k < 1` | `test_independent_of_repair` | `TestPaths.lean` | Same. |
| Symmetries do not alter the test | `testMargin_act`, `testBit_act` | `Tests.lean`, `Components.lean` | Same, for live tuples. |
| The test fails at `E_r` for `r < k` | `not_testBit_of_lt` | `Tests.lean` | Same. |
| The bound (9) | `PricePair.chord_lt`, `testBit_of_le` | `Prices.lean`, `Tests.lean` | Same. |
| `R_i > R_{i-1}` above an edge with `B_k ≥ 1` | `strictness_mono`, `rankLoss_mono_of_strictness` | `Components.lean` | Replaced by `R_k ≤ R_q` for `k ≤ q ≤ D`, which is enough. |

### Section 7: classification and attainment

| Step of `proof.md` | Lean theorem | File | Status |
|---|---|---|---|
| `H_k ≥ max(R_{k-1}, R_k)` | `rankLoss_le_barrier` | `Components.lean` | Same. |
| `E_r` lies in one component | `joinedIn_uniformFamily`, `joined_same_family` | `FamilyPaths.lean`, `Components.lean` | Replaced by a direct path inside `E_r` to a signed permutation of the second tuple. |
| Present edges join the families | `joined_of_barriers` | `Components.lean` | Same. |
| A missing edge separates the families | `strict_of_missing`, `barriers_of_joined` | `Components.lean` | Same. |
| The bijection, and compatibility with inclusions | `reachable_iff`, `sublevel_classification` | `Components.lean` | Same. |
| The lower bound for arbitrary endpoints | `joinedModSymm_iff_of_repair` | `Endpoint.lean` | Same. |
| The path at the level `h_*` | `joined_of_le`, `joinedModSymm_iff_of_repair` | `Endpoint.lean` | Same. |
| The endpoint formula and attainment | `endpoint_barrier_formula`, `exists_isPathPeak` | `Endpoint.lean`, `Components.lean` | Same. |
| The free endpoint law | `act_mem`, `free_endpoint_law` | `FamilyPaths.lean`, `Components.lean` | Same. |

### Section 8: the exact instance

| Step of `proof.md` | Lean theorem | File | Status |
|---|---|---|---|
| The common allocation and the gain on an edge | `edgeGain_exact` | `Exact.lean` | Same. |
| `k = 2`: the excess over `7/16` is a square, zero at `x = 2 - 4/√5` | `edge_two_bound`, `exists_edge_two`, `barrier_exact_two` | `Exact.lean` | Same. |
| `k = 3`: the numerator is positive | `edge_three_bound`, `barrier_exact_three` | `Exact.lean` | Replaced. Lean proves by sums of squares that the numerator is not negative for `0 ≤ x ≤ 4/3`. This gives `H_3 ≤ 57/16`. |
| `k = 4`: `B_4 = 1` and the minimum `4/9` | `strictness_exactNetwork`, `rankLoss_exact`, `barrier_exact_four` | `Exact.lean` | Replaced. The last lemma says only that `H_4 ≤ 57/16`. Its proof takes `H_4 = R_4` from `barrier_heights`, and `R_4` is `32/9` by the formula of the second. |
| The loss after rescaling | `loss_smul_output` | `Exact.lean` | Same, for any factor of the output weight. |
| Rescaling leaves the tests unchanged | `testBit_smul_output` | `Exact.lean` | Same. |
| The asserted values | `exact_instance` | `Exact.lean` | Same. |

## Eight main results and two supporting propositions

| Result | Lean theorem | File |
|---|---|---|
| The endpoint formula | `endpoint_barrier_formula` | `Endpoint.lean` |
| Bernoulli masks satisfy the moment conditions | `bernoulli_masks` | `Masks.lean` |
| Facts on the repair | `repair_facts`, `test_independent_of_repair` | `WeightPaths.lean`, `TestPaths.lean` |
| Statement 1 | `rank_levels`, `barrier_heights` | `Families.lean`, `Edge.lean` |
| Statement 2 | `sublevel_classification`, `components_meet_uniform_families` | `Components.lean` |
| Statement 3 | `free_endpoint_law` | `Components.lean` |
| The exact instance | `exact_instance` | `Exact.lean` |
