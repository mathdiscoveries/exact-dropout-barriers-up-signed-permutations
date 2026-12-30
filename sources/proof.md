# Proof of the endpoint formula and sublevel classification

Use the notation of the statement. We will project the sublevel problem to lists of squared singular values. A gain bound by itself only gives one direction of this reduction. To reverse it we prove a connectivity result at **every** feasible gain threshold for fixed spectra. This lets us join entire sets of weights without selecting singular vectors along a path. We then identify all components in the lists and prove which rank changes are unavoidable.

## 1. Normalization in the weight space

Let \(Y_0=I_d,\ Y_j=D_jW_jY_{j-1}\), \(C_j=\mathbb E Y_jY_j^\top\), and \(N_j=\mathbb E Y_j\). With \(P_j^0=W_j C_{j-1}W_j^\top\), independence across layers and the within-layer moments give
\[
 N_j=W_j N_{j-1},\qquad C_j=P_j^0+a_j\operatorname{diagpart}(P_j^0),
\]
where the last operation keeps the diagonal and zeros other entries. The loss, for \(V=W_{L+1}\), is
\(d-2\operatorname{tr}(V N_L)+\operatorname{tr}(V C_L V^\top)\).
Thus it is polynomial and invariant under the signed permutations in the statement, since taking the diagonal part commutes with conjugation by such matrices.

Making a tuple live as specified can be done along a constant-loss path. With an incoming row zero the corresponding outgoing column can be linearly erased, and with the column zero the incoming row can be freely changed. Each operation preserves the network map for every mask realization. The increasing order of layers leaves processed rows nonzero.

For live weights use the recursion of the statement and write
\[
 J_j=(A_jA_j^\top+a_j I)^{1/2},\qquad T_j=J_j^{-1}A_j,\qquad Z=T_L\cdots T_1 .
\]
Inductively \(K_j=S_jJ_j\) is invertible, \(A_j\) has unit rows, and \(C_j=K_jK_j^\top\). Indeed \(W_jK_{j-1}\) has nonzero rows, so \(S_j\) is positive diagonal, and \(P_j^0=S_jA_jA_j^\top S_j\) has diagonal part \(S_j^2\). Since \(W_jK_{j-1}=K_jT_j\), we have \(N_L=K_LZ\). Completion of the square yields
\[
 R(W)=d-\|Z\|_F^2+\|V K_L-Z^\top\|_F^2. \tag{1}
\]
Conversely arbitrary unit-row matrices \(A_j\) of the hidden weight sizes and arbitrary positive diagonal \(S_j\) give live weights by
\[
 W_j=S_j A_j K_{j-1}^{-1},\qquad V=Z^\top K_L^{-1} \tag{2}
\]
with the optimal output. All these operations are continuous. We may move linearly to the optimal output without increasing loss, then interpolate the \(S_j\) to identities using (2) at constant loss. These constructions respect the group action. In fact \(A_j\) and \(T_j\) transform as \(W_j\), and \(K_j,J_j,S_j\) by conjugation at layer \(j\).

Write \(l_j=\min(n_{j-1},n_j)\), \(h_j(u)=u/(u+a_j)\). The **spectra** will mean the lists
\[
 x_{j1}\ge\cdots\ge x_{j l_j}\ge0,\qquad
 x_{ji}=\sigma_i(A_j)^2,\qquad \sum_i x_{ji}=n_j.
\]
Let \(X\) be the product of these ordered simplices, with lists extended by zeros when necessary. Set \(x_i=(x_{ji})_j\) and
\[
 \Phi(x)=\sum_{i=1}^{D} f(x_i),\qquad
 \mathcal A_\eta=\{(A_j)_j:\text{all rows have norm one},\ \|Z\|_F^2\ge\eta\},
 \qquad X_\eta=\{x\in X:\Phi(x)\ge\eta\}.
\]
The squared singular values of \(T_j\) are \(h_j(x_{ji})\) by singular value decomposition. The spectra map is continuous.

We will use the following standard facts about sets defined by finite Boolean combinations of polynomial equalities and inequalities over the reals (semialgebraic sets). Projections preserve this class, and a compact set of this class is homeomorphic to a finite simplicial complex. See Michel Coste, [*An Introduction to Semialgebraic Geometry*, Theorems 2.3 and 3.12](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf). In particular a compact semialgebraic set has finitely many components, each open and closed relative to the set and path connected, by grouping simplices linked by intersections. All compact matrix and list sets to which we apply this fact are semialgebraic. Ordered eigenvalues can be specified by orthogonal diagonalization with inequalities, positive definite square roots by their squares and positivity, and inverses by matrix multiplication, followed by projection. Compactness here follows from closed constraints on products of spheres, orthogonal groups or bounded simplices, using continuity of the specified functions.

For a compact space with a finite group acting on it, connectedness of its quotient is equivalent to constancy of every invariant continuous function to \(\{0,1\}\), with the discrete topology. This is the characterization by absence of a separation into two open-and-closed sets. For our compact semialgebraic spaces, the quotient is connected precisely when the group acts transitively on path components. Indeed the orbits of the finitely many components give invariant open-and-closed unions. In that case two points can be joined by an ordinary path after applying a group element to the second. We also use that a continuous surjection from a compact space onto a Hausdorff space is closed, so continuous functions constant on its fibers descend continuously.

## 2. Two connectivity lemmas

### Unit diagonal with a prescribed spectrum

For any real symmetric \(N\times N\) matrix \(H\) of trace \(N\), the set
\[
 \mathcal Q(H)=\{Q\in O(N):\operatorname{diagpart}(QHQ^\top)=I_N\}
\]
is nonempty and connected modulo **left** signed permutations.

To prove this, choose the first row \(u^\top\) with \(\|u\|=1,\ u^\top(H-I)u=0\). Such a vector exists by the mean eigenvalue. The compression of \(H\) to \(u^\perp\) has trace \(N-1\), so induction gives every such row a completion. In dimension one the claim is immediate. In dimension two, when \(H\ne I\), the two isotropic lines for \(H-I\) are perpendicular, so the bases form one signed permutation orbit. For \(H=I\), \(O(N)\) is connected modulo a row sign, since \(SO(N)\) is path connected by successive plane rotations.

For \(N\ge3\) the space of allowed first rows modulo \(u\sim -u\) is connected. If \(H-I\) has kernel, any isotropic vector with nonzero kernel projection can be moved to its kernel projection by shrinking its orthogonal part and normalizing. A vector orthogonal to the kernel can first acquire a kernel component by adding a kernel vector and normalizing. The unit kernel vectors modulo sign form a connected space. If \(H-I\) is nonsingular, its signature is \((p,q)\) with both positive. Scaling the eigencoordinates by square roots of absolute eigenvalues identifies the isotropic lines with
\((S^{p-1}\times S^{q-1})/\{\pm1\}\) under simultaneous sign change, by normalizing the two blocks to equal unit length. This is connected since at least one sphere has positive dimension and the sign identifies the two choices if the other is \(S^0\).

Any continuous signed-permutation-invariant binary function on \(\mathcal Q(H)\) is constant over a given first row by induction on the compression, and unchanged by negating that row. It therefore descends to the connected space of first lines just described, proving the claim.

### Orthogonal alignment at a prescribed gain

Let \(A\) be diagonal with descending entries \(\alpha_i\ge0\), let \(B\) be symmetric positive semidefinite of the same size \(N\) with descending eigenvalues \(\beta_i\), and let \(w_1\ge\cdots\ge w_N\ge0\). On \(O(N)\) consider
\[
 F(O)=\sum_i w_i\lambda_i(A^{1/2} O^\top B O A^{1/2}),
\]
where \(\lambda_i\) are descending eigenvalues. Its maximum is \(\sum_i w_i\alpha_i\beta_i\), and **every nonempty closed superlevel set is connected modulo right multiplication by diagonal signs**.

First assume the spectra of \(A,B\) are simple and positive and the weights positive. Write \(C=O^\top B O\), \(M=A^{1/2}CA^{1/2}\). We have
\[
 F(O)=\max_{W\in\mathcal O_w} \operatorname{tr}(W M),
\]
where \(\mathcal O_w\) is the orthogonal orbit of \(\operatorname{diag}(w)\). Indeed the sum of the Rayleigh quotients on any first \(j\) orthonormal vectors is at most the sum of the top \(j\) eigenvalues, since in an eigenbasis the coefficients lie in \([0,1]\) and sum to \(j\). Sum these inequalities with weights \(w_j-w_{j+1}\), taking \(w_{N+1}=0\), and choose an ordered eigenbasis for equality.

At a local maximum choose \(W\) in such an ordered eigenbasis of \(M\), and hold it fixed. The trace with this \(W\) has a local maximum too, being bounded above by \(F\) and equal there. Differentiating under \(O\mapsto O\exp(sK)\) for all skew matrices \(K\) gives
\[
 [C,A^{1/2}W A^{1/2}]=0 ,
\]
since the trace pairing with every skew matrix annihilates this skew commutator. Thus \(C\) commutes with
\(C^{1/2} A^{1/2}W A^{1/2} C^{1/2}\). Put \(P=C^{1/2}A^{1/2}\). In a singular decomposition of \(P\) whose right basis is the chosen basis of \(M=P^\top P\), the matrices \(PWP^\top\) and \(PP^\top\) have the same left basis, with eigenvalues \(w_i\lambda_i(M)\) and \(\lambda_i(M)\), respectively. Equal products imply equal \(\lambda_i(M)\) since the weights are positive and ordered. Consequently \(PP^\top\) is scalar on every eigenspace of \(PWP^\top\), and commutes with \(C\). Cancelling \(C^{1/2}\) gives \([A,C]=0\).

Hence \(C\) is diagonal. If \(i<j\) but \(C_{ii}<C_{jj}\), a small nonzero rotation of these coordinates increases the two-by-two trace of \(M\) by
\((\alpha_i-\alpha_j)(C_{jj}-C_{ii})\sin^2 s\) at fixed positive determinant. Both the larger block eigenvalue and the sum of the two increase. Every sum of the top \(h\) eigenvalues of the full matrix therefore weakly increases, by maximizing over the number selected from this block. The full trace strictly increases, contradicting local maximality since \(w_N>0\). Thus every local maximum is an ordered eigenbasis of \(B\) up to column signs. Compactness gives the asserted maximum. Each component of a nonempty closed superlevel set contains a local maximum, by maximizing on this compact relatively open component (nearby points outside the superlevel have lower value). All such maxima are related by right signs. This proves the lemma in the simple positive case.

For the general case approximate \(A,B\) in fixed ordered eigenbases by positive simple spectra and \(w\) by positive ordered weights. The resulting functions \(F_\nu\) converge uniformly by continuity on compact parameter ranges, so the maximum formula persists. For a nonempty set \(\{F\ge c\}\) take \(\delta_\nu>\|F_\nu-F\|_\infty\) tending to zero. In the compact metric quotient of \(O(N)\) by right signs, the connected sets \(\{F_\nu\ge c-\delta_\nu\}\) contain \(\{F\ge c\}\) and eventually lie in any neighborhood of it, by compactness and uniform convergence. Here the quotient distance is minimum Frobenius distance over sign choices. A separation of the limiting compact set would give two disjoint open neighborhoods covering these connected sets eventually and meeting both, a contradiction. This includes exact equality thresholds.

## 3. The spectra map preserves components modulo symmetry

We show that \(\mathcal A_\eta\) maps onto \(X_\eta\) and that each fiber is connected modulo the hidden signed permutations. Fix \(x\in X\). Let \(\Sigma_j,\Delta_j\) be rectangular diagonal matrices of the hidden weight sizes with entries \(\sqrt{x_{ji}}\) and \(\sqrt{h_j(x_{ji})}\), respectively. With \(Q_0=I_d\), take
\[
 Q_j\in\mathcal Q(\Sigma_j\Sigma_j^\top),\quad
 O_i\in O(n_i)\quad(0\le i<L),\qquad
 A_j=Q_j\Sigma_j O_{j-1}Q_{j-1}^\top .
\]
The trace condition on \(\Sigma_j\Sigma_j^\top\) holds. This parametrizes all such \(A_j\) by taking full singular decompositions and absorbing the preceding left basis into the new right basis. Replacing \(\Sigma_j\) by \(\Delta_j\) gives \(T_j\), so the gain is
\[
 \|Z\|_F^2=\|\Delta_L O_{L-1}\Delta_{L-1}\cdots O_1\Delta_1\|_F^2. \tag{3}
\]

We first eliminate the \(O_i\) in (3) starting with \(O_1\). For \(1\le i\le L\), write
\[
 P_i=\Delta_L O_{L-1}\cdots O_i\Delta_i,\quad P_L=\Delta_L,\qquad
 F_i=\sum_{u=1}^{n_{i-1}} w^{(i)}_u\lambda_u(P_i^\top P_i),\qquad
 w^{(i)}_u=\prod_{j<i} h_j(x_{ju})
\]
with empty product one and zero padding for each list. Then \(F_1\) is (3).
For fixed later orientations, \(F_i\) for \(i<L\) takes the form of the alignment lemma with
\[
 A=\Delta_i\Delta_i^\top,\qquad B=P_{i+1}^\top P_{i+1},\qquad O=O_i .
\]
Indeed the matrix \(\Delta_i^\top O_i^\top B O_i\Delta_i\) agrees with the one in that lemma after padding or deleting zero rows and columns at the end, and the weights can likewise be padded by zeros or truncated to \(n_i\). They are nonnegative and descending. Therefore \(\max_{O_i} F_i=F_{i+1}\), and every nonempty superlevel fiber in \(O_i\) is connected modulo right diagonal signs. Finally \(F_L=\Phi(x)\) since positions beyond the smallest dimension contribute zero. All \(O_i=I\) attain this maximum. In particular,
\[
 d-R(W)\le \|Z\|_F^2\le \Phi(x) \tag{4}
\]
for live weights, and the image of \(\mathcal A_\eta\) is precisely \(X_\eta\). The second inequality in (4) is the squared Frobenius case of the product bound before Hölder in (0.1) of **schatten-p-deep-linear-critical-exponents-2l-prove**. The orthogonal maximization above proves it independently and also controls the components of the superlevel fibers.

We detail the signs, since arbitrary orthogonal changes of hidden coordinates need not preserve dropout loss. Let \(E_j^0\) be independent diagonal sign matrices of size \(n_j\) for \(1\le j\le L\), and \(E_0^0=I_d\). Let \(\bar E_j\) have size \(n_{j-1}\) with the same first \(l_j\) signs as \(E_j^0\) and remaining signs \(+1\). The transformations
\[
 Q_j\longmapsto Q_j E_j^0,\qquad
 O_i\longmapsto \bar E_{i+1} O_i E_i^0\quad(0\le i<L) \tag{5}
\]
leave the \(A_j\) themselves unchanged because \(E_j^0\Sigma_j\bar E_j=\Sigma_j\). Each tail superlevel \(\{F_i\ge\eta\}\) on \(O_i,\ldots,O_{L-1}\) is invariant under its part of (5), since the same cancellations hold for \(\Delta_j\) up to outer signs.

An invariant continuous binary function on \(\{F_1\ge\eta\}\) in the variables \(O_1,\ldots,O_{L-1}\) is constant. Indeed \(E_1^0\) acts by arbitrary right signs on \(O_1\) alone in these variables. By the alignment lemma the function descends through the projection forgetting \(O_1\) to a continuous function on \(\{F_2\ge\eta\}\), invariant for the remaining signs. Repetition gives a function on a single point when the set is nonempty.

Now pull any continuous hidden-symmetry-invariant binary function on the fixed-\(x\) fiber of \(\mathcal A_\eta\) back to the displayed parametrization. Left multiplying \(Q_j\) by a signed permutation implements the corresponding hidden symmetry. By the unit-diagonal lemma the function is independent of all \(Q_j\). It depends on \(O_0\) only through its determinant, since this variable is unrestricted and each determinant class is path connected. Denote its two continuous values as functions of the remaining orientations by \(v_+,v_-\). By (5) their sum is invariant under the tail signs because changing \(O_0\) can at most interchange the two classes. The preceding descent (or its application to indicators of each possible sum) makes the sum constant. At \(O_1=\cdots=O_{L-1}=I\), simultaneously flipping the first sign in every \(E_j^0\) fixes those orientations and reverses \(\det O_0\). Thus \(v_+=v_-\) there. Their constant sum must be zero or two, proving constancy of the original function.

This proves the fiber claim. In particular, over **any connected component** of \(X_\eta\) there is just one orbit of path components of \(\mathcal A_\eta\). Indeed each orbit indicator on \(\mathcal A_\eta\) descends continuously through the spectra map by compactness and the fiber claim. In the other direction the image of an orbit of path components is connected, since all its components have the same image. This argument supplies paths at the exact threshold without requiring continuous singular decompositions.

### The uniform spectra

Let \(e_r\in X\) have entries \(n_j/r\) for \(i\le r\) and zero otherwise. For \(c=n/r\) the unit-diagonal lemma with spectrum \((c_j I_r,0)\) gives \(F_j\) as \(\sqrt{c_j}\) times the first \(r\) columns of the resulting orthogonal matrix. Thus \(E_r\) is nonempty. For any tuple in \(E_r\), put \(U_0=U,\ U_j=F_j/\sqrt{c_j}\) and \(s_1=1,\ s_{j+1}=s_j\sqrt{(c_j+a_j)/c_j}\) for \(j<L\). Directly,
\[
 S_j=s_j I,\qquad A_j=F_jU_{j-1}^\top,\qquad
 T_j=\sqrt{h_j(c_j)}\,U_j U_{j-1}^\top .
\]
Indeed the first row normalization is as stated, and \(J_j U_j=\sqrt{c_j+a_j}\,U_j\) gives \(W_{j+1} K_j=s_{j+1}F_{j+1}U_j^\top\) for \(j<L\). Then \(Z=\sqrt g\,U_L U^\top\), and \(V K_L=Z^\top\) by \(s_L^2(c_L+a_L)=c_L/g\). The tuple is live with spectra \(e_r\), loss \(R_r\) by (1), and unmasked product \(V K_L Z=g UU^\top\). The family is invariant under \(\mathcal P\).

It follows from (1)–(2) and the component result that live tuples with \(R\le h\) whose spectra lie in the same component of \(X_{d-h}\) can be joined within \(\{R\le h\}\) up to one endpoint symmetry. Normalize both to (2) with \(S_j=I\), use the path in \(\mathcal A_{d-h}\) in (2), then reverse the second normalization with the same symmetry applied throughout. In particular if the component contains \(e_r\), each such tuple has an ordinary path to some point of \(E_r\).

## 4. The scalar curves

Fix \(k\), and abbreviate \(m=k-1,\ b=b^{(k)}(z),\ t=t^{(k)}(z)\).
The ratio \(t_j(t_j+a_j)/(b_j(b_j+a_j))\), with \(b_j=(n_j-t_j)/m\), increases with positive derivative from zero to one on \(0\le t_j\le n_j/k\). Thus the solutions are unique and continuous, \(t_j=O(z)\) near zero, and
\[
 b_j'=-t_j'/m,\qquad
 t_j'=\frac{b_j(b_j+a_j)}{2t_j+a_j+(z/m)(2b_j+a_j)}>0 .
\]
For \(z>0\) put \(Q(z)=f(t)/(z f(b))\). It goes to zero at zero because \(L\ge2\), and \(Q(1)=1\). Since \(\partial_j f(x)=f(x)a_j/[x_j(x_j+a_j)]\) at positive points,
\[
 G_k'=(Q-1)\nabla f(b)\cdot t',\qquad
 z(\log Q)'=\sum_j a_j/\delta_j-1,\qquad
 \delta_j=\frac{m(2t_j+a_j)+z(2b_j+a_j)}{m+z}.
\]
For the second identity the \(j\)-th factor ratio contributes
\(za_jt_j'(1/[t_j(t_j+a_j)]+1/[m b_j(b_j+a_j)])=a_j/\delta_j\).
On \(0<z<1\),
\[
 (m+z)\delta_j'=2(m-z/m)t_j'+2b_j+a_j-\delta_j>0 .
\]
Thus the logarithmic slope decreases strictly from \(L-1\) to \(B_k-1\). When \(B_k\ge1\), \(Q<1\) throughout the interior, so \(G_k\) decreases strictly. When \(B_k<1\), \(Q\) first increases and then decreases to one, crossing one exactly once in the interior. Hence \(G_k\) has a strict minimum there and no other interior stationary point. Its endpoint values are \(d-R_m,d-R_k\), proving all the claimed comparisons.

The curve of lists with \(m\) copies of \(b\), one \(t\), and all other entries zero lies in \(X\) and joins \(e_m\) to \(e_k\). Its least gain is \(d-H_k\). By Section 3 each present edge of the graph joins the corresponding families within the loss sublevel modulo symmetries.

## 5. Every component contains a uniform spectrum

We first record a scalar optimization fact for any vector \(p>0\) (coordinatewise). Write
\[
 V_p(y)=\max_{x\ge0,\ p\cdot x=y} f(x),\qquad y\ge0.
\]
The feasible sets are compact and \(V_p(0)=0\) with continuity at zero. For \(y>0\) a maximizer is positive, and \(\log f\) is strictly concave there since its Hessian is diagonal with entries
\(-a_j(2x_j+a_j)/[x_j(x_j+a_j)]^2\).
The unique maximizer is therefore parametrized by
\[
 u_j(\lambda)(u_j(\lambda)+a_j)=\lambda a_j/p_j,\qquad
 y(\lambda)=p\cdot u(\lambda),\quad\lambda>0. \tag{6}
\]
Indeed \(\nabla\log f(u)=p/\lambda\), and each \(u_j\) increases smoothly from zero to infinity with derivative \(a_j/[p_j(2u_j+a_j)]>0\). The chain rule gives
\[
 V_p'(y(\lambda))=f(u(\lambda))/\lambda,\qquad
 \lambda\frac{d}{d\lambda}\log V_p'(y(\lambda))
 =\sum_j\frac{a_j}{2u_j(\lambda)+a_j}-1. \tag{7}
\]
This last quantity decreases strictly from \(L-1\) to \(-1\). In particular the derivative \(V_p'\) strictly increases and then strictly decreases. Positive solutions of \(\nabla f(x)=p\) must be \(u(f(x))\) with \(V_p'(p\cdot x)=1\), so there are at most two. If there are two, the smaller lies strictly in the region \(V_p''>0\) and the larger in \(V_p''<0\).

Now maximize \(\Phi\) on a nonempty component of \(X_\eta\). As in Section 2 this gives a local maximum on \(X\). Any ordered local maximum is also a local maximum for the same sum with the row lists allowed to be unordered. Indeed sorting every row can only increase the sum, and sorting is continuous. For the inequality, pad to common length, express each \(h_j(x_{ji})\) as the integral over \([0,1]\) of its threshold indicator, and integrate the number of positions exceeding all the respective thresholds. Sorting makes the threshold sets initial segments, maximizing their intersection at every threshold vector.

The first column is positive in every layer. If \(r\) columns have positive product, they are the first \(r\). No layer can spend a positive amount beyond these columns, since transferring a small amount to the first column strictly improves the gain without damaging any positive product. If \(r=1\) the result is \(e_1\). For \(r\ge2\), unrestricted small transfers between active columns force all their gradients to equal a common \(p>0\).

If all active columns agree the result is \(e_r\). Otherwise there are precisely two types \(t<b\) by (6)–(7). Two copies of \(t\) are impossible. At \(T=p\cdot t\) let \(v\) be the derivative of the optimizer \(u\) with respect to cost \(y\). The second derivative of \(V_p\) there is \(v^\top\nabla^2 f(t)v>0\), since the optimizer's second derivative pairs to zero with \(p=\nabla f(t)\) by its linear cost constraint. Varying two copies to \(t\pm s v\) therefore strictly improves the sum for small nonzero \(s\).

With just one copy of \(t\), we have \((r-1)b+t=n\). Equality of the gradients forces
\(t_j(t_j+a_j)=z b_j(b_j+a_j)\) with \(z=f(t)/f(b)\in(0,1)\). This is an interior stationary point of the curve in Section 4 for \(k=r\), hence a strict minimum along that curve, impossible at a local maximum. Thus every component contains \(e_r\) for some \(r\). In fact if \(r>1\) at the maximum then \(B_r<1\), by the endpoint monotonicity in Section 4.

It follows that every ordinary path component of \(\{R\le h\}\) meets some \(E_r\), by making a tuple live and applying Section 3. In particular there are no sublevel points below \(\min_r R_r\).

## 6. Which ranks lie on either side of a missing edge?

Fix \(k\) with \(B_k<1\) and abbreviate \(m=k-1,\ b=b^{(k)}(z_k),\ t=t^k,\ p=p^k,\ S=p\cdot b,\ T=p\cdot t\). Then \(0<T<S\), \(\nabla f(b)=\nabla f(t)=p\), and \(p\cdot n=m S+T\). By (6)–(7), \(V_p'(T)=V_p'(S)=1\), with derivative less than one below \(T\) and above \(S\), and greater than one between. Maximizing \(V_p(y)-y\) separately on the two sides of \(T\) gives
\[
 f(x)\le p\cdot x\quad(p\cdot x\le T),\qquad
 f(x)\le f(b)+p\cdot x-S\quad(p\cdot x\ge T).
\]
At equality of cost \(p\cdot x=T\) we also have \(f(x)\le f(t)\). Thus if \(p\cdot x_k=T\) in the ordered lists, use the second bound for \(i<k\), the fixed-cost value at \(k\), and the first bound for \(i>k\). Since \(\sum_{i\le D}x_i\le n\) coordinatewise,
\[
 \Phi(x)\le m f(b)+f(t)+p\cdot n-m S-T=d-H_k. \tag{8}
\]
In particular (4) rules out equality of cost for any live tuple of loss less than \(H_k\).

The sign of \(p\cdot x_k-T\) is constant along live paths strictly below \(H_k\). It is also the same at any two live endpoints joined by an arbitrary path strictly below \(H_k\). To see this, interpolate polygonally with fixed endpoints on a sufficiently fine mesh with at least one interior vertex. Perturb the interior vertices successively, row by row for hidden weights, avoiding the span of the preceding row and at the last vertex also the span of the fixed terminal row. Finite unions of lines have dense complement in each row space of dimension at least two. Thus perturbations can be arbitrarily small and every segment has nonzero hidden rows. Uniform approximation follows from uniform continuity on the path and the bound by the largest vertex perturbation. By continuity of the polynomial loss on a compact neighborhood of the path, the approximations eventually stay strictly below \(H_k\). This proves the assertion. Together with the constant-loss paths for making weights live it proves independence of the test at loss below \(H_k\). Signed permutations do not alter the test on live tuples, so the bit is constant on every component modulo symmetry at levels \(h<H_k\).

For \(r<k\) the bit at \(E_r\) is zero. For \(q\ge k\) it is important that \(p\cdot(n/q)\) could be small. We show that
\[
 q\ge k,\quad R_q<H_k\quad\Longrightarrow\quad p\cdot(n/q)>T . \tag{9}
\]
Indeed \(V_p\) is convex on \([0,T]\) by (7), so \(V_p(y)\le y f(t)/T\) there. Also, for \(x=b,t\),
\[
 \frac{p\cdot x}{f(x)}=\sum_j\frac{a_j}{x_j+a_j}.
\]
Hence \(f(b)/S>f(t)/T\). If \(p\cdot(n/q)\le T\), then
\[
 q f(n/q)\le q V_p(p\cdot n/q)
 \le (mS+T)\frac{f(t)}{T}<m f(b)+f(t)=d-H_k .
\]
This proves (9). Thus whenever the edge is absent, every present vertex on the higher side has bit one, even far above \(k\).

If \(B_k\ge1\), the sum \(B_i\) increases with \(i\), so \(R_i>R_{i-1}\) for all \(i\ge k\) by Section 4. At any level \(h<H_k=R_k\) there are no vertices on the higher side.

## 7. Classification and attainment

Fix a real level \(h\). The graph is a subgraph of a line, since \(H_k\ge\max(R_{k-1},R_k)\). All of \(E_r\) for a present vertex lies in a single component modulo symmetry by Section 3. Present edges join the corresponding components by Section 4, and Section 5 shows that every component is reached. If two present vertices \(r<q\) are in distinct graph components, some intervening edge \(k\) has \(H_k>h\). By Section 6 it must have \(B_k<1\), and its test distinguishes these vertices and their entire components. This proves bijectivity. Compatibility as \(h\) increases holds because the representative sets \(E_r\) are unchanged.

For arbitrary endpoints, denote by \(h_*\) the maximum in the proposed endpoint formula, using any allowed choices. Every path to a signed permutation of the second endpoint has peak at least both endpoint losses. If its peak were below any \(H_k\) included in the maximum, Section 6 would give equal bits, a contradiction. Conversely at level \(h_*\) choose a vertex representing the component of each endpoint. Distinct graph components would force an intervening strict edge of height \(H_k>h_*\) with different endpoint bits, impossible by definition. Thus an ordinary path exists to a signed permutation of the second endpoint at level \(h_*\), proving equality and attainment. Choices affecting bits at \(R\ge H_k\) cannot change the maximum.

Finally, \(E_r\) and \(E_q\) are invariant under all hidden signed permutations. A path between the families at a given level exists exactly when their vertices are present and joined, since an endpoint symmetry leaves that endpoint inside its family. For \(r<q\) the smallest such level is \(\max_{r<k\le q}H_k\), and the path exists at that level. This proves the ordinary free-endpoint law, including the adjacent case. \(\square\)


## 8. Exact instance

In the four-dimensional example, write \(x=t_j\) for the common last allocation and \(b=(4-x)/m\) for the common large allocation. The gain on each edge is \(m(b/(b+2))^2+(x/(x+2))^2\). For \(k=2\) its excess over \(7/16\) is
\[
 \frac{(5x^2-20x+4)^2}{16(x-6)^2(x+2)^2},
\]
zero at \(x=2-4/\sqrt5\) in the allowed interval. For \(k=3\) the excess has denominator \(16(x-8)^2(x+2)^2\) and numerator
\(41x^4-300x^3+612x^2-320x+256\). Substitution of \(x=4u/[3(1+u)]\) and multiplication of this numerator by \((1+u)^4\) gives
\[
 (64/81)(425u^4+1530u^3+1701u^2+756u+324),
\]
positive for \(u\ge0\) with positive leading coefficient, covering \(0\le x\le4/3\) including the limit. For \(k=4\), \(B_4=1\) and the minimum gain is \(4/9\). Thus \(H_2=57/16\) is the largest intervening barrier. At ranks one and four the gain before rescaling is \(4/9\). Equation (1) gives loss \(4-(1-1/100)4/9=89/25\) after rescaling, strictly less than \(H_2\). Output rescaling leaves the spectra unchanged, so the two bits at edge two differ by (9) and the lower-rank formula. The endpoint formula now gives the asserted value.
