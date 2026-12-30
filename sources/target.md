# Exact loss barriers between arbitrary deep linear networks with dropout

## Model and symmetries

Let \(L,d,n_1,\ldots,n_L\) be integers at least two, \(n_0=n_{L+1}=d\),
\(n=(n_1,\ldots,n_L)\), \(D=\min(d,n_1,\ldots,n_L)\), and \(a_j>0\)
for \(1\le j\le L\). The weight space is the Euclidean product of the real matrix spaces
\(W_j\in\mathbb R^{n_j\times n_{j-1}}\), \(1\le j\le L+1\).
With independent diagonal masks \(D_j\) of size \(n_j\), define
\[
 R(W)=\mathbb E\|W_{L+1}D_L W_L\cdots D_1W_1-I_d\|_F^2 .
\]
Here the squared Frobenius norm sums squares of entries. The diagonal entries in each layer are independent, each equal to \(1+a_j\) with probability \(1/(1+a_j)\) and zero otherwise. More generally the theorem allows independent layers with pairwise uncorrelated real diagonal entries in layer \(j\) of mean one and variance \(a_j\).

Let \(\mathcal P\) be the group of tuples of signed permutation matrices \(P_j\) of sizes \(n_j\), \(1\le j\le L\), with \(P_0=P_{L+1}=I_d\). Write
\((P W)_j=P_jW_jP_{j-1}^{\top}\).
For arbitrary tuples \(W,W'\) put
\[
 \mathcal H(W,W')=\inf_{P\in\mathcal P,\ \gamma(0)=W,\ \gamma(1)=P W'}
 \max_{s\in[0,1]} R(\gamma(s)).
\]
All paths in this statement are continuous in the full weight space, with no restrictions on intermediate weights. At level \(h\), two points of \(\{R\le h\}\) are in the same **component modulo signed permutations** if a path in this sublevel set joins the first point to some signed permutation of the second.

## Rank levels

Write \(f(x)=\prod_{j=1}^L x_j/(x_j+a_j)\) on \([0,\infty)^L\).
For \(1\le r\le D\), let \(c=n/r,\ g=f(c),\ R_r=d-rg\).
Define \(E_r\) by
\[
 W_1=F_1U^\top,\quad W_j=F_jF_{j-1}^\top/c_{j-1}\quad(2\le j\le L),\quad
 W_{L+1}=gUF_L^\top/c_L ,
\]
where \(U\in\mathbb R^{d\times r}\) has orthonormal columns and
\(F_j\in\mathbb R^{n_j\times r}\) has unit rows and \(F_j^\top F_j=c_j I_r\).

For every \(2\le k\le D\), set \(m=k-1\). For \(0\le z\le1\) let \(b=b^{(k)}(z)\) and \(t=t^{(k)}(z)\) be the unique coordinatewise solutions of
\[
 0\le t_j\le b_j,\qquad m b_j+t_j=n_j,\qquad
 t_j(t_j+a_j)=z b_j(b_j+a_j).
\]
Define
\[
 G_k(z)=m f(b)+f(t),\qquad H_k=d-\min_{[0,1]}G_k,\qquad
 B_k=\sum_{j=1}^L\frac{a_j}{2n_j/k+a_j}.
\]
For \(B_k<1\) let \(z_k\) be the unique root in \((0,1)\) of \(f(t)=z f(b)\), set
\(t^k=t^{(k)}(z_k)\), and put \(p^k=\nabla f(t^k)\).

## Endpoint tests

A tuple is called live if all rows of \(W_1,\ldots,W_L\) are nonzero. To evaluate the tests at any tuple, first make it live. Process hidden layers in increasing order. For each currently zero row set the corresponding column of the next weight to zero, then replace the row by any nonzero row. Use the resulting weights for the following recursion. Start from \(K_0=I_d\) and for \(1\le j\le L\) let
\[
 Z_j=W_j K_{j-1},\qquad S_j=\operatorname{diag}\big(\|(Z_j)_{i,:}\|_2\big)_{i=1}^{n_j},
 \quad A_j=S_j^{-1}Z_j,\qquad
 K_j=S_j(A_jA_j^\top+a_j I_{n_j})^{1/2}
\]
with positive definite square roots. For \(2\le k\le D\) put
\(x_k(W)=(\sigma_k(A_j)^2)_{j=1}^L\), using descending singular values with multiplicities. For \(B_k<1\) define the bit
\[
 \epsilon_k(W)=\mathbf 1\{p^k\cdot x_k(W)>p^k\cdot t^k\}.
\]

## Theorem

For every pair of weight tuples the infimum is attained and
\[
\boxed{\displaystyle
 \mathcal H(W,W')=
 \max\big(\{R(W),R(W')\}\ \cup\
 \{H_k:2\le k\le D,\ B_k<1,\ \epsilon_k(W)\ne\epsilon_k(W')\}\big).}
\]
The formula holds for every choice in making each endpoint live. For \(R(W)<H_k\) with \(B_k<1\), the test at \(k\) never has equality and its bit is independent of those choices.

More precisely the following statements hold.

1. Each \(E_r\) is nonempty and has constant loss \(R_r\) and unmasked product of rank \(r\). The minimizer of \(G_k\) is unique. For \(B_k<1\) it is \(z_k\) and \(H_k>\max(R_{k-1},R_k)\). For \(B_k\ge1\) it is 1 and \(H_k=R_k>R_{k-1}\).
2. For every real \(h\), form the graph with vertices \(r\) for \(R_r\le h\) and edges \((k-1,k)\) for \(H_k\le h\). Sending each vertex to the component containing \(E_r\) induces a bijection of graph components with the components of \(\{R\le h\}\) modulo signed permutations. This correspondence respects inclusions as \(h\) increases. Every ordinary path component of the sublevel set meets some \(E_r\). In particular \(\min_W R(W)=\min_r R_r\).
3. For any \(1\le r<q\le D\), with endpoints free in their respective families, the ordinary path minimum exists and equals
\[
 \boxed{\displaystyle\min_{\gamma(0)\in E_q,\ \gamma(1)\in E_r}
       \max_{s\in[0,1]}R(\gamma(s))=\max_{r<k\le q} H_k .}
\]
This last formula involves no identification of weights by symmetries.

**Exact instance.** Let \(L=2,\ d=n_1=n_2=4,\ a_1=a_2=2\). For an arbitrary tuple in \(E_4\) and one in \(E_1\), multiply just the output matrix of each by \(9/10\) to obtain \(W,W'\). Both losses equal \(89/25\), and \(\mathcal H(W,W')=57/16\). The ordinary free-endpoint minimum from \(E_4\) to \(E_1\) is also \(57/16\).
