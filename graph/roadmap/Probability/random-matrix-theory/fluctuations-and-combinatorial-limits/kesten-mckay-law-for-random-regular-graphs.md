# Kesten-McKay law for random regular graphs

For sequences of d-regular graphs with few short cycles, in particular random regular graphs, the adjacency spectrum converges to the Kesten-McKay law, the spectral measure of the infinite d-regular tree.

**Theorem (McKay; Kesten).** Fix $d\ge3$. Let $G_n$ be a sequence of $d$-regular graphs on $n$ vertices such that for every $k\ge3$ the number of cycles of length $k$ in $G_n$ is $o(n)$ as $n\to\infty$ (which holds with probability tending to one for uniformly random $d$-regular graphs). Then the empirical spectral distribution of the adjacency matrix of $G_n$ converges weakly to the Kesten-McKay law with density

$$
\kappa_d(x)=\frac{d\sqrt{4(d-1)-x^2}}{2\pi\,(d^2-x^2)},\qquad|x|\le2\sqrt{d-1},
$$

which is the spectral measure at the root of the infinite $d$-regular tree, computed by Kesten from the return probabilities of simple random walk on the free group.

## Expansion

The $k$-th moment of the empirical spectral distribution equals $n^{-1}\operatorname{tr}A_n^k$, the normalized number of closed walks of length $k$ in $G_n$. Vertices whose radius-$\lceil k/2\rceil$ neighbourhood is a tree contribute exactly the number $t_k$ of closed walks of length $k$ at the root of the infinite $d$-regular tree, and the cycle condition shows the remaining vertices are $o(n)$. Kesten's computation of the root Green function of the tree, $\sum_kt_kz^{-k-1}=\frac{2(d-1)}{(d-2)z+d\sqrt{z^2-4(d-1)}}$, identifies $t_k$ with the moments of $\kappa_d$ (for example $t_2=d$ and $t_4=d(2d-1)$). Since all laws involved are supported in $[-d,d]$, moment determinacy of compactly supported measures gives weak convergence. Pages needed: walk counting and local tree-likeness, and the regular-tree Green function.

## Depends on

- [Empirical spectral measure of a Hermitian matrix](../../high-dimensional-probability/wigner-s-semicircle-law/empirical-spectral-measure-herm.md)

## Proof depends on

- [Empirical spectral measure of a Hermitian matrix](../../high-dimensional-probability/wigner-s-semicircle-law/empirical-spectral-measure-herm.md)
- [Hausdorff moment determinacy on [0, 1]](../../../Analysis/harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md)

## Sources

- B. D. McKay, The expected eigenvalue distribution of a large regular graph, Linear Algebra and its Applications 40 (1981), 203-216, main theorem, <https://doi.org/10.1016/0024-3795(81)90150-6>
- H. Kesten, Symmetric random walks on groups, Transactions of the American Mathematical Society 92(2) (1959), 336-354, <https://doi.org/10.1090/S0002-9947-1959-0109367-6>
