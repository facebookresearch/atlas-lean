# Reverse moment matching with a Gaussian component for generalized Wigner matrices

Fix a real $p\ge 4$. For each $N\ge 2$ let $H_N=(h_{ij})$ be real symmetric ($\beta=1$)
or complex Hermitian ($\beta=2$), with independent centered upper-triangular entries.
Write $v_{ij}=\mathbb E|h_{ij}|^2$. Assume, with constants $c,C,L>0$ independent of size and indices,

$$
\sum_j v_{ij}=1,\qquad c\le N v_{ij}\le C,\qquad
\mathbb E|\sqrt N h_{ij}|^p\le L.
$$

For each complex off-diagonal entry require comparable real and imaginary variances
(with uniform constants), and either independence of the two components or a covariance
matrix proportional to the identity. The diagonal is real.

Let $G_N$ have the matching GOE or GUE law: independent centered Gaussian coordinates
above and on the diagonal, off-diagonal variance $1/N$ (split equally in the complex case)
and diagonal variance $2/(\beta N)$. Put

$$
D_N=\sqrt{\frac{N}{N+2/\beta-1}}\,G_N.
$$

There are constants $0<s_0<1$ and $K>0$ such that for every $N$ and $0<s<s_0$
there is a seed $X_N(s)$ independent of $G_N$ for which

$$
M_N(s)=\sqrt{1-s}\,X_N(s)+\sqrt{s}\,D_N
$$

matches $H_N$ as follows. For each upper-triangular position let $z=\sqrt N h_{ij}$ and
$w=\sqrt N M_N(s)_{ij}$. For nonnegative integers $a,b$ define
$m_{a,b}(u)=\mathbb E[(\operatorname{Re}u)^a(\operatorname{Im}u)^b]$. Then

$$
m_{a,b}(w)=m_{a,b}(z)\quad(1\le a+b\le 3),\qquad
|m_{a,b}(w)-m_{a,b}(z)|\le Ks\quad(a+b=4).
$$

Both $X_N(s)$ and $M_N(s)$ satisfy the same family conditions as $H_N$, allowing new
constants uniform in $N,s,i,j$. At complex positions one can preserve independent
components where required, or scalar covariance where required, including rotational
invariance if imposed in the latter case.

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)

## Proof depends on

None.

## Expansion

Separate the one-entry construction for a real coordinate from the joint construction
for an isotropic pair. The seed needs uniform moment bounds and variance row sums one,
including the diagonal contribution in the real symmetric case.

## Sources

The matching result with the row-normalized Gaussian component is derived here.

- P. Bourgade, L. Erdős, H.-T. Yau and J. Yin, [*Fixed energy universality for generalized Wigner matrices*](https://doi.org/10.1002/cpa.21624), Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, Definition 2.1 and (2.1) (not read; unverified). The reference is for the matrix conventions only.
