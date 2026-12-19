# Entire approximation of smooth CR data from a fixed slice

**Lemma (Lebl, §3.3, proof of Theorem 3.3.1, pp. 120–125).** Let $n\ge1$, let $M\subseteq\mathbb C^n$ be a smooth real hypersurface, and let $p\in M$. Use Euclidean norms for vectors. There exist complex affine coordinates centered at $p$ in which the real tangent hyperplane is $\operatorname{Im}z_n=0$ and $M$ is locally the graph $z(x,s)=x+i\varphi(x,s)$, where $x\in\mathbb R^n$, $s\in\mathbb R^{n-1}$, and $\varphi(x,s)=(s,\psi(x,s))$ for a smooth real-valued $\psi$ with $\psi(0,0)=0$ and $D\psi(0,0)=0$. Write $D_x z(x,s)=I+iD_x\varphi(x,s)$ for the derivative in the $x$ variables. In these coordinates there exist radii $r,d>0$ and a smooth cutoff $g:\mathbb R^n\to[0,1]$, equal to one on $\|x\|\le r/2$ and zero on $\|x\|\ge r$, with the following property. For every smooth CR function $f$ on $M$ and every positive integer $\ell$, the function

$$
F_\ell(w)=\left(\frac{\ell}{\pi}\right)^{n/2}\int_{\|x\|\le r}e^{-\ell q(w-z(x,0))}g(x)f(z(x,0))\det D_xz(x,0)\,dx,\qquad q(v)=\sum_{j=1}^n v_j^2,
$$

where $q$ is defined for $v\in\mathbb C^n$, is entire in $w\in\mathbb C^n$. As $\ell\to\infty$, the functions $F_\ell$ converge uniformly to $f$ on the compact relative neighborhood $K=z(\{(u,s):\|u\|\le r/4,\ \|s\|\le d\})$ of $p$ in $M$.

## Depends on

- [Bar Deriv Along](../../../../../Analysis/complex-analysis/several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Local defining function](../../../curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md)
- [Existence of smooth partitions of unity](../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [Uniform comparison of Gaussian integrals on CR slices](uniform-gaussian-slice-comparison.md)
- [Uniform Gaussian recovery on the evaluation slice](uniform-gaussian-recovery-on-a-slice.md)

## Proof

Choose the affine coordinates so the real tangent hyperplane at $p$ is $\operatorname{Im}z_n=0$. The local graph then has the stated first-order vanishing. Use the induced Euclidean operator norms for $D_x\varphi$ and $D_s\varphi$. Choose a closed product of balls in that chart small enough that $\|D_x\varphi\|\le1/4$ on it. Choose a bound $L\ge 0$ for $\|D_s\varphi\|$ there, and shrink the transverse radius $d$ if needed so that $2Ld\le r/16$. The radii and the cutoff are chosen using the chart alone. The smaller product used to define $K$ is compact and contains a parameter neighborhood of the origin.

For each fixed $\ell$, the exponential is entire in $w$. On any compact set of $w$ values, it and its first $w$ derivatives are bounded uniformly over the compact integration ball, which justifies holomorphic differentiation under the integral. For $w=z(u,s)\in K$, replace the reference slice $0$ in the integral by the slice $s$. The comparison lemma bounds the resulting change by $C\ell^{n/2}e^{-\ell r^2/64}$, uniformly on $K$. The integral on slice $s$ converges to $f(z(u,s))$ uniformly in $(u,s)$ by the recovery lemma. Adding the two errors proves the claimed uniform approximation by $F_\ell$.

For the polynomial conclusion of Theorem 3.3.1, choose a Taylor polynomial of each $F_\ell$ with uniform error at most $1/\ell$ on $K$. The triangle inequality proves convergence to $f$ on $K$, and the complex affine coordinate change preserves holomorphic polynomials.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5, §3.3, proof of Theorem 3.3.1, p. 120 for the graph and choice of compact neighborhood, equation (3.1) and the definition of the entire approximants on p. 122, Claim 3.3.6 on pp. 122–123, and Claim 3.3.7, Exercise 3.3.8, and the Taylor-polynomial conclusion on pp. 124–125.
