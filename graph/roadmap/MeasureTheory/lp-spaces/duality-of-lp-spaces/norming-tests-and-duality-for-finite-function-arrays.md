# Norming tests and duality for finite arrays of $L^p$ functions

Let $\Omega\subseteq\mathbb R^n$ be open, $m\ge1$, $1<p<\infty$, and $p'=p/(p-1)$. For $r=p,p'$ give the full product $X_r=L^r(\Omega;\mathbb R)^m$ the norm

$$
N_r(h)=\left(\sum_{j=1}^m \int_\Omega |h_j(x)|^r\,dx\right)^{1/r}.
$$

Here $dx$ denotes Lebesgue measure. Pair $f\in X_p$ and $g\in X_{p'}$ by $B(f,g)=\sum_{j=1}^m\int_\Omega f_jg_j\,dx$.

**An attaining test.** If $N_p(f)>0$, set $\operatorname{sgn}(0)=0$ and take

$$
g_j(x)=\frac{\operatorname{sgn}(f_j(x))\,|f_j(x)|^{p-1}}{N_p(f)^{p-1}},\qquad j=1,\ldots,m.
$$

Then $N_{p'}(g)=1$ and $B(f,g)=N_p(f)$. The numerator uses each component separately; the denominator is one number for the entire array, not a pointwise vector length. For every $f$, including $f=0$, $N_p(f)=\sup_{N_{p'}(h)\le1}|B(f,h)|$.

**The full product dual.** Every bounded real linear functional $L$ on $X_p$ has a unique density $g\in X_{p'}$ (up to almost-everywhere equality in each coordinate) such that $L(f)=B(f,g)$ for all $f\in X_p$. Its operator norm is $N_{p'}(g)$.

## Depends on

- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)

## Proof sketch

Hölder’s inequality on $\Omega$ in each coordinate, then Hölder’s inequality for the finite sum, give $|B(f,h)|\le N_p(f)N_{p'}(h)$. For the displayed test, $(p-1)p'=p$, so $\sum_j\int|g_j|^{p'}=N_p(f)^{-p}\sum_j\int |f_j|^p=1$. Also $\sum_j\int f_jg_j=N_p(f)^p/N_p(f)^{p-1}=N_p(f)$. At $N_p(f)=0$ the pairing is identically zero; no normalized test is needed.

Insert an arbitrary scalar $v\in L^p(\Omega)$ in slot $j$, leaving all other slots zero. This is an isometry, so $v\mapsto L(0,\ldots,v,\ldots,0)$ is a bounded scalar functional. Scalar duality supplies its unique density $g_j$. Summing the coordinate identities gives $L(f)=B(f,g)$ for every array. Testing just one slot at a time forces uniqueness of each $g_j$; this is where unrestricted choice of the entire input array matters. Hölder gives $\|L\|\le N_{p'}(g)$. For $g\ne0$, use the attaining test with $p$ and $p'$ interchanged to get the opposite inequality. For $g=0$ both norms vanish.

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): use first Lebesgue measure and then counting measure on the finite index set.
- [The integral representation of the dual of $L^p$ for $1<p<\infty$](dual-lp-interior.md): represent the scalar functional obtained by insertion in a single coordinate.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.3, coordinate norm and inequality (2.8), p. 36](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=39); [attaining test and Lemma 2.9, p. 37](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=40); [coordinate representation, norm and uniqueness, pp. 38–39](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=41).

## Related topics

- [Dual of $\ell^p$ is isometric to $\ell^q$](../../../Analysis/banach-spaces/sequence-spaces/duals-of-p-and-c/lp-dual-equiv.md): the corresponding counting-measure pairing of scalar sequences.
