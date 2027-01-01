# The Hopf invariant as a square in the K-theory of the cone

Let $k\ge 1$ be an integer and $f:S^{4k-1}\to S^{2k}$ a based continuous
map. Write $C_f=S^{2k}\cup_f D^{4k}$, let $i:S^{2k}\to C_f$ include the
bottom sphere and let $q:C_f\to S^{4k}$ collapse it. The sequence of
reduced complex $K$-groups

$$
0\longrightarrow\widetilde K^0(S^{4k})\xrightarrow{q^*}
\widetilde K^0(C_f)\xrightarrow{i^*}\widetilde K^0(S^{2k})
\longrightarrow 0
$$

is exact. Choose generators $a$ and $b$ on $S^{2k}$ and $S^{4k}$,
respectively. For any lift $u$ of $a$ along $i^*$, put $v=q^*b$. Then
$u,v$ form a free abelian basis of $\widetilde K^0(C_f)$ and

$$
u^2=H(f)\,v.
$$

Here $H(f)$ uses the integral generators $x,y$ of the cone in degrees
$2k,4k$ with $i^*x=\operatorname{ch}(a)$ and
$y=q^*\operatorname{ch}(b)$ after rationalization. Thus the sign of the
coefficient is fixed by the same top generator as in $x\smile x=H(f)y$.

## Depends on

- [The topological mapping cone](../../../not-yet-classified/mapping-cone/mapping-cone.md)
- [Inclusion of the target into the cone](../../../not-yet-classified/mapping-cone/mapping-cone-inclusion.md)
- [Integral Hopf invariant](hopf-invariant.md)
- [Complex topological K-theory in degree zero](../complex-k-theory.md)
- [Chern character and integral generators on even spheres](chern-character-even-spheres.md)

## Proof depends on

- [Cofiber exactness in reduced complex K-theory](complex-k-cofiber-exactness.md)
- [Complex Bott periodicity](../bott-periodicity.md)
- [The cohomology long exact sequence of a pair](../../homology-cohomology/cohomology-long-exact-sequence-pair.md)

## Sources

- J. P. May, [*A Concise Course in Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, author's revised PDF, Chapter 24, §6, pp. 215–216, the cofiber diagram and comparison of the two square coefficients; §4, p. 212, for normalization.
