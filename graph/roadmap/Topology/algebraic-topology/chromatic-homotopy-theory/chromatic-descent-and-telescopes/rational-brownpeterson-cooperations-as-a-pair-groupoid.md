# Rational Brown–Peterson cooperations as a pair groupoid

Fix a prime $p$, including $p=2$. Put $A=\mathbb Q\otimes_{\mathbb Z}BP_*$ and $\Gamma=\mathbb Q\otimes_{\mathbb Z}BP_*BP$. The left and right units induce a graded algebra isomorphism

$$
A\otimes_{\mathbb Q}A\xrightarrow{\ \cong\ }\Gamma,\qquad a\otimes b\longmapsto\eta_L(a)\eta_R(b).
$$

This identifies the rational Hopf algebroid with the pair groupoid: there is exactly one strict coordinate change between each ordered pair of rational $p$-typical laws. The counit multiplies the two tensor factors, the coproduct inserts a unit between them, and inversion interchanges them.

Write $\sum_{i\ge0}\ell_i X^{p^i}$ for the universal rational logarithm, with $\ell_0=1$. Use the strict change from the right law to the left law and write it as the sum, in the left formal group law, of $t_j X^{p^j}$ for $j\ge0$, with $t_0=1$. Then for $n\ge1$,

$$
\eta_R(\ell_n)=\sum_{i=0}^n\eta_L(\ell_i)t_{n-i}^{p^i}.
$$

In particular $t_n$ is a nonzero rational multiple of $\eta_R(v_n)-\eta_L(v_n)$ modulo sums of products of at least two positive-degree generators of lower index. Here $v_n$ is the polynomial generator of $BP_*$ of degree $2(p^n-1)$. The isomorphism is asserted only after rationalization.

## Depends on

- [The Brown–Peterson spectrum](../../complex-oriented-cohomology/brown-peterson-spectrum.md)
- [Brown–Peterson cooperations](../../complex-oriented-cohomology/bp-cooperations.md): the two units classify the two laws, and composition of strict changes gives the coproduct.
- [$p$-typical formal group laws](../../complex-oriented-cohomology/p-typical-formal-groups.md): the rational logarithm has only powers $X^{p^i}$.
- [Strict isomorphisms of formal group laws](../../complex-oriented-cohomology/formal-group-isomorphisms.md)

## Proof depends on

- [Yoneda lemma, covariant form](../../../../CategoryTheory/categories-and-functors/yoneda-lemma-and-representable-functors/yoneda-lemma.md): the two universal laws determine a unique strict change over a rational algebra, identifying the representing rings.

## Sources

The rational coordinate comparison is derived here. For the chromatic Ext computation in which it is used:

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 5, Theorem 5.2.1, pp. 158–159 (not read; unverified).
