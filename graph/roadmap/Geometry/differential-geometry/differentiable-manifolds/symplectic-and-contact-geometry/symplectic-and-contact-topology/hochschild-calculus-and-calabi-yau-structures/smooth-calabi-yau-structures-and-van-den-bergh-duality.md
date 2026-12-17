# Smooth Calabi–Yau structures and Van den Bergh duality

A smooth (left or non-compact) $n$-Calabi–Yau structure on a homologically smooth $A_\infty$-category is a nondegenerate negative cyclic class of degree $-n$, inducing an equivalence $\mathcal A^![n] \xrightarrow{\sim} \mathcal A_\Delta$ and Van den Bergh duality $HH_{*-n}(\mathcal A, \mathcal M) \xrightarrow{\sim} HH^*(\mathcal A, \mathcal M)$ for every bimodule.

Let $\mathcal A$ be a homologically smooth, cohomologically unital $A_\infty$-category over a field $\mathbb K$ and let $n \in \mathbb Z$.

1. **Smooth (left) $n$-Calabi–Yau structure:** Since $\mathcal A$ is homologically smooth, the evaluation map $HH_{-n}(\mathcal A) \cong H^{-n}(\mathcal A_\Delta \otimes_{\mathcal A\text{-}\mathcal A} \mathcal A_\Delta) \xrightarrow{\sim} \operatorname{Hom}_{D(\mathcal A\text{-}\mathcal A)}(\mathcal A^![n], \mathcal A_\Delta)$ associates to any Hochschild cycle $\sigma \in HH_{-n}(\mathcal A)$ a bimodule morphism $\Phi_\sigma : \mathcal A^![n] \to \mathcal A_\Delta$. A **smooth (left) $n$-Calabi–Yau structure** on $\mathcal A$ is a negative cyclic class $\tilde\sigma \in HC^-_{-n}(\mathcal A)$ whose image $\sigma \in HH_{-n}(\mathcal A)$ makes $\Phi_\sigma : \mathcal A^![n] \xrightarrow{\sim} \mathcal A_\Delta$ a quasi-isomorphism of $(\mathcal A, \mathcal A)$-bimodules.

2. **Van den Bergh / non-compact Poincaré duality:** If $\mathcal A$ carries a weak smooth $n$-Calabi–Yau class $\sigma \in HH_{-n}(\mathcal A)$ (meaning $\Phi_\sigma : \mathcal A^![n] \xrightarrow{\sim} \mathcal A_\Delta$), then for every $(\mathcal A, \mathcal A)$-$A_\infty$-bimodule $\mathcal M$, tensoring $\Phi_\sigma^{-1}$ with $\mathcal M$ induces a natural isomorphism

$$
HH_{*-n}(\mathcal A, \mathcal M) \xrightarrow{\;\sim\;} HH^*(\mathcal A, \mathcal M).
$$

In particular, for $\mathcal M = \mathcal A_\Delta$, its inverse is given explicitly by capping with $\sigma$, $\iota_{(-)}(\sigma) : HH^*(\mathcal A) \xrightarrow{\sim} HH_{*-n}(\mathcal A)$ (identifying $HH^*(\mathcal A)$ as a Batalin–Vilkovisky algebra when $\sigma$ lifts to $HC^-_{-n}(\mathcal A)$).

3. **Smooth-and-proper duality:** When $\mathcal A$ is both homologically smooth and proper, contraction against the nondegenerate categorical Mukai pairing (and its cyclic lift) yields a bijection between smooth (left) and proper (right) $n$-Calabi–Yau structures.

## Depends on

- [Homologically smooth and proper $A_\infty$-categories](homologically-smooth-and-proper-a-infinity-categories.md)
- [Non-commutative calculus on Hochschild cohomology and homology](non-commutative-calculus-on-hochschild-homology-and-cohomology.md)
- [Negative cyclic left cy map](../../../../../../AlgebraicGeometry/derived-algebraic-geometry/calabi-yau-structures-and-cyclic-homology-of-dg/relative-calabi-yau-foundations/negative-cyclic-left-cy-map.md)

## Proof depends on

- [Homologically smooth and proper $A_\infty$-categories](homologically-smooth-and-proper-a-infinity-categories.md)
- [Non-commutative calculus on Hochschild cohomology and homology](non-commutative-calculus-on-hochschild-homology-and-cohomology.md)
- [Negative cyclic left cy map](../../../../../../AlgebraicGeometry/derived-algebraic-geometry/calabi-yau-structures-and-cyclic-homology-of-dg/relative-calabi-yau-foundations/negative-cyclic-left-cy-map.md)
- [Smooth dg trace duality](../../../../../../AlgebraicGeometry/derived-algebraic-geometry/calabi-yau-structures-and-cyclic-homology-of-dg/relative-calabi-yau-foundations/smooth-dg-trace-duality.md)

## Sources

- M. Van den Bergh, *A relation between Hochschild homology and cohomology for Gorenstein rings*, Proc. Amer. Math. Soc. 126 (1998), 1345–1348, Theorem 1, [doi:10.1090/S0002-9939-98-04210-5](https://doi.org/10.1090/S0002-9939-98-04210-5).
- M. Kontsevich and Y. Soibelman, *Notes on $A_\infty$-algebras, $A_\infty$-categories and non-commutative geometry*, Springer, 2009, §8.2, [doi:10.1007/978-3-540-68030-7_6](https://doi.org/10.1007/978-3-540-68030-7_6).
- C. Brav and T. Dyckerhoff, *Relative Calabi–Yau structures*, Compos. Math. 155 (2019), 372–412, §3.1, [doi:10.1112/s0010437x19007024](https://doi.org/10.1112/s0010437x19007024).
- S. Ganatra, *Symplectic cohomology and duality for the wrapped Fukaya category*, Ph.D. thesis, MIT, 2012, §2.10, [hdl:1721.1/77781](https://dspace.mit.edu/handle/1721.1/77781).
