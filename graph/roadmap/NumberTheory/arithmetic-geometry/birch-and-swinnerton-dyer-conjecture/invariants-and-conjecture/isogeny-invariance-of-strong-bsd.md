# Isogeny invariance of the strong Birch and Swinnerton-Dyer conjecture

The strong Birch and Swinnerton-Dyer conjecture is invariant under $\mathbb{Q}$-isogeny: if $\phi \colon E \to E'$ is an isogeny over $\mathbb{Q}$, then $L(E, s) = L(E', s)$, $E$ and $E'$ have the same Mordell–Weil rank, finiteness of $\text{Ш}$ transfers, and the BSD leading-term quotients agree.

Let $\phi \colon E \to E'$ be an isogeny of elliptic curves over $\mathbb{Q}$ (with dual isogeny $\hat{\phi} \colon E' \to E$). Then:

1. $E$ and $E'$ have the same Hasse–Weil $L$-function $L(E, s) = L(E', s)$ and the same Mordell–Weil rank ($r(E) = r(E')$);
2. $\text{Ш}(E/\mathbb{Q})$ is finite if and only if $\text{Ш}(E'/\mathbb{Q})$ is finite;
3. whenever $\text{Ш}(E/\mathbb{Q})$ and $\text{Ш}(E'/\mathbb{Q})$ are finite, their strong BSD leading-coefficient invariants satisfy

$$
\frac{\Omega_E \cdot R_{E/\mathbb{Q}} \cdot |\text{Ш}(E/\mathbb{Q})| \cdot \prod_p c_p(E)}{|E(\mathbb{Q})_{\mathrm{tors}}|^2} = \frac{\Omega_{E'} \cdot R_{E'/\mathbb{Q}} \cdot |\text{Ш}(E'/\mathbb{Q})| \cdot \prod_p c_p(E')}{|E'(\mathbb{Q})_{\mathrm{tors}}|^2}.
$$

## Expansion

- The Galois-equivariant isomorphism on rational $\ell$-adic Tate modules induced by $\phi$ for each prime $\ell$.
- Equality of the Euler factors at every prime, including primes of bad reduction, and hence of the Hasse–Weil $L$-functions.
- The pullback formula $\phi^*\omega_{E'} = c_\phi\omega_E$ with $c_\phi \in \mathbb{Q}^\times$.
- The formula for $[E'(\mathbb{Q}_v) : \phi E(\mathbb{Q}_v)]/|\ker(\phi)(\mathbb{Q}_v)|$ in terms of $|c_\phi|_v^{-1}$ and the ratio $c_p(E')/c_p(E)$ at $v=p$ or $\Omega_{E'}/\Omega_E$ at $v=\infty$.
- Scaling of the Néron–Tate pairing by $\deg\phi$ under $\phi$.
- The regulator ratio $R_{E'/\mathbb{Q}}/R_{E/\mathbb{Q}}$ in terms of the degree, the common rank and the index of the image on the free Mordell–Weil groups.
- The Selmer exact sequences for $\phi$ and $\hat\phi$ relating the cokernels on rational points to the kernels on $\text{Ш}$.
- The order formula for the $\phi$-Selmer group relative to the $\hat\phi$-Selmer group in terms of the rational kernels and local indices.
- Adjointness of $\phi$ and $\hat\phi$ for the Cassels–Tate pairings.
- The ratio of the orders of the two Shafarevich–Tate groups, when finite, in terms of local and global kernel and cokernel orders.

## Depends on

- [Strong Birch and Swinnerton-Dyer conjecture](strong-bsd-conjecture.md), for the strong BSD leading-coefficient quotient
- [Isogeny of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/gaudron-r-mond-isogeny-estimate/is-isogeny.md), for isogenies of elliptic curves
- [Existence and uniqueness of the dual isogeny](../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/dual-isogeny.md), for $\hat\phi$ and the two multiplication-by-degree identities
- [Analytic continuation of the $L$-function of an elliptic curve](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the entire function $L(E,s)$
- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for the rank of the group of rational points
- [Elliptic regulator of an elliptic curve over a number field](../mordell-weil-and-descent/elliptic-regulator.md), for the elliptic regulator
- [Néron differential and real period of an elliptic curve over Q](neron-differential-and-real-period.md), for the real period
- [Local Tamagawa number of an elliptic curve](local-tamagawa-number.md), for the local Tamagawa numbers
- [The Shafarevich–Tate group of an elliptic curve over a number field](../../cassels-tate-pairing/elliptic-tate-shafarevich.md), for the Shafarevich–Tate group

## Proof depends on

- [Modularity of elliptic curves over $\mathbb{Q}$](../../../../AlgebraicGeometry/elliptic-curves/modularity-of-elliptic-curves-over-q.md), for the Euler product at good and bad primes
- [Rational Tate modules of elliptic curves](../../../../AlgebraicGeometry/elliptic-curves/torsion-and-galois-representations/galois-action-on-torsion-points/finrank-rational-tate-module.md), for the $\mathbb{Q}_\ell$-dimension of the rational Tate modules of the geometric point groups
- [Finiteness and Kodaira-type bounds for local Tamagawa numbers](tamagawa-number-finiteness-and-bounds.md), for finiteness of the Tamagawa product
- [Néron differential and real period of an elliptic curve over Q](neron-differential-and-real-period.md), for the integral over all real components
- [Different of an isogeny](../../../../AlgebraicGeometry/abelian-varieties/stable-faltings-height/raynaud-isogeny-estimate/different-of-an-isogeny.md), for injectivity of pullback on the differential lines of the Néron models
- [The normalized product over the places](../../../algebraic-number-theory/number-fields-embeddings/product-formula-for-number-fields/the-normalized-product-over-the-places.md), for the product formula for $c_\phi$
- [Mordell–Weil theorem for elliptic curves](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/mordell-weil.md), for finite generation of both groups of rational points
- [Canonical height and Néron–Tate pairing](../mordell-weil-and-descent/neron-tate-height-pairing.md), for the polarization of the canonical height
- [Elliptic regulator of an elliptic curve over a number field](../mordell-weil-and-descent/elliptic-regulator.md), for the Gram determinant and the rank-zero convention
- [The determinant formula for subgroup index](../../../../LinearAlgebra/bases-and-dimension/indices-of-sublattices-of-free-abelian-groups/the-determinant-formula-for-subgroup-index.md), for the index of the image on the free parts in equal rank
- [The reduction lemma for isogenies](../../cassels-tate-pairing/selmer-and-shafarevich-tate-groups/reduction-lemma-for-isogenies.md), for the exact sequence on geometric points with kernel $E[\phi]$
- [Finiteness of the Selmer groups](../../cassels-tate-pairing/selmer-and-shafarevich-tate-groups/finiteness-of-selmer-groups.md), for finiteness of the $\deg\phi$-torsion in both Shafarevich–Tate groups
- [Dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md), for Cartier duality of isogeny kernels
- [The principal polarization of an elliptic curve](../../../../AlgebraicGeometry/elliptic-curves/principal-polarization-of-an-elliptic-curve.md), for the identification of each curve with its dual abelian variety
- [Nondegeneracy of the Cassels–Tate pairing](../../cassels-tate-pairing/proof-of-the-nondegeneracy-of-the-cassels-tate-pairing/nondegeneracy-of-the-cassels-tate-pairing.md), for nondegeneracy when the Shafarevich–Tate groups are finite
- [Tate local duality for abelian varieties](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-fields/tate-local-duality-for-abelian-varieties.md), for local Tate duality comparing local images of $\phi$ and $\hat{\phi}$
- [Poitou–Tate exact sequence](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/poitou-tate-exact-sequence.md), for the global Poitou–Tate duality comparing Selmer groups of $\phi$ and $\hat{\phi}$

## Sources

- J. W. S. Cassels, [*Arithmetic on curves of genus 1. VIII. On conjectures of Birch and Swinnerton-Dyer*](https://doi.org/10.1515/crll.1965.217.180), J. Reine Angew. Math. 217 (1965), 180–199, §1, Theorem 1.1.
- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge Publishers, 2006, Chapter I, §7, Theorem I.7.3, pp. 104–108.
