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

Decompose the proof following Cassels (1965) and Milne, *Arithmetic Duality Theorems*, Theorem I.7.3:

- equality of local Euler factors and $L$-functions of $\mathbb{Q}$-isogenous elliptic curves via isomorphisms of $\ell$-adic Tate modules;
- comparison of Néron differentials $\phi^* \omega_{E'} = c_\phi \omega_E$ ($c_\phi \in \mathbb{Q}^\times$) and the local index comparison relating $[E'(\mathbb{Q}_v) : \phi(E(\mathbb{Q}_v))]$ and $|\ker(\phi)(\mathbb{Q}_v)|$ to $|c_\phi|_v^{-1}$ and $c_v(E')/c_v(E)$ at all places $v$;
- transformation of the Néron–Tate height pairing (scaling by $\deg \phi$ under $\phi$) and the resulting regulator ratio $R_{E'/\mathbb{Q}} / R_{E/\mathbb{Q}}$;
- the Poitou–Tate / Cassels exact sequence comparing $|\operatorname{Sel}^{(\phi)}(E/\mathbb{Q})|$ and $|\operatorname{Sel}^{(\hat{\phi})}(E'/\mathbb{Q})|$ to relate $|\text{Ш}(E/\mathbb{Q})| / |\text{Ш}(E'/\mathbb{Q})|$ to the local cokernels and global torsion indices.

## Depends on

- [Strong Birch and Swinnerton-Dyer conjecture](strong-bsd-conjecture.md), for the strong BSD leading-coefficient quotient
- [Isogeny of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/gaudron-r-mond-isogeny-estimate/is-isogeny.md), for isogenies of elliptic curves
- [Elliptic regulator of an elliptic curve over a number field](../mordell-weil-and-descent/elliptic-regulator.md), for the elliptic regulator
- [Néron differential and real period of an elliptic curve over Q](neron-differential-and-real-period.md), for the real period
- [Local Tamagawa number of an elliptic curve](local-tamagawa-number.md), for the local Tamagawa numbers
- [The Shafarevich–Tate group of an elliptic curve over a number field](../../cassels-tate-pairing/elliptic-tate-shafarevich.md), for the Shafarevich–Tate group

## Proof depends on

- [Finiteness and Kodaira-type bounds for local Tamagawa numbers](tamagawa-number-finiteness-and-bounds.md), for finiteness of the Tamagawa product
- [Néron differential and real period of an elliptic curve over Q](neron-differential-and-real-period.md), for Néron differential scaling
- [Elliptic regulator of an elliptic curve over a number field](../mordell-weil-and-descent/elliptic-regulator.md), for Gram determinant scaling under finite-index embeddings
- [Tate local duality for abelian varieties](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-and-global-fields/galois-cohomology-of-local-fields/tate-local-duality-for-abelian-varieties.md), for local Tate duality comparing local images of $\phi$ and $\hat{\phi}$
- [Poitou–Tate exact sequence](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-and-global-fields/galois-cohomology-of-number-fields/poitou-tate-exact-sequence.md), for the global Poitou–Tate duality comparing Selmer groups of $\phi$ and $\hat{\phi}$

## Sources

- J. W. S. Cassels, [*Arithmetic on curves of genus 1. VIII. On conjectures of Birch and Swinnerton-Dyer*](https://doi.org/10.1515/crll.1965.217.180), J. Reine Angew. Math. 217 (1965), 180–199, §1, Theorem 1.1.
- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge Publishers, 2006, Chapter I, §7, Theorem I.7.3, pp. 104–108.
