# Locality of the target of coefficient inversion

Let $R$ be a commutative algebra over the sphere spectrum. Let $X$ be a
set of homogeneous classes in $\pi_*R$ whose finite products admit a
countably cofinal system under divisibility. Write $E=R[X^{-1}]$ and
let $\mathcal D_R$ denote the derived category of $R$-modules.

For every $R$-module $M$, the target $L_M=E\wedge_R^{\mathbf L}M$ of
coefficient inversion is **$E$-local as an $R$-module**. Explicitly,
for every map of $R$-modules $f:U\to V$ such that
$1_E\wedge_R^{\mathbf L}f$ is an equivalence, precomposition with $f$
gives an isomorphism of groups

$$
f^*:\mathcal D_R(V,L_M)\longrightarrow\mathcal D_R(U,L_M),
\qquad g\longmapsto g\circ f.
$$

## Depends on

- [The telescope of suspended coefficient actions](module-telescope.md): the localized coefficients $E$.
- [Equivalences, local objects and localization at a module](module-locality.md): locality in $\mathcal D_R$.
- [Relative smash product of module spectra](../../../algebraic-topology/chromatic-homotopy-theory/relative-smash-of-module-spectra.md): the product defining $L_M$ and testing $f$.

## Proof depends on

- [Localization of a product in the derived module category](localized-product.md)
- [Relative tensor, Hom and change of scalars](../relative-modules-scalars.md)

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=179),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  VIII, Proposition 4.1 and the map preceding it, pp. 165–166; V, Proposition 2.3 and proof, p. 96 (not read; unverified).
