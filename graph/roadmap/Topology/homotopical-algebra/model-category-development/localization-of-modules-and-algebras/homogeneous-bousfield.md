# The Bousfield localization map for coefficient inversion

Let $R$ be a commutative algebra over the sphere spectrum and $X$ a
set of homogeneous classes in $\pi_*R$ with a countably cofinal system
of finite products. In the derived category of $R$-modules let
$\lambda_R:R\to R[X^{-1}]$ be coefficient localization.
For every $R$-module $M$, the map

$$
M\cong R\wedge_R^{\mathbf L} M
\xrightarrow{\lambda_R\wedge_R^{\mathbf L}1_M}
R[X^{-1}]\wedge_R^{\mathbf L} M
$$

is the Bousfield localization of $M$ at $R[X^{-1}]$: it is an
$R[X^{-1}]$-equivalence and its target is $R[X^{-1}]$-local over $R$.

## Depends on

- [The telescope of suspended coefficient actions](module-telescope.md)
- [Equivalences, local objects and localization at a module](module-locality.md)
- [Relative smash product of module spectra](../../../algebraic-topology/chromatic-homotopy-theory/relative-smash-of-module-spectra.md)

## Proof depends on

- [Localization of a product in the derived module category](localized-product.md)
- [Relative tensor, Hom and change of scalars](../relative-modules-scalars.md)

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=179),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  VIII, Proposition 4.1 and the map preceding it, pp. 165–166; V, Proposition 2.3 and proof, p. 96.
