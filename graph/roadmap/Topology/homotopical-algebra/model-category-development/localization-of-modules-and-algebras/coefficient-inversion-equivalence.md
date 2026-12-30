# The coefficient inversion map is an equivalence after smashing

Let $R$ be a commutative algebra over the sphere spectrum. Let $X$ be a
set of homogeneous classes in $\pi_*R$ whose finite products admit a
countably cofinal system under divisibility. Put $E=R[X^{-1}]$ and let
$\lambda_R:R\to E$ be the coefficient localization map.

In the derived category of $R$-modules, for every $R$-module $M$ the map

$$
\eta_M:M\cong R\wedge_R^{\mathbf L}M
\xrightarrow{\lambda_R\wedge_R^{\mathbf L}1_M}
E\wedge_R^{\mathbf L}M
$$

is an **$E$-equivalence**. That is, the following map is an equivalence:

$$
1_E\wedge_R^{\mathbf L}\eta_M:
E\wedge_R^{\mathbf L}M\longrightarrow
E\wedge_R^{\mathbf L}(E\wedge_R^{\mathbf L}M).
$$

## Depends on

- [The telescope of suspended coefficient actions](module-telescope.md): the map $\lambda_R$.
- [Equivalences, local objects and localization at a module](module-locality.md): the test for an $E$-equivalence.
- [Relative smash product of module spectra](../../../algebraic-topology/chromatic-homotopy-theory/relative-smash-of-module-spectra.md): the derived product with unit $R$.

## Proof depends on

- [Localization of a product in the derived module category](localized-product.md)
- [Relative tensor, Hom and change of scalars](../relative-modules-scalars.md)

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=179),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  VIII, Proposition 4.1 and the map preceding it, pp. 165–166; V, Proposition 2.3 and proof, p. 96 (not read; unverified).
