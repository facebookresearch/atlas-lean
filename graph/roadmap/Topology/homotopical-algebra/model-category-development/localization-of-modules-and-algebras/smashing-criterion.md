# Detecting smashing by restriction of scalars

Let $R$ be a $q$-cofibrant commutative algebra over the sphere spectrum,
$E$ a cell $R$-module and $R_E$ a $q$-cofibrant commutative $R$-algebra
whose unit $\eta:R\to R_E$ localizes $R$ at $E$.

Localization at $E$ is smashing **if and only if** every $R_E$-module
is $E$-local after restriction along $\eta$. In that case, with
$F=R_E\wedge_R^{\mathbf L}E$, the derived categories satisfy

$$
\mathcal D_R[E^{-1}]\simeq\mathcal D_{R_E}
\simeq\mathcal D_{R_E}[F^{-1}],
$$

where the brackets denote inversion of $E$-equivalences over $R$ and
$F$-equivalences over $R_E$, respectively.

## Depends on

- [Smashing localization of modules](smashing.md)
- [Equivalences, local objects and localization at a module](module-locality.md)
- [Relative tensor, Hom and change of scalars](../relative-modules-scalars.md)

## Proof depends on

- [Three descriptions of the category of local modules](local-categories.md)

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=177),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  VIII, Corollary 3.5, p. 164; proof, p. 165; §3 conventions, p. 163.
