# Localization of a product in the derived module category

For a commutative algebra $R$ over the sphere spectrum, let $A$ be an
$R$-ring spectrum in the sense of EKMM: an object of the derived module
category $\mathcal D_R$ with a unit $R\to A$ and a product
$A\wedge_R^{\mathbf L}A\to A$ satisfying both unit laws there.
Let $X$ be a set of homogeneous elements of $\pi_*R$ with a countably
cofinal system of finite products.

There is an $R$-ring spectrum structure on $A[X^{-1}]$ for which
$\lambda_A:A\to A[X^{-1}]$ preserves the unit and product. Associativity
of $A$ implies associativity of this product, and commutativity of $A$
implies commutativity of this product. These laws are in $\mathcal D_R$.

## Depends on

- [The telescope of suspended coefficient actions](module-telescope.md)
- [Relative tensor, Hom and change of scalars](../relative-modules-scalars.md)

## Proof depends on

- [Coefficient localization as a relative smash product](coefficient-localization-as-a-relative-smash.md):
  smashing $\lambda_A$ with any $R$-module is again a localization map.
- [Iterated coefficient localization](iterated-coefficient-localization.md), with $Y=X$
- [Graded homotopy groups of a localized module](graded-homotopy.md)
- [Detection by shifted homotopy generators](../derived-mappings.md#detection-by-shifted-homotopy-generators),
  for the free $R$-module of rank one on the sphere spectrum: with the
  homotopy groups, it shows that $X$ acts by equivalences on $R[X^{-1}]$.
- [Maps out of the localization telescope](module-universal-property.md):
  it extends the product of $A$ and checks the laws after restriction to
  smash powers of $A$.

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=109),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  V, Proposition 2.3 and proof, p. 96; Definition 2.1 and Lemma 2.2, p. 95.
