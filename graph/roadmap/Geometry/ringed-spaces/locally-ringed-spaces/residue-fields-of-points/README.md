# Residue fields of points

For a point $x$ of a locally ringed space $X$, let $\mathfrak{m}_x$ be the unique maximal ideal in the ring of germs $\mathcal{O}_{X,x}$. The residue field at $x$ is the quotient $\kappa(x)=\mathcal{O}_{X,x}/\mathfrak{m}_x$.

## Idea

The germ of a section remembers its behaviour on a neighbourhood. Reducing the germ modulo the maximal ideal keeps just its value at the point, in the field belonging to that point.

## Statements

- [The residue field at a point](residue-field.md)
- [Every residue class is represented by a germ](lifting-residues.md)
- [Evaluation of a section at a point](evaluating-sections.md)
- [Nonzero values and the basic open set](nonzero-values.md)
- [The induced map on residue fields](induced-field-map.md)
- [Evaluation commutes with pullback](evaluation-and-pullback.md)

## Background

- [Ringed spaces with local stalks](../ringed-spaces-with-local-stalks/README.md)
- [Morphisms of locally ringed spaces](../morphisms/README.md)

## In Mathlib

- [The quotient map from the stalk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace/ResidueField.lean#L50 "AlgebraicGeometry.LocallyRingedSpace.residue")
- [Composition of the induced field maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace/ResidueField.lean#L119 "AlgebraicGeometry.LocallyRingedSpace.residueFieldMap_comp")
