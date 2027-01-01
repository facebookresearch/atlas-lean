# Sections on a principal open of a spectrum

Let $R$ be a commutative ring with identity, $X=\operatorname{Spec}R$ and $\mathcal O_X$ its structure sheaf. For $f\in R$, let $D(f)$ be the open set of prime ideals of $R$ that do not contain $f$.

The canonical homomorphism $R\to\mathcal O_X(D(f))$, sending each element to the restriction of its global section, exhibits $\mathcal O_X(D(f))$ as the localization of $R$ at the powers $1,f,f^2,\ldots$ of $f$. The open $D(f)$ may be empty.

## Sources

Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/AlgebraicGeometry/StructureSheaf.lean`, `AlgebraicGeometry.StructureSheaf.IsLocalization.to_basicOpen` (localization) and `AlgebraicGeometry.StructureSheaf.algebraMap_self_map` (the canonical maps and restriction).
