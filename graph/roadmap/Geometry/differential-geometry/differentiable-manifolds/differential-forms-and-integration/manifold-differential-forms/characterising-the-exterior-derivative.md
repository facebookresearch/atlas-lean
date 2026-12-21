# Characterising the exterior derivative on global forms

Let $M$ be a finite-dimensional, Hausdorff, second-countable smooth real manifold without boundary and $\Omega^\bullet(M)$ its graded algebra of smooth real differential forms. A real-linear map $D$ taking $k$-forms to $(k+1)$-forms is uniquely determined by the following requirements, and such a map exists:

- on a smooth function $f$, $Df$ is its ordinary differential;
- for homogeneous $\alpha$ of degree $k$ and any homogeneous $\beta$,

    $$D(\alpha\wedge\beta)=D\alpha\wedge\beta+(-1)^k\alpha\wedge D\beta;$$

- $D^2=0$.

This map is exterior differentiation. Locality is a conclusion: if two global forms agree near a point, their images under $D$ agree at that point. Requiring $D^2f=0$ only for functions already suffices for the same characterisation. Exterior differentiation respects restriction to an open set.

## Depends on

- [Smooth forms on the whole manifold](global-forms.md)
- [Exterior Derivative](exterior-derivative.md)
- [D](d.md)
- [Wedge](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge.md)

## Proof depends on

- [Coordinate representative of a tangent form](chart-form.md)
- [Smooth partitions of unity on closed sets](../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [Symmetry of mixed partial derivatives](../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Sources

- Claudio Gorodski, [*Notes on Smooth Manifolds*](https://www.ime.usp.br/~gorodski/teaching/mat5799-2015/gorodski-smooth-manifolds-2013.pdf#page=51), preliminary version 1 (December 2013), §2.3, Theorem 2.3.1 and proof, pp. 47–49. This characterisation is for global forms and includes locality.
- Eckhard Meinrenken, [*Differentiable Manifolds*](https://www.math.utoronto.ca/~mein/teaching/LectureNotes/Man.pdf#page=28), University of Toronto lecture notes (Fall 2001), §4.3, p. 28 (the pointwise wedge product), and §4.4, Theorem 4.11, pp. 28–29 (the test on functions and square zero on all forms).
- F. Paulin, *Géométrie différentielle élémentaire*, ENS M1, preliminary 2006–07 course, §6.1, Theorem 6.5, p. 222, its remark and Lemmas 6.6–6.7, pp. 222–225 (not read; unverified).
