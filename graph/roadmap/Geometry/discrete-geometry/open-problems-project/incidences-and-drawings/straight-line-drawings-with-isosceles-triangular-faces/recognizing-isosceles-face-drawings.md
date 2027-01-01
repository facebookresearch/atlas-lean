# Recognizing feasible isosceles-face drawings

Given a finite plane graph whose bounded faces are triangles, what is the computational complexity of deciding whether it has an [isosceles-face drawing with crossings allowed](crossing-allowed-isosceles-face-drawing.md)? The input includes the plane embedding, which specifies the bounded facial triples. The decision is about existence of a placement over $\mathbb R^2$ with distinct vertices and nondegenerate isosceles triangles for those triples.

The question concerns deciding whether a drawing exists, not verifying a given placement or testing feasibility on a given integer grid. TOPP raises recognition in the event that not all instances have a drawing.

## Depends on

- [Crossing-allowed isosceles-face drawing](crossing-allowed-isosceles-face-drawing.md) fixes the input and the drawing conditions.

## Proof depends on

The question does not assume an answer.

## Expansion

For an upper bound, express existence of a valid placement as an existential sentence over the reals. Use two real variables per vertex and the [three conditions on a placement](README.md#what-a-feasibility-test-has-to-check): impose distinctness even for nonadjacent vertices, and keep one disjunction per bounded face rather than choosing an equal-side pair in advance. Verify both directions of the encoding and bound its length in the input size. Schaefer, Cardinal and Miltzow's membership criterion explains what such a reduction would establish; it does not give a hardness result for this question.

## Remarks

To prove hardness by reduction, reduce a known hard problem to this crossing-allowed recognition problem. Frati's [crossing-free obstruction](triangulations-with-no-crossing-free-isosceles-drawing.md) does not provide one.

## Sources

- [The Open Problems Project, problem 69](https://topp.openproblem.net/p69), Statement, recognition question.
- M. Schaefer, J. Cardinal and T. Miltzow, [*The Existential Theory of the Reals as a Complexity Class: A Compendium*](https://doi.org/10.1007/978-3-032-10503-5_5), *Courses in Discrete and Computational Geometry* (2026), pp. 167–313; [authors' version](https://arxiv.org/abs/2407.18006v1), §1.1, for the existential formula model and membership criterion, not for a classification of isosceles-face recognition.
- J. R. Shewchuk, [*Robust Adaptive Floating-Point Geometric Predicates*](https://people.eecs.berkeley.edu/~jrs/papers/robust-predicates.pdf), Proceedings of the 12th Annual Symposium on Computational Geometry (1996), §5.1, for the determinant test of collinearity in the second condition.
