# Complex oriented homology of unitary classifying spaces

Let $E$ be a homotopy commutative ring spectrum with complex orientation
$t\in\widetilde E^2(\mathbb{CP}^\infty)$, and put $R=\pi_*E$. Use
unreduced homology. The powers $t^j$ for $j\geq 0$ form a topological
basis of $E^*(\mathbb{CP}^\infty)$: expansion as a power series in $t$
is unique, with the grading taken degree by degree. The dual classes
$\beta_i\in E_{2i}(\mathbb{CP}^\infty)$ form a free graded $R$-basis
in homology. Thus pairing $t^j$ with $\beta_i$ gives $1$ if $i=j$ and
$0$ otherwise.

For $n\geq 1$, let $s_n:(\mathbb{CP}^\infty)^n\to BU(n)$ classify the
direct sum of the $n$ pullbacks of the universal line $\mathcal O(1)$.
A free graded $R$-basis of $E_*(BU(n))$ consists of the classes

$$
(s_n)_*(\beta_{i_1}\times\cdots\times\beta_{i_n}),
\qquad 0\leq i_1\leq\cdots\leq i_n,
$$

where $\times$ is the external homology product. Equivalently, this is
the $n$th symmetric power over $R$ of the free module on the $\beta_i$.
For $n=0$ the space is a point and the empty product gives the unit.

## Expansion

Separate the integral calculation from the passage to $E$. Show that
restriction along $s_n$ identifies integral cohomology with the symmetric
polynomials, then dualize to obtain the integral homology basis. For the
passage to $E$, isolate the lifting criterion of Lecture 4, Proposition 7,
and apply it to the products of the projective-space classes.

## Depends on

- [Classifying complex vector bundles](../complex-vector-bundle-classification.md)
- [Complex orientation](../complex-orientation.md)
- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Generalized homology represented by a spectrum](../../stable-homotopy-theory/generalized-homology.md)
- [The reduced cohomology theory of a spectrum](../../stable-homotopy-theory/spectrum-cohomology.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)

## Proof depends on

- [Finite projective space in a complex oriented theory](../complex-oriented-projective-space.md)
- [Milnor exact sequence for a CW union](../../stable-homotopy-theory/milnor-exact-sequence.md)
- [Integral cohomology of infinite complex projective space](../../homology-cohomology/infinite-projective-space-cohomology.md)
- [Singular homology with coefficients](../../homology-cohomology/singular-homology-functor.md)

## Sources

- Jacob Lurie, [*Complex-Oriented Cohomology Theories*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture4.pdf), Harvard Math 252x, Lecture 4 (1 February 2010), Proposition 7, Example 8 and the calculation of $E_*(BU(n))$ after Proposition 10, pp. 2–4.
- Jacob Lurie, [*Complex Bordism*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture5.pdf), Harvard Math 252x, Lecture 5 (4 February 2010), proof of Proposition 6, p. 2, for the convention $\mathcal O(1)$.
- Jacob Lurie, [*The Homology of MU*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture7.pdf), Harvard Math 252x, Lecture 7 (9 February 2010), p. 1, symmetric powers before Proposition 2.
