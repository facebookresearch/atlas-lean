# Lexicographic product of two well-orders

Let $\le_X$ and $\le_Y$ be well-orderings of sets $X$ and $Y$. Order $X \times Y$ by
$(x, y) \prec (x', y')$ if and only if $y <_Y y'$, or $y = y'$ and $x <_X x'$. Then $\prec$ is a strict well-ordering of $X \times Y$.

## Depends on

- [Partially ordered set](partial-order.md)

## Proof depends on

None.

## Remarks

This is the reverse lexicographic order: the second coordinate is compared first. The Open Logic text proves it for ordinals $\alpha$ and $\beta$: given a nonempty subset, first take the elements whose second coordinate is least, then among them the one whose first coordinate is least. Pila uses it for arbitrary well-ordered sets to define ordinal multiplication. Mathlib's instance `instIsWellOrderProdLex` gives the variant that compares the first coordinate first.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §14, the (reverse) lexicographic product order on X × Y introduced before Proposition 14.12 and stated there to be a well-order, <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>.
- The Open Logic Project, *Sets, Logic, Computation*, set theory volume, Chapter 13, Definition 13.2, Lemma 13.4 and its proof, and Lemma 13.12, <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>.
