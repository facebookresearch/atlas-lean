# Set-builder presentations of orbit-finite sets

Let $\mathbb A$ be a countably infinite set with equality alone, or the rationals with their
usual order, as in [sets with atoms](atomic-kripke-models.md).

**Definition.** A finite set-builder presentation describes an
[orbit-finite set](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md)
by a finite expression, allowing nested set builders of the form

$$
\{e \mid v_1,\ldots,v_n \in \mathbb A,\ \phi\}.
$$

Here $v_1,\ldots,v_n$ bind atom variables in both the expression $e$ and the first-order
formula $\phi$. The body $e$ can use atoms, tuples, finite sets and further set builders.
The formula can test equality and, for ordered atoms, order. With the free atom parameters
fixed, the builder denotes the set of values of $e$ as the bound variables range over the
tuples in $\mathbb A^n$ satisfying $\phi$. If no tuple satisfies $\phi$, the set is empty.
For $n=0$ the only tuple to test is the empty tuple.

A presentation up to equivariant bijection may denote a copy of the set
related to it by a bijection that commutes with every atom automorphism.

## Depends on

- [Sets with atoms and their automorphisms](atomic-kripke-models.md)
- [Orbit-finite sets](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md)

## Proof depends on

None.

## Sources

- B. Klin and M. Łełyk, *Scalar and Vectorial μ-Calculus with Atoms*, Logical Methods in Computer Science 15(4), 2019, paper 5, doi:10.23638/LMCS-15(4:5)2019; arXiv:1803.06752v3, §3.1, Example 3.3, (3.1) and the following paragraph (pp. 5:8–5:9), and §3.2, Example 3.6 (p. 5:10).
