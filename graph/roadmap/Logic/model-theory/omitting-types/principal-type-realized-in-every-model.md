# Principal partial types are realized in every model of a complete theory

Let $L$ be a first-order language with equality (of arbitrary cardinality), $T$ a [complete $L$-theory](complete-first-order-theory.md), $n \in \mathbb{N}$, and $\Phi(\bar{x})$ a [partial $n$-type](realizing-and-omitting-a-partial-type.md) in $L$. If $\Phi$ is [principal over $T$](principal-partial-type.md), then every nonempty model of $T$ [realizes](realizing-and-omitting-a-partial-type.md) $\Phi$.

In particular, for $n = 1$, if $\Phi(x)$ has a [support in $T$](support-of-a-one-type.md), then every nonempty model of $T$ realizes $\Phi$.

The statement makes no countability assumption on $L$ and includes the degenerate cases $\Phi = \emptyset$ and $n = 0$.

## Depends on

- [Complete first-order theory](complete-first-order-theory.md)
- [Realizing and omitting a partial type](realizing-and-omitting-a-partial-type.md)
- [Principal (isolated) partial type over a theory](principal-partial-type.md)
- [Support of a set of one-variable formulas in a complete theory](support-of-a-one-type.md)

## Proof depends on

None.

## Sources

- B. van den Berg, [*Model Theory 2015/2016*, Chapter 8 (`syllabus_week_6.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_6.pdf), University of Amsterdam, Spring 2016, §1, Proposition 8.4, p. 8 (with proof).
- W. Hodges and T. Scanlon, *First-order model theory*, Stanford Encyclopedia of Philosophy, substantive revision 25 January 2024, §3.4 "The omitting types theorem", <https://plato.stanford.edu/entries/modeltheory-fo/> (the one-variable case for supports).
- P. Mayr, [*Math 6000: Model Theory*, Lecture 20 (`mt20.pdf`)](https://math.colorado.edu/~mayr/teaching/math6000spring26/mt20.pdf), University of Colorado Boulder, Spring 2026, p. 7, Lemma (both the complete-theory statement and the incomplete-theory statement for models of $T \cup \{\exists \bar{x}\, \psi(\bar{x})\}$).
