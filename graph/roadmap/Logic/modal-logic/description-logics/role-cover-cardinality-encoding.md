# Cardinality encoding of a role cover in ALCSCC++

Let $r$ and $s$ be role names, not necessarily distinct, in a finite interpretation $\mathcal I$ with nonempty domain $\Delta^{\mathcal I}$. The equality $r^{\mathcal I}\cup s^{\mathcal I}=\Delta^{\mathcal I}\times\Delta^{\mathcal I}$ holds if and only if the $\mathcal{ALCSCC}^{++}$ concept

$$
\operatorname{sat}\bigl(\top\subseteq\operatorname{sat}(|r\cup s|=|U|)\bigr)
$$

has extension $\Delta^{\mathcal I}$. Here $\top$ denotes the full-domain concept and $U$ the full-domain set. In the inner constraint, $r$ and $s$ denote the corresponding successor sets of the element at which the constraint is evaluated.

## Depends on

- [Concept](../alc-description-logic/concept.md)
- [Interpretation](../alc-description-logic/interpretation.md)
- [The description logic ALCSCC++ with global and local cardinality constraints](description-logics-with-cardinality-constraints/alcscc-with-global-and-local-cardinality.md)

## Proof depends on

None.

## Sources

- Franz Baader, Bartosz Bednarczyk and Sebastian Rudolph, "Satisfiability and query answering in description logics with global and local cardinality constraints", ECAI 2020, IOS Press, 2020, doi:10.3233/FAIA200146; arXiv:2002.06072v1, Section 6, role-cover translation preceding equation (5), p. 23.
