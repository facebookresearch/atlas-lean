# Positive and existential relation terms with closure

Fix a finite alphabet of relation letters. Use the models of the [calculus of relations](calculus-of-relations.md): the carrier $W$ is nonempty and each letter denotes an arbitrary binary relation on $W$. Write $I$ for the identity, $0$ for the empty relation and $\top$ for $W^2$.

The **positive calculus** $\mathrm{PCoR}$ builds terms from the letters and these three constants by composition (left factor first), union, intersection and converse. Write $\mathrm{PCoR}^*$ for the language that also permits reflexive transitive closure. For a relation $R$ this operation gives

$$
R^* = \bigcup_{n\ge 0} R^n,\qquad R^0=I,\qquad R^{n+1}=R\cdot R^n.
$$

The **difference constant** $\bar I$ denotes $W^2\setminus I$. The language $\mathrm{PCoR}_{\{*,\bar I\}}$ adds just this constant to $\mathrm{PCoR}^*$, not a binary operation of subtraction. In the existential calculus $\mathrm{ECoR}^*$ one can also use $\bar a$ for each letter $a$, interpreted as the complement of its relation in $W^2$. Neither language permits complementing an arbitrary compound term. In the converse normal form of $\mathrm{ECoR}^*$, converse may be applied only to a letter or its complement.

The equational theory of a language consists of its equations $t=s$ valid in every model. Write $t\le s$ for $t\cup s=s$, so the relation denoted by $t$ must be contained in the one denoted by $s$.

## Depends on

- [Calculus of relations](calculus-of-relations.md)

## Proof depends on

None.

## Sources

- Y. Nakamura, *Existential Calculi of Relations with Transitive Closure: Complexity and Edge Saturations*, LICS 2023, [arXiv:2304.12079v1](https://arxiv.org/abs/2304.12079v1), Sections I and III-A, including footnotes 4–5 and Definition 1; Table I, column for complements of constants alone.
- For the notation $\mathrm{PCoR}_{\{*,\bar I\}}$: Y. Nakamura, *Undecidability of the Emptiness Problem of Deterministic Propositional While Programs with Graph Loop: Hypothesis Elimination Using Loops*, [arXiv:2504.20415v2](https://arxiv.org/abs/2504.20415v2), 2026 revision, Sections 2.1–2.2, pp. 5–6.
