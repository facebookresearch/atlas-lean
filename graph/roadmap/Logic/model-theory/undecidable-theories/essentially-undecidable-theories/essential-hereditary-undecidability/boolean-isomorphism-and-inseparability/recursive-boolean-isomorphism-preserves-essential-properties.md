# Recursive Boolean isomorphism preserves essential properties

Let $\mathcal{P}$ and $\mathcal{Q}$ be properties of recursively enumerable first-order theories in finite signatures that are preserved by [recursive Boolean isomorphism](recursive-boolean-isomorphism-of-theories.md) $\approx$ (that is, whenever $U \approx V$, $U$ has the property if and only if $V$ has it). Then each of the following properties is also preserved by $\approx$:

1. the complement of $\mathcal{P}$;
2. the intersection $\mathcal{P} \cap \mathcal{Q}$;
3. the property of being *essentially $\mathcal{P}$* (every consistent recursively enumerable extension in the same language has $\mathcal{P}$, as in [essentially hereditarily undecidable theory](../definitions-and-basic-properties/essentially-hereditarily-undecidable-theory.md)).

## Remarks

The source's claims beyond the statement above. Visser notes right after Theorem 5 (Section 2.3, p. 537) and proves in Theorem 19 (Section 3.5, p. 542) that Theorem 5 does not extend to *hereditary* properties: every (essentially) undecidable theory is recursively Boolean isomorphic both to an (essentially) hereditarily undecidable theory and to a theory that has a decidable subtheory in the same language.

## Depends on

- [Recursive Boolean isomorphism of first-order theories](recursive-boolean-isomorphism-of-theories.md)
- [Essentially hereditarily undecidable theory](../definitions-and-basic-properties/essentially-hereditarily-undecidable-theory.md)

## Proof depends on

- [Recursive Boolean isomorphism is a bisimulation for theory extension](recursive-boolean-isomorphism-is-a-bisimulation.md)

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 2.3, Theorem 5, p. 537, and Section 3.5, Theorem 19, p. 542.
