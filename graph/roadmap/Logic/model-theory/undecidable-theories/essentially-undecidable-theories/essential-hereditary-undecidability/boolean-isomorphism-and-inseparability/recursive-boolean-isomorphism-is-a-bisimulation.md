# Recursive Boolean isomorphism is a bisimulation for theory extension

The relation $\approx$ of [recursive Boolean isomorphism](recursive-boolean-isomorphism-of-theories.md) between recursively enumerable first-order theories in finite signatures is a bisimulation with respect to same-language theory extension $\subseteq_{\mathsf{e}}$ (as defined in [essentially hereditarily undecidable theory](../definitions-and-basic-properties/essentially-hereditarily-undecidable-theory.md)):

- (zig) if $U \approx V$ and $U' \supseteq_{\mathsf{e}} U$ is a recursively enumerable extension of $U$ in the language of $U$, then there is a recursively enumerable extension $V' \supseteq_{\mathsf{e}} V$ in the language of $V$ such that $U' \approx V'$;
- (zag) if $U \approx V$ and $V' \supseteq_{\mathsf{e}} V$ is a recursively enumerable extension of $V$ in the language of $V$, then there is a recursively enumerable extension $U' \supseteq_{\mathsf{e}} U$ in the language of $U$ such that $U' \approx V'$.

The extensions $U'$ and $V'$ are not required to be consistent.

## Depends on

- [Recursive Boolean isomorphism of first-order theories](recursive-boolean-isomorphism-of-theories.md)
- [Essentially hereditarily undecidable theory](../definitions-and-basic-properties/essentially-hereditarily-undecidable-theory.md)

## Proof depends on

- [The inverse of a computable bijection is computable](../../../../../../TheoryOfComputation/degrees-and-hierarchies/recursive-isomorphism-and-1-equivalence/computable-inv-fun-of-bijective.md)

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 2.3, Theorem 4 and its proof, p. 536.
