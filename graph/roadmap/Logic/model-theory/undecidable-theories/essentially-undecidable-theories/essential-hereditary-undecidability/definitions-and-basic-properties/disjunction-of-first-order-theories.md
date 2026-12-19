# Disjunction of first-order theories

Let $U$ and $V$ be recursively enumerable first-order theories in finite signatures $L_U$ and $L_V$, with axiom sets whose codes are [recognizable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md). The *disjunction* of $U$ and $V$, written $U \curlyvee V$, is the recursively enumerable theory in the finite signature formed by taking the disjoint union of $L_U$ and $L_V$ together with a fresh $0$-ary predicate symbol $P$, axiomatized by:

- $P \to \varphi$ for every axiom $\varphi$ of $U$;
- $\neg P \to \psi$ for every axiom $\psi$ of $V$.

The theorems of $U \curlyvee V$ are the sentences derivable from these axioms under classical first-order [provability](../../../../../first-order-logic/first-order-natural-deduction/provable.md).

If $U$ or $V$ has an empty axiom set, the corresponding family of conditional axioms is empty. The definition imposes no consistency restriction on $U$ or $V$.

## Remarks

The source's claims beyond the statement above. Visser writes the disjunction with a circled $\vee$ symbol in Section 2.1 (p. 531) and states that $U \curlyvee V$ is the infimum of $U$ and $V$ in the interpretability ordering $\lhd$ for every choice of the notion of interpretation; that infimum property is stated on [its own page](disjunction-is-interpretability-infimum.md).

## Depends on

- [Provability from a set of formulas](../../../../../first-order-logic/first-order-natural-deduction/provable.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 2.1, p. 531.
