# Recursive Boolean isomorphism of first-order theories

Let $U$ and $V$ be recursively enumerable first-order theories in finite signatures $L_U$ and $L_V$, each equipped with a bijective coding of sentences by natural numbers computable in both directions (as in [essentially hereditarily undecidable theory](../definitions-and-basic-properties/essentially-hereditarily-undecidable-theory.md)). The theories $U$ and $V$ are *recursively Boolean isomorphic*, written $U \approx V$, when there exists a bijective computable function $\Phi$ from the sentences of $L_U$ to the sentences of $L_V$ (acting on sentence codes) such that:

1. $\Phi$ commutes with the Boolean connectives: $\Phi(\bot) = \bot$, $\Phi(\varphi \wedge \psi) = \Phi(\varphi) \wedge \Phi(\psi)$, and similarly for the remaining primitive Boolean connectives ($\neg$, $\vee$, $\to$, $\top$ as present in the syntax);
2. for every sentence $\varphi$ of $L_U$, $U \vdash \varphi$ if and only if $V \vdash \Phi(\varphi)$, where $\vdash$ is classical first-order [provability](../../../../../first-order-logic/first-order-natural-deduction/provable.md).

The definition imposes no consistency restriction on $U$ or $V$.

## Remarks

The source's claims beyond the statement above. Visser notes that $\Phi^{-1}$ also commutes with the Boolean connectives and is the inverse recursive Boolean isomorphism (Section 2.3, p. 535), and defines a weaker witness relation $\mathcal{E}$ for a *recursive Lindenbaum isomorphism*, showing in Theorem 3 (p. 536) that an index of a recursive Boolean isomorphism can be effectively obtained from an index of $\mathcal{E}$.

## Depends on

- [Provability from a set of formulas](../../../../../first-order-logic/first-order-natural-deduction/provable.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Essentially hereditarily undecidable theory](../definitions-and-basic-properties/essentially-hereditarily-undecidable-theory.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 2.3, pp. 535–536.
