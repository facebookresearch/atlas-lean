# Hereditary undecidability passes along uniform interpretations with parameters

A theory is *hereditarily undecidable* if every theory in the same language contained in it is not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). Let $\mathcal L_0$ and $\mathcal L_1$ be finite languages, $T_0$ an $\mathcal L_0$-theory and $T_1$ an $\mathcal L_1$-theory, and suppose that the class of models of $T_0$ is uniformly interpretable with parameters in the class of models of $T_1$. If $T_0$ is hereditarily undecidable, then $T_1$ is hereditarily undecidable.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

- Define uniform interpretability with parameters of a class of structures in a class of structures (Tyrrell, Definitions 2.1 and 2.2).
- Define uniform interpretability in the strict sense of a class of structures in a class of structures (Tyrrell, Definition 2.4).
- Prove that if $T_0$ is interpretable in the strict sense in $T_1$, meaning the class of models of $T_0$ is uniformly interpretable in the strict sense in the class of models of $T_1$, and $T_0$ is undecidable, then $T_1$ is undecidable (Tyrrell, Lemma 2.6).

## Sources

- B. Tyrrell, "Finite undecidability in PAC and PRC fields", *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465; read as arXiv:2212.12918v2, <https://arxiv.org/abs/2212.12918v2>: Theorem 2.7 and its proof.
