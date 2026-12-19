# Hereditary undecidability passes along uniform interpretations with parameters

A theory is *hereditarily undecidable* if every theory in the same language contained in it is not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). Here a class $\mathcal K_0$ of $\mathcal L_0$-structures is *uniformly interpretable* in a class $\mathcal K_1$ of $\mathcal L_1$-structures if there are an $\mathcal L_1$-formula $\delta(x_1, \ldots, x_n)$ and, for each atomic $\mathcal L_0$-formula $\varphi(y_1, \ldots, y_m)$, an $\mathcal L_1$-formula $\varphi'(\bar x_1, \ldots, \bar x_m)$ in disjoint $n$-tuples of variables, such that every $B \in \mathcal K_0$ has some $A \in \mathcal K_1$ and a surjection $f : \delta(A^n) \to B$ with $B \models \varphi(f(\bar a_1), \ldots, f(\bar a_m))$ exactly when $A \models \varphi'(\bar a_1, \ldots, \bar a_m)$, for all atomic $\varphi$ and all $\bar a_i \in \delta(A^n)$; it is *uniformly interpretable with parameters* if this holds after expanding $\mathcal L_1$ by finitely many constant symbols (Tyrrell, 2024, Definitions 2.1 and 2.2). Let $\mathcal L_0$ and $\mathcal L_1$ be finite languages, $T_0$ an $\mathcal L_0$-theory and $T_1$ an $\mathcal L_1$-theory, and suppose that the class of models of $T_0$ is uniformly interpretable with parameters in the class of models of $T_1$. If $T_0$ is hereditarily undecidable, then $T_1$ is hereditarily undecidable.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

- Define $\mathcal K_0$ to be uniformly interpretable in the strict sense in $\mathcal K_1$ if it is uniformly interpretable in $\mathcal K_1$ by formulas $\delta$ and $\varphi'$ as in the statement and, moreover, every $A \in \mathcal K_1$ has some $B \in \mathcal K_0$ and a surjection $f : \delta(A^n) \to B$ satisfying the same equivalences (Tyrrell, 2024, Definition 2.4).
- Prove that if $T_0$ is interpretable in the strict sense in $T_1$, meaning the class of models of $T_0$ is uniformly interpretable in the strict sense in the class of models of $T_1$, and $T_0$ is undecidable, then $T_1$ is undecidable (Tyrrell, 2024, Lemma 2.6).

## Sources

- B. Tyrrell, "Finite undecidability in PAC and PRC fields", *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465; read as arXiv:2212.12918v2, <https://arxiv.org/abs/2212.12918v2>: Theorem 2.7 and its proof.
