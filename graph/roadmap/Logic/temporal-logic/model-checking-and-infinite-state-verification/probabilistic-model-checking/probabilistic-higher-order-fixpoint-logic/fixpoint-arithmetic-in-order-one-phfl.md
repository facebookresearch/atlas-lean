# Fixpoint arithmetic in order-1 PHFL over a four-state Markov chain

Let $M$ be the Markov chain with states $t,s_1,s_2,z$, initial state $t$ and transition probabilities

$$
P(t,s_1)=P(t,s_2)=\tfrac12,\qquad P(s_i,s_i)=P(s_i,z)=\tfrac12\ (i=1,2),\qquad P(z,z)=1,
$$

in which $s_1$ and $s_2$ are labeled by $p$, only $s_1$ is labeled by $a$, only $s_2$ is labeled by $b$, and the complementary propositions $\neg p,\neg a,\neg b$ label the other states.

There is a computable injective map $\mathrm{tr}$ from the formulas without free variables of [positive fixpoint arithmetic](positive-fixpoint-arithmetic.md) to closed formulas of type $\mathrm{Prop}$ and [order](order.md) at most $1$ of [PHFL](probabilistic-higher-order-fixpoint-logic.md) such that

$$
\varphi\text{ is true}\iff M\models\mathrm{tr}(\varphi).
$$

A number $n$ is represented by a pair $(X,\bar X)$ of quantitative propositions with $X(s_1)=X(s_2)=2^{-n}$, $X(z)=0$, $\bar X(s_1)=\bar X(s_2)=1-2^{-n}$ and $\bar X(z)=1$; the values at $t$ are arbitrary.

## Depends on

- [Positive fixpoint arithmetic](positive-fixpoint-arithmetic.md)
- [Probabilistic higher-order fixpoint logic](probabilistic-higher-order-fixpoint-logic.md)
- [Order](order.md), for the order of a formula.
- [Problem](problem.md), for the relation $M\models\varphi$.

## Expansion

A good expansion gives the translations of $0$, of the successor and of the two comparisons, and then an induction on formulas in which least and greatest fixpoints are compared through their transfinite approximations.

## Sources

- Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic", *Logical Methods in Computer Science* 17(4), 2021, paper 15, pp. 15:1–15:36, <https://doi.org/10.46298/lmcs-17(4:15)2021>, in the numbering of arXiv:2011.14303v4, Theorem 4.8 and Corollary 4.9 (not read; unverified), for a translation of fixpoint arithmetic into PHFL over a Markov chain with four states. The chain and the translation used here are derived here.
