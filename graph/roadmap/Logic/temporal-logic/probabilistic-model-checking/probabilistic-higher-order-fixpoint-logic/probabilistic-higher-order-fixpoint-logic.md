# Probabilistic higher-order fixpoint logic

PHFL is a probabilistic, higher-order extension of the modal μ-calculus: its formulas denote quantitative predicates on the states of a finite Markov chain, and fixpoints and λ-abstractions may range over higher-order functions on them.

**Definition.** Let $M$ be a Markov chain on a finite set $S$ of states, with an initial state, transition probabilities $P(s, s')$ and a labeling of each state by a set of atomic propositions from $AP$, and let $p \mapsto \neg p$ be a map on $AP$ such that $\neg p$ labels exactly the states that $p$ does not label. *Types* are $\tau ::= \mathrm{Prop} \mid \tau_1 \to \tau_2$; the domain of $\mathrm{Prop}$ is the set of functions $S \to [0, 1]$, and the domain of $\tau_1 \to \tau_2$ is the complete lattice of monotone functions from the domain of $\tau_1$ to the domain of $\tau_2$. The well-typed formulas over a context of typed variables are

$$
\varphi ::= p \mid X \mid \varphi \vee \varphi \mid \varphi \wedge \varphi \mid [\varphi]_J \mid \square\varphi \mid \lozenge\varphi \mid \bigcirc\varphi \mid \mu X.\varphi \mid \nu X.\varphi \mid \lambda X.\varphi \mid \varphi\,\varphi,
$$

where $J$ is either $> r$ for a rational $0 \le r < 1$ or $\ge r$ for a rational $0 < r \le 1$. A *semantics* of PHFL on $M$ assigns to each formula $\varphi$ a monotone map $\eta \mapsto ⟦\varphi⟧_\eta$ from the environments of its context to the domain of its type such that, in every environment $\eta$ and at every state $s$: $p$ is $1$ if $p$ labels $s$ and $0$ otherwise; a variable has its value in $\eta$; $\vee$ and $\wedge$ are the pointwise maximum and minimum; $[\varphi]_J$ is $1$ where $⟦\varphi⟧_\eta(s)$ lies in $J$ and $0$ elsewhere; $\square\varphi$ and $\lozenge\varphi$ are the infimum and the supremum of $⟦\varphi⟧_\eta(s')$ over the states $s'$ with $P(s, s') > 0$, and $\bigcirc\varphi$ is $\sum_{s' \in S} P(s, s') \cdot ⟦\varphi⟧_\eta(s')$; $\mu X.\varphi$ and $\nu X.\varphi$ are the least and the greatest fixpoints of the map sending $x$ to the value of $\varphi$ with $X$ bound to $x$; $\lambda X.\varphi$ is that map; and $\varphi\,\psi$ applies the value of $\varphi$ to the value of $\psi$. The task is a semantics of PHFL on every such $M$.

## Remarks

The source's claims beyond the statement above.

- [Formula order](order.md) and [the order-zero fragment](mu-pformula.md). For the type-order equations, see Mitani, Kobayashi and Tsukada, §2.2, p. 15:4.
- [Initial-state satisfaction](problem.md) and [model-checking inputs](model-checking-input.md). See §2.3, p. 15:6, and Definition 3.1.
- The order-1 fragment of PHFL can express strictly more than the $\mu^p$-calculus (Mitani, Kobayashi and Tsukada, Theorem 2.9, p. 15:6). See also Remark 2.7 on monotonicity and the comparison immediately after Definition 3.1 on decidability.

## Sources

- Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic", *Logical Methods in Computer Science* 17(4), 2021, paper 15, pp. 15:1–15:36, <https://doi.org/10.46298/lmcs-17(4:15)2021>; numbers from arXiv:2011.14303v4, <https://arxiv.org/abs/2011.14303v4>: Definition 2.1, Section 2.2 (syntax, types, order), Section 2.3 (semantics, the relation $M \models \varphi$), Theorem 2.9 and Definition 3.1.
