# The value-1 problem for simple probabilistic word automata is undecidable

Given a [simple probabilistic word automaton](simple-probabilistic-word-automata.md) $A$ with finite
alphabet $\Sigma$, finite state set $Q$ and initial state $q_0$, let $F\subseteq Q$ be its final states.
Write $P_{A,F}(u)$ for the probability that the state after the last letter of $u$ is in $F$, using
$q_0$ for the empty word.

There is no algorithm that decides, on input $A,F$, whether

$$
\forall \varepsilon>0\;\exists u\in\Sigma^*:\quad P_{A,F}(u)\ge 1-\varepsilon.
$$

Thus the question is whether the supremum of the acceptance probabilities equals $1$, not whether
one word attains $1$.

## Depends on

- [Probabilistic automata and cut-point languages](../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)
- [Simple probabilistic word automata](simple-probabilistic-word-automata.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of strict cut-point emptiness at one half for simple automata](simple-strict-emptiness.md)

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2, §2.3,
  pp. 8–9, especially Theorem 2.5 for the restriction to simple automata.
- H. Gimbert and Y. Oualhadj, [*Probabilistic Automata on Finite Words: Decidable and Undecidable Problems*](https://hal.science/hal-00456538v3),
  ICALP 2010, pp. 527–538. See HAL hal-00456538v3, Definitions 1–2, Theorem 1 and §3, Problem 5,
  Theorem 4 and the discussion of the reduction after it.
