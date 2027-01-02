# Simple probabilistic word automata

Consider the transition table of a [probabilistic automaton](../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)
with finite alphabet $\Sigma$, finite state set $Q$ and initial state $q_0\in Q$. For $p\in Q$ and
$a\in\Sigma$, let $\delta(p,a)$ be the distribution on $Q$ in row $p$ of the matrix for $a$.
Write $[x]$ for the probability distribution concentrated at $x$.

The automaton $A=(Q,q_0,\delta)$ is **simple** if for every $p,a$ there are $r,s\in Q$ with

$$
\delta(p,a)=\tfrac12[r]+\tfrac12[s].
$$

The two successors may coincide: $r=s$ gives a deterministic step. Simplicity places no condition
on the set $F\subseteq Q$ used for acceptance.

## Depends on

- [Probabilistic automata and cut-point languages](../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)

## Proof depends on

None.

## Sources

- R. Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. See arXiv:2002.03664v2, §2, p. 5
  (distributions with repeated outcomes), and §2.3, p. 8 (simplicity).
- H. Gimbert and Y. Oualhadj, [*Probabilistic Automata on Finite Words: Decidable and Undecidable Problems*](https://hal.science/hal-00456538v3),
  ICALP 2010, pp. 527–538. See HAL hal-00456538v3, §1 (matrix convention) and §2.1, Definition 2.
