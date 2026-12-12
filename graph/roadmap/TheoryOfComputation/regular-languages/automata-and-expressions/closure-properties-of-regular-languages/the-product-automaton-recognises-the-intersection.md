# The product automaton recognises the intersection

Let $\Sigma$ be a finite alphabet and let $A_1 = (Q_1, q_{0,1}, F_1, \delta_1)$ and $A_2 = (Q_2, q_{0,2}, F_2, \delta_2)$ be nondeterministic finite automata over $\Sigma$, each with a finite set of states, one initial state, a set of final states and a transition relation $\delta_i \subseteq Q_i \times \Sigma \times Q_i$. Their *product* is the automaton

$$
A_1 \times A_2 = (Q_1 \times Q_2, (q_{0,1}, q_{0,2}), F_1 \times F_2, \delta_1 \times \delta_2),
$$

where $\delta_1 \times \delta_2$ is the set of tuples $((q_1, q_2), a, (q_1', q_2'))$ with $(q_1, a, q_1') \in \delta_1$ and $(q_2, a, q_2') \in \delta_2$. Then

$$
L(A_1 \times A_2) = L(A_1) \cap L(A_2).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 2, Definition 2.2 and the paragraph "Operations of FAs" (the product $A_1 \times A_2$ and "Evidently, we have $L(A_1 \times A_2) = L(A_1) \cap L(A_2)$").
