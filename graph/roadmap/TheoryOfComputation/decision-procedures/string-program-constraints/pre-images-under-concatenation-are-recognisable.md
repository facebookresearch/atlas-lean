# Pre-images of regular languages under concatenation are recognisable

The pairs of words whose concatenation a finite automaton accepts form a finite union of products of regular languages, one product for each state of the automaton.

Let $\Sigma$ be a finite alphabet and $A = (Q, q_0, F, \delta)$ a nondeterministic one-way finite automaton over $\Sigma$, with $\delta \subseteq Q \times \Sigma \times Q$, whose language $L(A)$ is the set of words that label a path of transitions from $q_0$ to a state of $F$. For $p \in Q$ and $P \subseteq Q$ write $A(p, P) = (Q, p, P, \delta)$ for $A$ with initial state $p$ and final states $P$. The pre-image of $L(A)$ under concatenation $\circ$ is

$$
\mathrm{Pre}_{\circ}(L(A)) = \{(u, v) \in \Sigma^* \times \Sigma^* : uv \in L(A)\} = \bigcup_{q \in Q} L(A(q_0, \{q\})) \times L(A(q, F)).
$$

So $\mathrm{Pre}_{\circ}(L(A))$ is a recognisable binary relation, a finite union of products of two regular languages, and the pairs of automata $(A(q_0, \{q\}), A(q, F))$ for $q \in Q$, computed from $A$, represent it.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 2 (the automata $A(q, P)$), Definition 3.1 (recognisable relations and their representations), Example 3.6 (the representation $(A_3(q_0, \{q_i\}), A_3(q_i, \{q_0\}))_{0 \le i \le 2}$ of the pre-image of concatenation) and Section 6.2.1 (the general construction, credited there to P. A. Abdulla, M. F. Atig, Y.-F. Chen, L. Holík, A. Rezine, P. Rümmer and J. Stenman, "String constraints for verification", CAV 2014).
