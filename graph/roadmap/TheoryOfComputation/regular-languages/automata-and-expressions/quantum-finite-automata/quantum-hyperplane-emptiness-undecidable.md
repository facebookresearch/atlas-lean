# Quantum hyperplane emptiness is undecidable

Given a [quantum automaton](quantum-automaton-for-reachability.md) $\mathcal A$
with a one-dimensional initial subspace and a nonempty action set, and a
codimension-one subspace $V$ given by its rational complex orthogonal
projection matrix, there is no algorithm that decides whether any finite
sequence of actions sends an initial unit vector into $V$.

More explicitly, let $v$ be any unit vector in the initial line and let
$\ell$ be a nonzero complex linear functional with kernel $V$. For an action
word $w=a_1\cdots a_k$, put $U_w=U_{a_k}\cdots U_{a_1}$, with the identity
operator for the empty word. The question is whether $\ell(U_w v)=0$ for
some $w$, including the empty word. Membership in $V$ is independent of the
choice of $v$ in the initial line. This is the emptiness problem for the
language of finite action words that reach $V$.

## Depends on

- [Quantum automata for reachability](quantum-automaton-for-reachability.md)
- [Orthogonal projection](../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Non-strict thresholds for measure-once quantum automata are undecidable](non-strict-thresholds-for-measure-once-quantum.md)

## Sources

- Y. Li and M. Ying, “(Un)decidable Problems about Reachability of Quantum
  Systems,” CONCUR 2014, pp. 482–496,
  [doi:10.1007/978-3-662-44584-6_33](https://doi.org/10.1007/978-3-662-44584-6_33);
  [arXiv:1401.6249v1](https://arxiv.org/abs/1401.6249v1), §§2.2 and 2.4,
  and §3.3 (Theorem 3.3).
- V. D. Blondel, E. Jeandel, P. Koiran and N. Portier, “Decidable and
  Undecidable Problems about Quantum Automata,” *SIAM Journal on Computing*
  34(6), 2005, pp. 1464–1473,
  [doi:10.1137/S0097539703425861](https://doi.org/10.1137/S0097539703425861);
  [arXiv:quant-ph/0304082v1](https://arxiv.org/abs/quant-ph/0304082v1), §2
  (zero-probability emptiness in Theorem 2.1 and its reduction from nonempty
  Post correspondence solutions).
