# Moving edge guards to intermediate location invariants

Let $A$ be a parametric timed automaton with invariant $\top$ at every location, where $\top$ is the empty conjunction of constraints. Construct $T(A)$ with the same clocks, parameters, original locations, and initial location. For each edge $e=(\ell,g,a,R,\ell')$, with guard $g$, action $a$, and set $R$ of clocks to reset, introduce a location $m_e$ with invariant $g$. These locations are distinct from each other and from the original locations. Replace $e$ by $e^-=(\ell,\top,a,\varnothing,m_e)$ and $e^+=(m_e,\top,\varepsilon,R,\ell')$, where $\varepsilon$ is a silent action. The original locations keep invariant $\top$, and there are no other edges. This defines the transition structure of $T(A)$; proposition labels play no role in the construction.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)

## Proof depends on

None.

## Sources

- É. André, D. Lime and M. Ramparison, "On the expressive power of invariants in parametric timed automata", IEEE ICECCS (2019), pp. 87–96, doi:10.1109/ICECCS.2019.00017; arXiv:1908.06633v1, Section III-A, p. 3.
