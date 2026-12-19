# Atserias–Fichte–Thurley randomized bounded-width CDCL simulation

A CDCL solver using uniformly random variable and polarity decisions, frequent restarts, and any asserting learning scheme (such as 1-UIP) refutes every $n$-variable CNF formula having a width-$w$ resolution refutation in expected time $n^{O(w)}$.

Let $F$ be an unsatisfiable CNF formula over $n \ge 1$ variables, and suppose $F$ admits a general resolution refutation $\pi$ of width at most $w \ge 1$ (every clause in $\pi$ contains at most $w$ literals). Consider a randomized CDCL algorithm executing:

- eager unit propagation to fixpoint;
- uniformly random choice of an unassigned variable and truth polarity for each decision;
- any asserting learning scheme (such as 1-UIP) without clause deletion;
- restarts after every conflict (or every fixed polynomial number of conflicts).

**Theorem (Atserias–Fichte–Thurley).** Under the randomized decision and restart policy above, CDCL derives the empty clause from $F$ in expected number of conflicts and expected runtime bounded by $n^{O(w)}$ (specifically $O(n^{2w + O(1)})$). In particular, for any family of unsatisfiable CNF formulas with bounded resolution width $w = O(1)$, randomized CDCL with frequent restarts runs in polynomial expected time.

**Proof sketch.** Order the clauses of the width-$w$ resolution refutation $\pi = (D_1, \dots, D_s)$ where $s \le (2n+1)^w$. Call a clause $D_j$ *absorbed* by the current clause database $\Delta$ if for every literal $\ell \in D_j$, unit propagation on $\Delta \cup \{\bar{u} : u \in D_j \setminus \{\ell\}\}$ derives $\ell$ or a conflict. While $\bot$ is not yet derived, let $D_j$ be the first clause of $\pi$ not yet absorbed by $\Delta$. Because both premises of $D_j$ are absorbed, falsifying $w - 1$ or $w$ specific literals of $D_j$ in a fresh restarted trail occurs with probability at least $(2n)^{-w}$ and forces a conflict whose learned asserting clause shrinks the set of unabsorbed literals of $D_j$; absorbing every literal of $D_j$ takes at most $w n$ such events, so all $s \le (2n+1)^w$ clauses become absorbed in expected $n^{O(w)}$ restarts.

## Depends on

- [Conflict-driven clause learning as a proof system](../../resolution-tradeoffs-lifting-and-qbf/cdcl-and-resolution-length/cdcl-proof-system.md)
- [Ben-Sasson–Wigderson for general resolution](../../../../propositional-logic/resolution-size-and-width/refutation-narrow.md)

## Proof depends on

- [1-UIP conflict analysis yields an asserting, RUP, trivial-resolution clause](first-uip-clause-is-asserting-and-derivable.md)
- [Clause learning p-simulates general resolution](../../../../propositional-logic/sat-solving/dpll-conflict-driven-clause-learning-and-solver-states/clause-learning-p-simulates-general-resolution.md)

## Sources

- A. Atserias, J. K. Fichte, and M. Thurley, "Clause-learning algorithms with many restarts and bounded-width resolution", *Journal of Artificial Intelligence Research* 40:353–373, 2011, [doi:10.1613/jair.3152](https://doi.org/10.1613/jair.3152) (Theorem 1: expected $n^{O(w)}$ time for randomized CDCL with restarts on width-$w$ refutable formulas).
- J. Nordström, "On the interplay between proof complexity and SAT solving", *ACM SIGLOG News* 2(3):19–44, 2015, [doi:10.1145/2815493.2815497](https://doi.org/10.1145/2815493.2815497) (Section 3.1: Atserias–Fichte–Thurley bounded-width simulation).
