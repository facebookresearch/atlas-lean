# General resolution p-simulates CDCL

Every refutation produced by a CDCL solver using any resolution-based conflict-clause learning scheme (including 1-UIP), arbitrary restarts, and arbitrary clause deletions translates in polynomial time into a general resolution refutation of size at most $n(m + 1)$ for $m$ learned clauses and a final level-$0$ conflict.

Let $F$ be an unsatisfiable CNF formula over $n$ variables, and let $\Pi$ be a CDCL refutation trace of $F$ consisting of $m$ conflict-learning episodes (under any asserting or cut-based resolution learning scheme such as 1-UIP, allowing arbitrary decision heuristics, backjumping, restarts, and clause deletions) followed by a final level-$0$ conflict (deriving the empty clause $\bot$).

**Theorem (Beame–Kautz–Sabharwal).** There is a deterministic polynomial-time procedure translating $\Pi$ into a general (DAG-like) resolution refutation $\pi$ of $F$ whose number of resolution steps is at most $\sum_{j=1}^{m+1} |M^{(j)}| \le n (m + 1)$, where $|M^{(j)}| \le n$ is the trail length at the $j$-th conflict ($1 \le j \le m$ for the $m$ learned clauses and $j = m + 1$ for the final level-$0$ conflict). Hence general resolution p-simulates CDCL (with or without restarts and clause deletions).

**Proof sketch.** Each learned conflict clause $C_j$ ($1 \le j \le m$) is derived from the active clause database $F \cup \{C_1, \dots, C_{j-1}\}$ by a trivial resolution derivation of length at most $|M^{(j)}| \le n$, and the final level-$0$ conflict resolves to $\bot$ in at most $|M^{(m+1)}| \le n$ steps. Concatenating these $m + 1$ trivial resolution derivations into a single DAG-like resolution sequence (retaining any deleted learned clauses in the DAG once derived) yields a valid general resolution refutation of $F$ with at most $n(m + 1)$ binary resolution steps, constructible in time linear in the trace size.

## Depends on

- [Conflict-driven clause learning as a proof system](../../resolution-tradeoffs-lifting-and-qbf/cdcl-and-resolution-length/cdcl-proof-system.md)
- [Resolution refutation](../../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md)
- [Polynomial-time translation of proofs](../../../../propositional-logic/propositional-proof-complexity/polynomial-time-translation-of-proofs.md)

## Proof depends on

- [1-UIP conflict analysis yields an asserting, RUP, trivial-resolution clause](first-uip-clause-is-asserting-and-derivable.md)
- [Conflict-driven clause learning as a proof system](../../resolution-tradeoffs-lifting-and-qbf/cdcl-and-resolution-length/cdcl-proof-system.md)

## Sources

- P. Beame, H. Kautz, and A. Sabharwal, "Towards understanding and harnessing the potential of clause learning", *Journal of Artificial Intelligence Research* 22:319–351, 2004, [doi:10.1613/jair.1410](https://doi.org/10.1613/jair.1410) (Theorem 1: every clause-learning refutation converts to a general resolution refutation with linear-per-conflict overhead).
- K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers as resolution engines", *Artificial Intelligence* 175(2):512–525, 2011, [doi:10.1016/j.artint.2010.10.002](https://doi.org/10.1016/j.artint.2010.10.002) (Section 2–3: resolution extraction from CDCL runs).
