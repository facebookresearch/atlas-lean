# German–Sistla parameterized reasoning about systems with many processes

For systems of arbitrarily many identical finite-state processes synchronizing by rendezvous, with or without a distinguished control process, verification of temporal properties of one process for all system sizes is decidable.

**Theorem (German and Sistla, 1992).** Let $U$ be a finite-state user process and $C$ an optional finite-state control process, communicating by synchronous pairwise rendezvous on a finite set of actions. For $n \ge 1$ let $S_n = C \parallel U^n$ be the system with $n$ copies of $U$. A computation of $S_n$ is an infinite sequence of global states in which each step is an internal step of one process or a rendezvous of two processes, and $S_n \models \varphi$ means that every computation satisfies $\varphi$. Given an LTL formula $\varphi$ over the local states of the control process and of one user process (indexed by a process variable), it is decidable whether $S_n \models \varphi$ for all $n \ge 1$. Without a control process, and for formulas without the next-time operator, the problem is decidable in time polynomial in the size of $U$ for each fixed formula. The truth of such a formula depends only on the order in which the observed user passes through its local states, not on the number of global steps that it spends in each of them.

## Expansion

The family $\{S_n\}$ is abstracted by a vector addition system with states whose counters record how many user processes are in each local state, while the control process and the distinguished user process remain explicit. Verification for all $n$ then reduces to questions about infinite runs of this vector addition system that are decidable via Karp–Miller style coverability analysis. Without a control process and without the next-time operator the analysis simplifies: up to repetition of local states, the executions of one user process are the words accepted by a Büchi automaton of size linear in the size of $U$, which is found in polynomial time by a graph construction and linear programming (Section 4 of the paper). The restriction on the formula matters. With the next-time operator over global steps a formula can require that the observed user takes part in every step; this user then acts as a control process, and the polynomial bound is not claimed.

Key unstated prerequisites needed before this node is ready for formalization:

- Counter abstraction of identical processes as a vector addition system with states
- Coverability trees and the decidability of fair infinite runs in vector addition systems

## Depends on

None.

## Proof depends on

- [Vector addition systems](../../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/vector-addition-systems.md)
- [Coverability is decidable for well-structured transition systems](../../timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md)

## Sources

- S. M. German and A. P. Sistla, "Reasoning about systems with many processes", Journal of the ACM 39(3) (1992), 675–735, [doi:10.1145/146637.146681](https://doi.org/10.1145/146637.146681) (Section 2.3 for computations and executions, Section 3 with Theorem 3.6 for systems with a control process, Section 4 for identical processes and formulas without the next-time operator).
