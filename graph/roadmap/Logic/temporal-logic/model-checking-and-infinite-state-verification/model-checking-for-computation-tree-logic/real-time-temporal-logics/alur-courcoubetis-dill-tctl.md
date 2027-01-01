# Alur–Courcoubetis–Dill TCTL model checking

Model checking the timed computation tree logic TCTL over timed automata is PSPACE-complete via the region graph, while satisfiability of TCTL over dense time is undecidable.

**Theorem (Alur, Courcoubetis and Dill, 1993).** TCTL extends CTL with time-bounded until operators $\mathbf E[\varphi \, \mathbf U_{\sim c} \, \psi]$ and $\mathbf A[\varphi \, \mathbf U_{\sim c} \, \psi]$ with ${\sim} \in \{<, \le, =, \ge, >\}$ and $c \in \mathbb N$, interpreted over the dense-time runs of a timed automaton with clocks ranging over $\mathbb R_{\ge 0}$. Given a timed automaton $\mathcal A$ and a TCTL formula $\varphi$, deciding whether $\mathcal A \models \varphi$ is $\mathrm{PSPACE}$-complete, with constants written in binary. The satisfiability problem of TCTL, whether some dense-time structure, not necessarily one given by a finite timed automaton, satisfies a given formula, is undecidable ($\Sigma^1_1$-hard).

## Expansion

The algorithm adds a fresh clock for each timing constraint and labels the states of the region graph, whose regions are equivalence classes of clock valuations under integer parts, fractional-part order and the maximal constants; TCTL formulas are invariant on regions, so labelling proceeds as for CTL on a graph of exponential size explored in polynomial space. Hardness comes from reachability for timed automata, and undecidability of satisfiability encodes two-counter machines in dense time.

Key unstated prerequisites needed before this node is ready for formalization:

- Region equivalence of clock valuations and the region graph of a timed automaton
- Invariance of TCTL formulas under region equivalence

## Depends on

- [Region abstraction decides reachability for timed automata](../../timed-and-infinite-state-verification/region-abstraction-decides-reachability-for.md)

## Proof depends on

- [Region abstraction decides reachability for timed automata](../../timed-and-infinite-state-verification/region-abstraction-decides-reachability-for.md)

## Sources

- R. Alur, C. Courcoubetis and D. Dill, "Model-checking in dense real-time", Information and Computation 104(1) (1993), 2–34, [doi:10.1006/inco.1993.1024](https://doi.org/10.1006/inco.1993.1024) (main theorems).
