# The small-set expansion hypothesis

For a $d$-regular graph $G = (V, E)$ with $V$ finite and nonempty and $d \ge 1$, and a nonempty $S \subseteq V$, the **edge expansion** is $\Phi_G(S) = |E(S, V \setminus S)| / (d|S|)$. For $0 < \eta < 1/2$ and $\delta > 0$, the **small-set expansion problem** $\mathrm{SSE}(\eta, \delta)$ asks to distinguish graphs having a set $S$ of measure $|S|/|V| = \delta$ with $\Phi_G(S) \le \eta$ from graphs in which every set of measure $\delta$ has $\Phi_G(S) \ge 1 - \eta$. The **small-set expansion hypothesis** (Raghavendra-Steurer) asserts that for every $\eta \in (0, 1/2)$ there is $\delta > 0$ such that $\mathrm{SSE}(\eta, \delta)$ is NP-hard.

## Remarks

Raghavendra and Steurer (Section 1, Problem 1 and Conjecture 1.3) and Raghavendra, Steurer and Tulsiani (Section 1) state the hypothesis for every $\eta > 0$; the two cases of their problem, which Raghavendra, Steurer and Tulsiani call a promise problem, are disjoint only when $\eta < 1/2$, a restriction they leave implicit. For $\eta \ge 1/2$ the cases overlap: in the $4$-cycle with $\delta = 1/2$, two adjacent vertices form a set with $\Phi_G(S) = 1/2 \le \eta$, and every set of two vertices has $\Phi_G(S) \ge 1/2 \ge 1 - \eta$ (derived here). A reduction showing $\mathrm{SSE}(\eta, \delta)$ NP-hard also shows $\mathrm{SSE}(\eta', \delta)$ NP-hard for $\eta \le \eta' < 1/2$, since both cases only grow, so the hypothesis for every $\eta \in (0, 1/2)$ is the hypothesis for every sufficiently small $\eta > 0$ (derived here).

## Expansion

Statement prerequisites:

- [Edge expansion of a vertex set](../../../../GraphTheory/algebraic-graph-theory/strongly-regular-graphs-and-classical-families/grassmann-graphs/untitled.md)

## Sources

- P. Raghavendra, D. Steurer, "Graph expansion and the unique games conjecture", STOC (2010), Section 1, Problem 1 (Gap-Small-Set Expansion) and Conjecture 1.3 (the Gap-Small-Set Expansion Conjecture).
- P. Raghavendra, D. Steurer, M. Tulsiani, "Reductions between expansion problems", CCC (2012), arXiv:1011.2586, Section 1 (the Small-Set Expansion Hypothesis and the promise problem Small-Set Expansion with parameters $(\eta, \delta)$).
