# A counting normal form for order-free process sentences

Let $A$ be a finite partitioned action alphabet. For every sentence $\varphi$ of $\mathrm{FO}_A[\sim]$ one can effectively find a bound $B\in\mathbb N$ and a disjunction of conjunctions equivalent to $\varphi$ on process executions. Each conjunct counts processes of **one type and one profile**: it says that exactly $m$, or at least $m$, processes of type $\theta$ have profile $\ell$, for some $m\in\mathbb N$, $\theta\in\{\mathrm s,\mathrm e,\mathrm{se}\}$ and $\ell:A\to\{0,\ldots,B\}$.

A process has profile $\ell$ if for each action $a$ it has exactly $\ell(a)$ positions labelled $a$ when $\ell(a)<B$, and at least $B$ such positions when $\ell(a)=B$. The inner tests count positions in a single process class; the outer test counts distinct processes, not positions. Neither count uses the order of events.

## Depends on

- [First-order logic on process executions](first-order-execution-logic.md)

## Proof depends on

- [Locality steps for counting process classes](locality-steps-for-process-classes.md)

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, §4.1, Theorem 6 and the definition of the profile test immediately before it; [full version](https://arxiv.org/abs/1910.14294v1), Appendix B.
