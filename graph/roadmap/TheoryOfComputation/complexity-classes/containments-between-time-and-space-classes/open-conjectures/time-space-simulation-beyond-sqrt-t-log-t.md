# Simulating deterministic time in space below the square root

Can every multitape Turing machine running in time $t$ be simulated in space $t^{1/2-\varepsilon}$ for some fixed $\varepsilon > 0$? Williams proved $\mathrm{DTIME}(t) \subseteq \mathrm{DSPACE}(\sqrt{t \log t})$, improving the bound $O(t / \log t)$ of Hopcroft, Paul and Valiant.

$\mathrm{DTIME}(t)$ and $\mathrm{DSPACE}(s)$ are the classes of languages decided by deterministic multitape Turing machines (any fixed number of tapes per machine) within $O(t(n))$ steps and $O(s(n))$ work-tape cells on inputs of length $n$.

**Question.** Is there $\varepsilon > 0$ such that $\mathrm{DTIME}(t) \subseteq \mathrm{DSPACE}(t^{1/2-\varepsilon})$ for every time-constructible $t(n) \ge n$?

For comparison, Williams shows $\mathrm{DTIME}(t) \subseteq \mathrm{DSPACE}(\sqrt{t \log t})$ for every $t(n) \ge n$, and deduces that some problems solvable in linear space need time $n^{2-\delta}$ on multitape machines for every $\delta > 0$.

## Depends on

- [Deterministic time classes on multi-tape machines](../../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [Deterministic space classes on multi-tape machines](../../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dspace.md)

## Proof depends on

None.

## What would settle it

- A simulation of time $t$ in space $t^{1/2-\varepsilon}$ for a fixed $\varepsilon > 0$ would settle it positively; combined with the space hierarchy theorem, as in Williams's corollary, it would give linear-space problems that need time $n^{2+\delta}$ for some $\delta > 0$.
- A negative answer needs, for every $\varepsilon > 0$, a time-constructible $t$ and a language in $\mathrm{DTIME}(t)$ outside $\mathrm{DSPACE}(t^{1/2-\varepsilon})$, a space lower bound for time-bounded multitape computation.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. The trivial inclusion is $\mathrm{DTIME}(t) \subseteq \mathrm{DSPACE}(t)$ (see [Time classes are contained in space classes](../../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime-subset-dspace.md)); Hopcroft, Paul and Valiant improve it to $O(t / \log t)$ (see [Hopcroft–Paul–Valiant: multitape time t is simulable in space O(t / log t)](../../catalytic-space-and-tree-evaluation/space-efficient-circuit-and-tree-evaluation/hopcroft-paul-valiant-time-in-space.md)), and Williams reaches $O(\sqrt{t \log t})$ by reducing to Tree Evaluation and applying the space-efficient algorithm of Cook and Mertz.

## Sources

- R. Williams, "Simulating time with square-root space", arXiv:2502.17779v1, https://arxiv.org/abs/2502.17779v1; *Proceedings of the 57th Annual ACM Symposium on Theory of Computing (STOC 2025)*.
- J. Hopcroft, W. Paul and L. Valiant, "On time versus space", *Journal of the ACM* 24(2) (1977), 332–337, https://doi.org/10.1145/322003.322015.
- J. Cook and I. Mertz, "Tree evaluation is in space O(log n · log log n)", *Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024)*, 1268–1278, https://doi.org/10.1145/3618260.3649664.
