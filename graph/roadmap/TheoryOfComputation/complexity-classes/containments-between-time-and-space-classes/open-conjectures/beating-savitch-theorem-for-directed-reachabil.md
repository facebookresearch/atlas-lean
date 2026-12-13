# Beating Savitch's theorem for directed reachability

Can reachability in directed graphs be decided in deterministic space $O((\log n)^{2-\varepsilon})$ for some fixed $\varepsilon > 0$? Savitch's theorem gives space $O((\log n)^2)$, and no deterministic algorithm with space $o((\log n)^2)$ is known.

Machines are deterministic multitape Turing machines with a read-only input tape; only work-tape cells count toward space. $\mathrm{STCON}$ is the set of triples $(G, s, t)$ where $G$ is a directed graph on $\{1, \dots, n\}$ given by its adjacency matrix and there is a directed path, possibly of length $0$, from $s$ to $t$.

**Question.** Are there $\varepsilon > 0$ and a deterministic machine that decides $\mathrm{STCON}$ using $O((\log n)^{2-\varepsilon})$ work-tape cells on $n$-vertex graphs?

A smaller $\varepsilon$ only weakens the space bound, so take $0 < \varepsilon \le 1$; then the bound also covers the $O(\log n)$ cells that a log-space reduction uses. Since $\mathrm{STCON}$ is $\mathsf{NL}$-complete under log-space many-one reductions and $\mathrm{DSPACE}(O((\log n)^{2-\varepsilon}))$ is closed under them, a positive answer is equivalent to $\mathsf{NL} \subseteq \mathrm{DSPACE}(O((\log n)^{2-\varepsilon}))$ for some $0 < \varepsilon \le 1$, and by padding it would give $\mathrm{NSPACE}(s) \subseteq \mathrm{DSPACE}(s^{2-\varepsilon})$ for space-constructible $s(n) \ge \log n$.

## Depends on

- [Reachability in a directed graph](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/adjacency-list/reachable.md)
- [Deterministic space classes on multi-tape machines](../../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dspace.md)
- [The complexity class NL](../../time-and-space-complexity-classes/nl.md)

## Proof depends on

None.

## What would settle it

- A deterministic algorithm for $\mathrm{STCON}$ in space $O((\log n)^{2-\varepsilon})$ for some $\varepsilon > 0$ would settle it positively.
- A proof that every deterministic machine deciding $\mathrm{STCON}$ uses $\Omega((\log n)^2)$ space, or even $(\log n)^{2-o(1)}$ space, would settle it negatively; any such bound would also prove $\mathsf{L} \ne \mathsf{NL}$.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Savitch's midpoint recursion gives space $O((\log n)^2)$ (see [Savitch's theorem: NPSPACE = PSPACE](../../savitch.md) and [The Savitch predicate decides bounded reachability](../savitch-s-midpoint-recursion-for-bounded-reachab/reach-in-iff-relates-within-steps.md)). Barnes, Buss, Ruzzo and Schieber decide $\mathrm{STCON}$ in polynomial time and space $n / 2^{\Theta(\sqrt{\log n})}$. Undirected reachability is in $\mathsf{L}$ (Reingold), and randomized logspace is in deterministic space $O((\log n)^{3/2})$ (Saks and Zhou). In the jumping automaton on graphs model, Cook and Rackoff prove a lower bound $\Omega((\log n)^2 / \log\log n)$ for directed reachability. Cook and Mertz decide Tree Evaluation, earlier proposed as a candidate for separating $\mathsf{L}$ from $\mathsf{P}$, in space $O(\log n \cdot \log\log n)$.

## Sources

- W. J. Savitch, "Relationships between nondeterministic and deterministic tape complexities", *Journal of Computer and System Sciences* 4(2) (1970), 177–192, https://doi.org/10.1016/S0022-0000(70)80006-X.
- G. Barnes, J. F. Buss, W. L. Ruzzo and B. Schieber, "A sublinear space, polynomial time algorithm for directed s-t connectivity", *SIAM Journal on Computing* 27(5) (1998), 1273–1282, https://doi.org/10.1137/S0097539793283151.
- S. A. Cook and C. W. Rackoff, "Space lower bounds for maze threadability on restricted machines", *SIAM Journal on Computing* 9(3) (1980), 636–652, https://doi.org/10.1137/0209048.
- O. Reingold, "Undirected connectivity in log-space", *Journal of the ACM* 55(4) (2008), Article 17, https://doi.org/10.1145/1391289.1391291.
- M. Saks and S. Zhou, "$\mathrm{BP}_{\mathrm{H}}\mathrm{SPACE}(S) \subseteq \mathrm{DSPACE}(S^{3/2})$", *Journal of Computer and System Sciences* 58(2) (1999), 376–403, https://doi.org/10.1006/jcss.1998.1616.
- J. Cook and I. Mertz, "Tree evaluation is in space O(log n · log log n)", *Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024)*, 1268–1278, https://doi.org/10.1145/3618260.3649664.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, https://doi.org/10.1017/CBO9780511804090.
