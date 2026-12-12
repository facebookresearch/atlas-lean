# Negation of the strict Erdős–Simonovits balanced subgraph claim (ε, α < 1), as a statement

It is not the case that for all reals
$\varepsilon$ and $\alpha$ with $0 < \varepsilon < 1$ and $0 < \alpha < 1$, for all sufficiently
large real $D$ and then all sufficiently large $n$, every simple graph $G$ on the vertex set
$\{0, \dots, n-1\}$ with more than $n^{1+\alpha}$ edges has a (not necessarily induced) subgraph
$H$ with some number $m$ of vertices such that $H$ is $D$-balanced (its maximum degree is at most
$D$ times its minimum degree), $m > n^{1-\alpha}$, and $H$ has more than $\varepsilon m^{1+\alpha}$
edges.

erdosproblems.com/1077 poses the problem as: "Let $\epsilon,\alpha>0$ and $D$ and $n$ be
sufficiently large. If $G$ is a graph on $n$ vertices with at least $n^{1+\alpha}$ edges, then must
$G$ contain a $D$-balanced subgraph on $m>n^{1-\alpha}$ vertices with at least
$\epsilon m^{1+\alpha}$ edges?"

The site adds: "The fact that no
more than $\ll n^\alpha$ vertices is possible in general is witnessed by a complete bipartite graph,
where one side has $\approx n^\alpha$ many vertices."

As of 7 December 2026, the Lean statement `mainPositive_refuted` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
The problem is solved in the form of this Lean statement only.

## Sources

- T. F. Bloom, Erdős Problems, Problem #1077, https://www.erdosproblems.com/1077 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 20295–20299, informal status "disproved", last update 2025-12-29).
