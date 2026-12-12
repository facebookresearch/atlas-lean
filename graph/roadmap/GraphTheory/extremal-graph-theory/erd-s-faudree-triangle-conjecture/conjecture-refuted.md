# Negation of the Erdős–Faudree triangle conjecture, as a statement

It is not true that for every real
$\varepsilon > 0$ and all sufficiently large $n$, every simple graph on the vertex set
$\{0, \dots, n-1\}$ with more than $n^2/4$ edges contains a triangle $T$ and a set of more than
$(1/2 - \varepsilon)n$ vertices, each adjacent to two distinct vertices of $T$.

As of 7 December 2026, the Lean statement `conjecture_refuted` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- J. Ma and Q. Tang, On Erdős Problem #1034, note (unrefereed), http://staff.ustc.edu.cn/~jiema/Erdos-1034.pdf, Theorem 2.1 and its proof; T. F. Bloom, Erdős Problems, Problem #1034, https://www.erdosproblems.com/1034 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 19479–19483, informal status "disproved", last update 2025-12-04).
