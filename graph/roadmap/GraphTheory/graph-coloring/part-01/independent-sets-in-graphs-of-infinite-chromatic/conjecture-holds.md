# Erdős Problem 750 for nonnegative functions, as a statement

The statement that the following three assertions all hold. (i) For every function
$f : \mathbb{N} \to \mathbb{R}_{\ge 0}$ with $f(m) \to \infty$ as $m \to \infty$ there is a
simple graph $G$ with infinite chromatic number such that for every $m > 0$, every set $S$ of
exactly $m$ vertices of $G$ contains an independent set $I$ of $G$ with $|I| \ge m/2 - f(m)$.
(ii) For every real $\varepsilon > 0$ there is a simple graph $G$ with infinite chromatic number
such that for every $m > 0$, every set of exactly $m$ vertices of $G$ contains an independent
set of $G$ with at least $m/2 - \varepsilon m$ elements. (iii) For every real $c > 1/4$ there
is a simple graph $G$ with infinite chromatic number such that for every $m > 0$, every set of
exactly $m$ vertices of $G$ contains an independent set of $G$ with at least $m/2 - cm$
elements.

As of 7 December 2026, Erdős Problem 750 is solved in that form only: the Lean statement
`conjecture_holds`, the nonnegative form stated above, is proved in this library (Lean 4, Mathlib
commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`, `Classical.choice`,
`Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- https://www.erdosproblems.com/latex/750 (live page, read 7 December 2026), whose references are [Er69b] P. Erdős, Problems and results in chromatic graph theory, Proof Techniques in Graph Theory (1969), 27–35; [EHS82] P. Erdős, A. Hajnal and E. Szemerédi, On almost bipartite large chromatic graphs, Theory and practice of combinatorics (1982), 117–123; [ErHa67b] P. Erdős and A. Hajnal, On chromatic graphs, Mat. Lapok (1967), 1–4; the erdosproblems database, `data/problems.yaml` (lines 14156–14174) and `CONTRIBUTING.md` at commit 316743ec72c7aabac8770f0702901bdfb0edb454 (7 December 2026), https://github.com/teorth/erdosproblems/blob/316743ec72c7aabac8770f0702901bdfb0edb454/data/problems.yaml#L14156-L14174.
