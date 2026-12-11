# Erdős Problem 605, as a statement

There is a function $f : \mathbb{N} \to \mathbb{R}$ with
$f(n) \to \infty$ as $n \to \infty$ such that for every $n \in \mathbb{N}$ there are a set $P$ of
$n$ distinct points on the unit sphere $\{x \in \mathbb{R}^3 : \|x\| = 1\}$ and a real number
$\delta$ for which the number of unordered pairs of distinct points of $P$ at distance $\delta$
is at least $f(n) \cdot n$.

Erdős, Hickerson and Pach's abstract states (ii) as: "for every $n$ there is a system of $n$ points
on $S^2$ such that the number of pairs at distance $\sqrt{2}$ from each other is at least
$\mathrm{const} \cdot n^{4/3}$" (read in the reprint). erdosproblems.com/605 states: "This was
solved by Erdős, Hickerson, and Pach [EHP89]."

As of 7 December 2026, the Lean statement `sphereRepeatedDistanceSuperlinear_holds` is proved in
this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee). Its refereed source, in the form quoted above, is P.
Erdős, D. Hickerson and J. Pach, Amer. Math. Monthly 96(7) (1989), 569–575, Theorem 2(ii),
https://doi.org/10.1080/00029890.1989.11972243.

## Sources

- P. Erdős, D. Hickerson and J. Pach, A problem of Leo Moser about repeated distances on the sphere, Amer. Math. Monthly 96(7) (1989), 569–575, https://doi.org/10.1080/00029890.1989.11972243, Theorem 2(ii), read in the reprint https://www.renyi.hu/~p_erdos/1989-02.pdf; T. F. Bloom, Erdős Problems, Problem #605, https://www.erdosproblems.com/605 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 11355–11359, informal status "proved", last update 2025-08-31).
