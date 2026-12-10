# Erdős Problem 652, as a statement

For a finite set $X$ of points in the Euclidean plane and
$x \in X$, let $R_X(x)$ be the number of distinct distances from $x$ to the other points of
$X$. For $k \in \mathbb{N}$ let $\alpha_k$ be the infimum of the reals $c$ for which there is
$N$ such that for every $n \ge N$ some set $X$ of exactly $n$ points in the plane has at least
$k$ points $x$ with $R_X(x) < c\sqrt{n}$ (an empty set or a set unbounded below is given
infimum $0$). Then $\alpha_k \to \infty$ as $k \to \infty$.

S. Mathialagan's Theorem 3.6 states: "Consider a set $\mathcal{P}$ of $m$ points and a set
$\mathcal{Q}$ of $n$ points, with $2 \le m \le n^{1/3}$. Then there exists a point in $\mathcal{P}$
that determines $\Omega(\sqrt{mn})$ distances with the points in $\mathcal{Q}$." (numbering of
arXiv:1912.01883v1), and erdosproblems.com/652 states: "This immediately implies
$R(x_k)\gg (kn)^{1/2}$ for $2\leq k\leq n^{1/3}$."

As of 7 December 2026, the Lean statement `conjecture_holds` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- S. Mathialagan, On bipartite distinct distances in the plane, Electron. J. Combin. 28(4) (2021), P4.33, https://doi.org/10.37236/9687, Theorem 3.6 (numbering of arXiv:1912.01883v1, https://arxiv.org/abs/1912.01883v1); T. F. Bloom, Erdős Problems, Problem #652, https://www.erdosproblems.com/652 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 12233–12237, informal status "proved", last update 2026-01-17).
