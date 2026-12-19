# Characterization of impossibility domains

Let $m \ge 1$ and let $X \subseteq \{0, 1\}^m$
be a non-degenerate set of feasible evaluations of $m$ issues: for every issue $j$ and every
position $u \in \{0, 1\}$, some $x \in X$ has $x_j = u$. For a finite nonempty society $N$, an
aggregator is a map $f : X^N \to X$. It is independent of irrelevant alternatives if
$f(x)_j = f(y)_j$ for every issue $j$ and all profiles $x, y \in X^N$ with $x^i_j = y^i_j$ for
every $i \in N$; Paretian if $f(x) = z$ whenever $x^i = z$ for every $i \in N$; and dictatorial if
some $d \in N$ has $f(x) = x^d$ for every profile $x$. The set $X$ is an impossibility domain if
for every finite nonempty society $N$, every aggregator $f : X^N \to X$ that is independent of
irrelevant alternatives and Paretian is dictatorial.

A minimally infeasible partial evaluation is an assignment $x \in \{0, 1\}^K$ of positions to a
set $K$ of issues that no member of $X$ extends, while some member of $X$ extends its restriction to
every proper subset of $K$. The set $X$ is totally blocked if the directed graph $G_X$ on the $2m$
vertices $u_j$, for the positions $u \in \{0, 1\}$ and the issues $j$, with an arc
$u_k \to v_\ell$ when $k \ne \ell$ and some minimally infeasible partial evaluation $x$ has
$x_k = u$ and $x_\ell = 1 - v$, is strongly connected. An affine subspace of $\{0, 1\}^m$ is a set
$L + w = \{x + w : x \in L\}$ for a linear subspace $L$, a nonempty subset closed under
coordinatewise addition modulo $2$, and a vector $w$.

Then $X$ is an impossibility domain if and only if $X$ is totally blocked and is not an affine
subspace of $\{0, 1\}^m$.

## Sources

- E. Dokow and R. Holzman, "Aggregation of binary evaluations", Journal of Economic Theory 145(2) (2010), 495–511 (the published version), Theorem 2.2 (p. 501), with the definitions of Section 2 (pp. 498–500).
