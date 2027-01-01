# Evasiveness conjecture for monotone graph properties

The Aanderaa–Karp–Rosenberg evasiveness conjecture asserts that every nontrivial monotone property of $n$-vertex graphs has deterministic query complexity exactly $\binom{n}{2}$. Does every such property force some input on which a decision tree reads every potential edge?

Fix an integer $n \ge 2$ and let $N = \binom{n}{2}$. Index the coordinates of $x \in \{0,1\}^N$ by the unordered pairs $\{i,j\}$ of distinct elements of $[n] = \{1, \dots, n\}$, and read $x$ as the simple graph $G_x$ on vertex set $[n]$ whose edges are the pairs $\{i,j\}$ with $x_{\{i,j\}} = 1$. A function $f : \{0,1\}^N \to \{0,1\}$ is a *graph property* on $n$ vertices if $f(x) = f(x^{\sigma})$ for every permutation $\sigma$ of $[n]$, where $x^{\sigma}_{\{i,j\}} = x_{\{\sigma(i),\sigma(j)\}}$; it is *monotone* if $x \le y$ coordinatewise implies $f(x) \le f(y)$; and it is *nontrivial* if it is not constant. Let $D(f)$ be the least depth of a deterministic decision tree over the $N$ variables that computes $f$.

**Conjecture (Aanderaa–Karp–Rosenberg).** For every $n \ge 2$ and every nontrivial monotone graph property $f$ on $n$ vertices,

$$
D(f) = \binom{n}{2}.
$$

Since querying all $N$ variables always suffices, $D(f) \le N$, so the conjecture is the lower bound $D(f) \ge N$. Boundary cases: a nontrivial monotone property has $f = 0$ on the empty graph and $f = 1$ on the complete graph; $n = 1$ is excluded because then $N = 0$ and every $f$ is constant. A monotone decreasing property $g$ is covered by applying the conjecture to $x \mapsto g(\bar{x})$, which has the same decision-tree depth.

## Depends on

- [Decision-tree depth and degree of a Boolean function](../query-and-communication-measures/decision-tree-depth-and-degree-of-a-boolean.md)

## Proof depends on

None.

## What would settle it

A proof that every nontrivial monotone graph property on $n$ vertices is evasive, for every $n \ge 2$, settles it positively; the topological method of Kahn, Saks and Sturtevant does this when $n$ is a prime power, so a proof must handle the remaining values of $n$. An explicit $n$ together with a nontrivial monotone graph property on $n$ vertices and a decision tree of depth less than $\binom{n}{2}$ computing it refutes it.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Rivest and Vuillemin proved $D(f) = \Omega(n^2)$ for every nontrivial monotone graph property. Aaronson, Ben-David, Kothari, Rao and Tal record the best general lower bound $D(f) \ge (1/3 - o(1))n^2$, due to Scheidweiler and Triesch, and record that the conjecture holds when the number of vertices is a prime power (Kahn, Saks and Sturtevant) and for the bipartite analogue (Yao). The same paper proves the quantum analogue $Q(f) = \Omega(n)$, which is optimal.

## Sources

- J. Kahn, M. Saks and D. Sturtevant, "A topological approach to evasiveness", *Combinatorica* 4 (1984).
- R. L. Rivest and J. Vuillemin, "On recognizing graph properties from adjacency matrices", *Theoretical Computer Science* 3 (1976).
- S. Aaronson, S. Ben-David, R. Kothari, S. Rao and A. Tal, "Degree vs. approximate degree and quantum implications of Huang's sensitivity theorem", STOC 2021; [arXiv:2010.12629](https://arxiv.org/abs/2010.12629), which states the evasiveness conjecture as open.
