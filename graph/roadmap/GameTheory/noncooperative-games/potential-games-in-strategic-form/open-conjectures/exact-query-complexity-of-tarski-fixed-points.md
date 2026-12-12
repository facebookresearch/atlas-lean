# Query complexity of Tarski fixed points in fixed dimension at least four

For fixed $d\ge4$, what is the deterministic query complexity $\mathrm{Tarski}(n,d)$ of finding a fixed point of a monotone map $f:[n]^d\to[n]^d$? Refereed bounds are $\Omega(\log^2n)$ and $O(\log^{\lceil(d+1)/2\rceil}n)$, while $\mathrm{Tarski}(n,d)=\Theta(\log^2n)$ holds for $d\in\{2,3\}$.

Order $[n]^d=\{1,\dots,n\}^d$ coordinatewise: $x\le y$ when $x_i\le y_i$ for every $i$. A map $f:[n]^d\to[n]^d$ is monotone if $x\le y$ implies $f(x)\le f(y)$; by Tarski's theorem every such map has a fixed point. An algorithm learns $f$ only through queries: a query at $x$ returns the whole vector $f(x)$, and computation between queries is free. $\mathrm{Tarski}(n,d)$ is the least $Q$ such that some deterministic algorithm finds a fixed point of every monotone $f$ on $[n]^d$ with at most $Q$ queries.

The question asks for the order of growth of $\mathrm{Tarski}(n,d)$ as $n\to\infty$ for each fixed $d\ge4$; in particular whether $\mathrm{Tarski}(n,d)=O(\log^2n)$ for every fixed $d$, or whether the exponent of $\log n$ must grow with $d$. For $d=1$ binary search gives $\Theta(\log n)$.

## What would settle it

An algorithm with $O(\log^2n)$ queries for every fixed $d$ settles it, given the $\Omega(\log^2n)$ lower bound. A lower bound $\Omega(\log^{g(d)}n)$ with $g(d)>2$, matched by an upper bound, settles a given dimension; any bound with $g$ unbounded shows that the exponent grows with $d$.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Etessami, Papadimitriou, Rubinstein and Yannakakis prove $\mathrm{Tarski}(n,d)=\Omega(\log^2n)$ for $d\ge2$, matching the $O(\log^2n)$ algorithm of Dang, Qi and Ye for $d=2$. Fearnley, Pálvölgyi and Savani give $O(\log^2n)$ for $d=3$ and $O(\log^{2\lceil d/3\rceil}n)$ in general, and Chen and Li improve the general bound to $O(\log^{\lceil(d+1)/2\rceil}n)$. Unrefereed 2026 preprints claim superpolynomial lower bounds in $\log n$ for growing $d$ and upper bounds $O(5^d(\log n)^{\lceil\log_2 d\rceil})$; this page does not rely on them.

## Depends on

None.

## Proof depends on

None.

## Sources

- Kousha Etessami, Christos Papadimitriou, Aviad Rubinstein and Mihalis Yannakakis, "Tarski's Theorem, Supermodular Games, and the Complexity of Equilibria", *ITCS 2020*, https://doi.org/10.4230/LIPIcs.ITCS.2020.18 (poses the complexity for higher dimensions as open).
- John Fearnley, Dömötör Pálvölgyi and Rahul Savani, "A Faster Algorithm for Finding Tarski Fixed Points", *ACM Transactions on Algorithms* 18(3) (2022), [https://livrepository.liverpool.ac.uk/3150185/](https://livrepository.liverpool.ac.uk/3150185/).
- Xi Chen and Yuhao Li, "Improved Upper Bounds for Finding Tarski Fixed Points", *EC 2022*.
