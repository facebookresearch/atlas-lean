# Optimal exponent in the polynomial grid minor theorem

Let $g(k)$ be the least $t$ such that every graph of treewidth at least $t$ contains the $k \times k$ grid as a minor. The known bounds $c\,k^2\log k \le g(k) = O(k^9 \operatorname{polylog} k)$ leave the polynomial exponent open: what is $\limsup_{k \to \infty} \log g(k) / \log k$?

For $k \ge 2$ let $G_{k,k}$ be the $k \times k$ grid graph and let $\operatorname{tw}(G)$ be the treewidth of a finite simple graph $G$. Let

$$
g(k) = \min\{t \in \mathbb{N} : \text{every finite graph } G \text{ with } \operatorname{tw}(G) \ge t \text{ has } G_{k,k} \text{ as a minor}\},
$$

which is finite by the Robertson–Seymour grid theorem.

**Known bounds.** There are constants $c > 0$ and $C, a$ such that for all $k \ge 2$,

$$
c\, k^2 \log k \le g(k) \le C\, k^9 (\log k)^{a}.
$$

**Open question.** Determine

$$
\alpha^{*} = \limsup_{k \to \infty} \frac{\log g(k)}{\log k} \in [2, 9],
$$

and more precisely the order of growth of $g(k)$; in particular decide whether $g(k) = O(k^{2 + \varepsilon})$ for every $\varepsilon > 0$.

## Depends on

- [Grid theorem (Robertson–Seymour)](../../tree-width/exists-grid-minor-of-not-has-treewidth-a.md)
- [Tree-width at most $k$](../../tree-width/has-treewidth-at-most.md)
- [Graph minor relation](../is-minor.md)

## Proof depends on

- [Polynomial Excluded Grid Theorem (Chekuri–Chuzhoy and Chuzhoy–Tan)](../../../../TheoryOfComputation/fine-grained-complexity/parameterized-treewidth-and-kernelization/chekuri-chuzhoy-polynomial-grid-minor-theorem.md)

## What would settle it

Upper and lower bounds on $g(k)$ with the same exponent determine $\alpha^{*}$. Lowering the upper bound to $O(k^{2+\varepsilon})$ for every $\varepsilon > 0$ shows $\alpha^{*} = 2$, while a family of graphs of treewidth $k^{2+\delta}$ with no $k \times k$ grid minor, for a fixed $\delta > 0$, shows $\alpha^{*} \ge 2 + \delta$.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Robertson, Seymour and Thomas showed $g(k) = \Omega(k^2 \log k)$ using graphs of large girth. Chekuri and Chuzhoy proved the first polynomial upper bound, and Chuzhoy and Tan improved it to $O(k^9 \operatorname{polylog} k)$.

## Sources

- N. Robertson, P. Seymour and R. Thomas, "Quickly excluding a planar graph", *Journal of Combinatorial Theory, Series B* 62 (1994), 323–348, https://doi.org/10.1006/jctb.1994.1073.
- C. Chekuri and J. Chuzhoy, "Polynomial bounds for the grid-minor theorem", *Journal of the ACM* 63 (2016), https://doi.org/10.1145/2820609.
- J. Chuzhoy and Z. Tan, "Towards tight(er) bounds for the excluded grid theorem", *Journal of Combinatorial Theory, Series B* 146 (2021), 219–265, https://doi.org/10.1016/j.jctb.2020.09.010.
