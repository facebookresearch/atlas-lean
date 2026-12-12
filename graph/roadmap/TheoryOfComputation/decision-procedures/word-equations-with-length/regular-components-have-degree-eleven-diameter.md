# Reachable regular Nielsen components have $O(|E|^{11})$ diameter

Let $E$ be a regular word equation and set

$$
m=
\max\{\operatorname{diam}(G^{\Rightarrow}_{[E']}):E\Rightarrow_{NT}^*E'\}.
$$

Then

$$
m\in O(|E|^{11}),
$$

with a constant independent of $E$. Every reachable $E'$ is regular and has $|E'|\le |E|$. If one side of $E'$ is empty, its length-preserving component is a single vertex of diameter zero. Otherwise the component either reduces to a basic component with at most one linear factor of path expansion, or is the exceptional one-variable directed cycle of length less than $|E'|$; all three cases give the asserted bound.

## Depends on

- [Nielsen transformations of quadratic word equations](nielsen-transformations.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)

## Proof depends on

- [Basic Nielsen components have $O(|E|^{10})$ diameter](basic-components-have-degree-ten-diameter.md)
- [Regular Nielsen components reduce to basic equations](regular-nielsen-components-reduce-to-basic-equations.md)

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68 (2024), 662–739, <https://doi.org/10.1007/s00224-021-10058-5>, proof of Theorem 8.11, final paragraph (the bound $m\in O(|E|^{11})$).
