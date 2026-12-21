# Existence of the growth limit of a nonnegative bilinear system is undecidable

For bilinear systems with nonnegative coefficients and a nonnegative starting vector, no algorithm decides whether the $n$-th root of the largest entry converges; with a strictly positive vector it always converges.

**Theorem.** In the nonnegative setting, it is undecidable whether, for a [bilinear system](../../bilinear-systems-and-their-growth-rate/system.md) $(*,s)$ with nonnegative coefficients and a nonnegative starting vector, the limit $\lim_{n\to\infty}\sqrt[n]{g(n)}$ exists. Here $g(n)$ is the [largest attainable coordinate](../../bilinear-systems-and-their-growth-rate/largest-entry.md) among the bracketings of $n$ copies of $s$. The page assumes rational inputs.

When $s$ is strictly positive, [the limit always exists](bilinear-systems-growth-rate.md). This answers a question of Rosenfeld.

## Depends on

- [System](../../bilinear-systems-and-their-growth-rate/system.md)
- [Coefficient](coefficient.md)
- [Is Nonnegative](../../bilinear-systems-and-their-growth-rate/is-nonnegative.md)
- [Root Entry](../../bilinear-systems-and-their-growth-rate/root-entry.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

A good expansion links pages for the two results that the source's proof of Theorem 3 uses: the undecidability of "checking if $\lambda \le 1$ for the nonnegative setting" (Theorem 1 of the source, Rosenfeld's theorem), and Proposition 1, which constructs from a bilinear system $(*, s)$ a system $(*, s')$ "so that for every $m \ge 1$ we have $g'(2m+1) = 0$ and $g'(2m) = g(m)$".

## Sources

- Vuong Bui, "Growth of bilinear maps III: Decidability", *Theoretical Computer Science* 1056, 2025, article 115515, doi:[10.1016/j.tcs.2025.115515](https://doi.org/10.1016/j.tcs.2025.115515); read in arXiv:2201.09850v3 ([arXiv](https://arxiv.org/abs/2201.09850v3)), whose numbering is used: Theorem 3 and its proof (Section 4), Proposition 1, and Theorem 1 (Rosenfeld's theorem with the source's proof).
