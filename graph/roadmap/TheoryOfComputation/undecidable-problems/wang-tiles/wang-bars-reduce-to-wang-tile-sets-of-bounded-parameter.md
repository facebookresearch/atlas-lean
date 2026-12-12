# Wang bars reduce to Wang tile sets of parameter at most k − 1

Every set of $k$ Wang bars, for $k \ge 1$, can be effectively cut into a set of Wang tiles of color deficiency at most $k-1$ without changing whether it tiles the plane.

**Theorem.** Let $k \ge 1$ and let $B$ be a set of exactly $k$ [Wang bars](wang-bars-and-the-tiling-problem-for-k-wang-bars.md). One can compute a finite set $T$ of [Wang tiles](wang-tiles-and-valid-tilings.md) such that $B$ tiles the plane if and only if $T$ tiles the plane, and the [color deficiency](color-deficiency-of-a-wang-tile-set.md) of $T$ satisfies $\delta(T) \le k-1$.

## Depends on

- [Wang bars and the tiling problem for k Wang bars](wang-bars-and-the-tiling-problem-for-k-wang-bars.md)
- [Color deficiency of a Wang tile set](color-deficiency-of-a-wang-tile-set.md)

## Proof depends on

None.

## Expansion

Cut each bar of length $\ell$ at its $\ell-1$ internal unit edges and give every cut its own fresh matching color. These colors force the resulting unit Wang tiles to reassemble into the original bars, in order, so tileability is preserved in both directions. If the cuts total $p$ and the bars use $c \ge 1$ east-side colors, the construction has $k+p$ tiles and at least $c+p$ east-side colors. Hence its color deficiency is at most $(k+p)-(c+p)=k-c\le k-1$.

## Sources

- E. Jeandel and N. Rolin, "Fixed Parameter Undecidability for Wang Tilesets", in E. Formenti (ed.), *Proceedings AUTOMATA and JAC 2012*, Electronic Proceedings in Theoretical Computer Science 90, 2012, pp. 69–85, doi:[10.4204/EPTCS.90.6](https://doi.org/10.4204/EPTCS.90.6); Theorem 2.1 and its proof (pp. 73–74 in the proceedings; numbering of arXiv:1208.2769v1).
