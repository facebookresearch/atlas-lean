# Infinite directed zippers are undecidable

No algorithm decides whether a finite set of Wang tiles, each carrying an arrow to one of its four neighbors, admits an infinite directed zipper: a non-self-crossing path of tiles, indexed by all integers, that follows the arrows and in which any two tiles at adjacent positions match along their common edge.

**Directed zippers.** A *tile* is a quadruple $t=(t_N,t_E,t_S,t_W)$ of glues from a finite set, and a *tile system* $T$ is a finite set of tiles, which cannot be rotated (see [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)). The directions $N,E,S,W$ are the maps $N(x,y)=(x,y+1)$, $E(x,y)=(x+1,y)$, $S(x,y)=(x,y-1)$ and $W(x,y)=(x-1,y)$ of $\mathbb Z^2$; a tile $t$ *sticks* on the north to $t'$ if $t_N=t'_S$, on the east if $t_E=t'_W$, on the south if $t_S=t'_N$, and on the west if $t_W=t'_E$. A *directed tile system* $(T,d)$ is a tile system $T$ with a map $d:T\to\{N,E,S,W\}$, an arrow painted on each tile. A *path* is a map $P:I\to\mathbb Z^2$ on a set $I$ of consecutive integers such that $P(i)$ and $P(i+1)$ are adjacent for all $i,i+1\in I$. A *$(T,d)$-directed zipper* is a pair $(P,r)$ of a one-to-one path $P$ and a map $r:\mathrm{range}(P)\to T$ such that

- each tile points to its successor: $P(i+1)=d\big(r(P(i))\big)\big(P(i)\big)$ for all $i,i+1\in I$, and
- all tiles at adjacent positions match, consecutive on the path or not: for all positions $u,v$ on $P$ and every direction $D$ with $v=D(u)$, the tile $r(u)$ sticks on side $D$ to $r(v)$.

It is *infinite* if $I=\mathbb Z$ (§2 of the source).

**Theorem (Adleman, Kari, Kari, Reishus and Sosík).** The set of directed tile systems $(T,d)$ for which there exists an infinite $(T,d)$-directed zipper is undecidable (Theorem 4.1).

Forgetting the arrows, a directed zipper is a ribbon in the sense of [The infinite ribbon problem is undecidable](the-infinite-ribbon-problem-is-undecidable.md) in which non-consecutive tiles at adjacent positions must match as well.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A directed tile system with the strong plane-filling property](directed-tile-system-with-the-strong-plane-filling-property.md)
- [The tiling problem is undecidable](the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](exists-valid-iff-squares.md)

## Sources

- Leonard Adleman, Jarkko Kari, Lila Kari, Dustin Reishus and Petr Sosík, "The undecidability of the infinite ribbon problem: implications for computing by self-assembly", *SIAM Journal on Computing* 38(6), pp. 2356–2381, 2009, doi:[10.1137/080723971](https://doi.org/10.1137/080723971); read in the authors' copy at <https://cs.uwaterloo.ca/~lila/pdfs/The%20Undecidability%20of%20the%20Infinite%20Ribbon%20Problem%20Implications%20for%20Computing%20by%20Self-Assembly.pdf>, which carries the journal pagination: the notation and definitions of Section 2 (pp. 2359–2360) and Theorem 4.1 with its proof (pp. 2373–2374).
