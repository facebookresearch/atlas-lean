# The infinite ribbon problem is undecidable

No algorithm decides whether a finite set of Wang tiles admits an infinite ribbon, a non-self-crossing path of tiles in the plane, indexed by all integers, whose consecutive tiles match along their common edges.

**Ribbons.** A *tile* is a quadruple $t=(t_N,t_E,t_S,t_W)$ of glues from a finite set, and a *tile system* $T$ is a finite set of tiles, which cannot be rotated (see [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)); $t$ *sticks* on the north to $t'$ if $t_N=t'_S$, and similarly for the other sides. A *path* is a map $P:I\to\mathbb Z^2$ on a set $I$ of consecutive integers such that $P(i)$ and $P(i+1)$ are adjacent for all $i,i+1\in I$. A *$T$-ribbon* is a pair $(P,r)$ of a one-to-one path $P$ and a map $r:\mathrm{range}(P)\to T$ such that consecutive tiles match on their shared edge: if $P(i+1) = P(i) + (0, 1)$ then $r(P(i))_N = r(P(i+1))_S$, if $P(i+1) = P(i) + (1, 0)$ then $r(P(i))_E = r(P(i+1))_W$, and similarly for the other two directions (the source states this with its relation "abuts", §2); it is *infinite* if $I=\mathbb Z$, and *semi-infinite* if $I$ is infinite with a least or a greatest element (§2 of the source). Only consecutive tiles of the path have to match, not all adjacent ones.

**Theorem (Adleman, Kari, Kari, Reishus and Sosík).** The set of tile systems $T$ for which there exists an infinite $T$-ribbon is undecidable (Theorem 4.2).

In a ribbon no position is visited twice, while the infinite snakes of Etzion-Petruschka, Harel and Myers may cross themselves at sites carrying identical tiles; an infinite ribbon is an infinite snake that does not cross itself. For the consequence that self-assembly of an infinite supertile is undecidable, see [Self-assembly of infinite supertiles is undecidable](self-assembly-of-infinite-supertiles-is-undecidable.md).

## Remarks

The source's claims beyond the statement above. "Theorem 4.2 proves the undecidability of existence of an infinite ribbon. This settles the open problem [17], stating the following: 'Problem 4.1. Given a tiling system $T$, is there an infinite $T$-snake within the infinite grid $G = \mathbb Z \times \mathbb Z$?'" (p. 2377). "Given a tile system $T$, and a specific tile $t_0 \in T$, the problem of whether there exists an infinite $T$-snake that contains $t_0$ is proved undecidable in [17]" (pp. 2377–2378). "Theorem 4.2, by showing the undecidability of existence of infinite non-self-crossing snakes, proves Problem 4.1 undecidable." (p. 2378). Reference [17] of the source is Y. Etzion-Petruschka, D. Harel and D. Myers, "On the solvability of domino snake problems", *Theoretical Computer Science* 131 (1994), pp. 243–269.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Infinite directed zippers are undecidable](infinite-directed-zippers-are-undecidable.md)

## Sources

- Leonard Adleman, Jarkko Kari, Lila Kari, Dustin Reishus and Petr Sosík, "The undecidability of the infinite ribbon problem: implications for computing by self-assembly", *SIAM Journal on Computing* 38(6), pp. 2356–2381, 2009, doi:[10.1137/080723971](https://doi.org/10.1137/080723971); read in the authors' copy at <https://cs.uwaterloo.ca/~lila/pdfs/The%20Undecidability%20of%20the%20Infinite%20Ribbon%20Problem%20Implications%20for%20Computing%20by%20Self-Assembly.pdf>, which carries the journal pagination: the notation and definitions of Section 2 (pp. 2359–2360), Theorem 4.2 with its proof (pp. 2374–2377) and the discussion of the snake problem after it (pp. 2377–2378).
