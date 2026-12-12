# A directed tile system with the strong plane-filling property

There is a finite set of Wang tiles, each carrying an arrow to one of its four neighbors, that admits an infinite directed zipper, and in which every infinite directed zipper covers arbitrarily large squares.

**Strong plane-filling property.** A *tile* is a quadruple $t=(t_N,t_E,t_S,t_W)$ of glues from a finite set, and a *tile system* $T$ is a finite set of tiles, which cannot be rotated (see [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)). The directions $N,E,S,W$ are the maps $N(x,y)=(x,y+1)$, $E(x,y)=(x+1,y)$, $S(x,y)=(x,y-1)$ and $W(x,y)=(x-1,y)$ of $\mathbb Z^2$; a tile $t$ *sticks* on the north to $t'$ if $t_N=t'_S$, on the east if $t_E=t'_W$, on the south if $t_S=t'_N$, and on the west if $t_W=t'_E$. A *directed tile system* $(T,d)$ is a tile system $T$ with a map $d:T\to\{N,E,S,W\}$, an arrow painted on each tile. A *path* is a map $P:I\to\mathbb Z^2$ on a set $I$ of consecutive integers such that $P(i)$ and $P(i+1)$ are adjacent for all $i,i+1\in I$. A *$(T,d)$-directed zipper* is a pair $(P,r)$ of a one-to-one path $P$ and a map $r:\mathrm{range}(P)\to T$ such that

- each tile points to its successor: $P(i+1)=d\big(r(P(i))\big)\big(P(i)\big)$ for all $i,i+1\in I$, and
- all tiles at adjacent positions match, consecutive on the path or not: for all positions $u,v$ on $P$ and every direction $D$ with $v=D(u)$, the tile $r(u)$ sticks on side $D$ to $r(v)$.

It is *infinite* if $I=\mathbb Z$. A directed tile system $(T,d)$ has the *strong plane-filling property* (Definition 2.1) if

1. there exists an infinite $(T,d)$-directed zipper, and
2. every infinite $(T,d)$-directed zipper $(P,r)$ covers arbitrarily large squares: for every natural number $n$ there is $(x,y)\in\mathbb Z^2$ such that $(x+i,y+j)$ lies on $P$ for all $i,j\in\{0,1,\dots,n\}$.

**Theorem (Adleman, Kari, Kari, Reishus and Sosík).** There exists a directed tile system with the strong plane-filling property (Theorem 3.1).

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)

## Expansion

Section 3 of the source builds the tile system in three layers. It starts from the microtile system of J. Kari (Definition 3.4), directed tiles obtained from Robinson's aperiodic tiles, which force a path to fill squares along a Hilbert curve as long as the tiling is valid around each tile the path visits (compare [The tile set SNAKES and its plane-filling property](the-tile-set-snakes.md)); the two properties of its squares that the construction needs, Lemmas 3.1 and 3.2, are taken from Kari's paper without proof. Minitiles (Definitions 3.6 and 3.8) and the macrotile system $(T_0,d_0)$ of Definition 3.9, whose tiles encode $3\times3$ blocks of minitiles in their glues, follow; Lemma 3.6, proved by induction on $n$, shows that the microtiles underlying a directed zipper of macrotiles that extends $4^n$ positions before and after a tile contain one of Kari's $(2^{n+1}-1)$-squares around that tile, and Theorem 3.1 follows. A good expansion links pages for Kari's microtile system with Lemmas 3.1 and 3.2, with their source, and for Lemma 3.6.

## Sources

- Leonard Adleman, Jarkko Kari, Lila Kari, Dustin Reishus and Petr Sosík, "The undecidability of the infinite ribbon problem: implications for computing by self-assembly", *SIAM Journal on Computing* 38(6), pp. 2356–2381, 2009, doi:[10.1137/080723971](https://doi.org/10.1137/080723971); read in the authors' copy at <https://cs.uwaterloo.ca/~lila/pdfs/The%20Undecidability%20of%20the%20Infinite%20Ribbon%20Problem%20Implications%20for%20Computing%20by%20Self-Assembly.pdf>, which carries the journal pagination: the notation and definitions of Section 2 with Definition 2.1 (pp. 2359–2360), and Section 3 with Theorem 3.1 (pp. 2360–2373).
- J. Kari, "Reversibility and surjectivity problems of cellular automata", *Journal of Computer and System Sciences* 48 (1994), pp. 149–182, the source the first paper cites for the microtile system and for Lemmas 3.1 and 3.2.
