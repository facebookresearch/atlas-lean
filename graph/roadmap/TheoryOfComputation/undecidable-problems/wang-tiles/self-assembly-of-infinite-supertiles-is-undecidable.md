# Self-assembly of infinite supertiles is undecidable

No algorithm decides whether a finite set of Wang tiles self-assembles an infinite supertile, a structure grown from one tile by adding tiles one at a time, each sticking to a tile placed before; nor whether it self-assembles infinitely many finite supertiles that are not translates of each other.

**Supertiles.** A *tile* is a quadruple $t=(t_N,t_E,t_S,t_W)$ of glues from a finite set, and a *tile system* $T$ is a finite set of tiles, which cannot be rotated (see [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)). The directions $N,E,S,W$ are the maps $N(x,y)=(x,y+1)$, $E(x,y)=(x+1,y)$, $S(x,y)=(x,y-1)$ and $W(x,y)=(x-1,y)$ of $\mathbb Z^2$, and two positions are *adjacent* if one is the image of the other under a direction; a tile $t$ *sticks* on the north to $t'$ if $t_N=t'_S$, on the east if $t_E=t'_W$, on the south if $t_S=t'_N$, and on the west if $t_W=t'_E$.

- A *shape* (Definition 5.1) is a map $f:I\to\mathbb Z^2$ on a set $I$ of consecutive natural numbers with $0\in I$ such that for every $i\in I$ with $i>0$ there is $j\in I$ with $j<i$ and $f(i)$, $f(j)$ adjacent. Its *size* is the cardinality of its range, however many times a position is visited.
- A *$T$-supertile* (Definition 5.2) is a pair $(f,g)$ of a shape $f$ and a map $g:\mathrm{range}(f)\to T$ such that for every $i\in I$ with $i>0$ there are $j\in I$ with $j<i$ and a direction $D$ with $f(j)=D(f(i))$ such that $g(f(i))$ sticks on side $D$ to $g(f(j))$. Its size is the size of $f$, and it is *finite* or *infinite* according as its size is finite or infinite; the source uses these two words for supertiles without a separate definition.
- Two $T$-supertiles $(f,g)$ and $(f',g')$ are *equivalent* if there are $i,j\in\mathbb Z$ such that, for all $(x,y)\in\mathbb Z^2$, $(x,y)\in\mathrm{range}(f)$ if and only if $(x+i,y+j)\in\mathrm{range}(f')$, and $g(x,y)=g'(x+i,y+j)$ for all $(x,y)\in\mathrm{range}(f)$: one is a translate of the other.

**Theorem (Adleman, Kari, Kari, Reishus and Sosík).** The following sets of tile systems are undecidable (Theorem 5.1):

- $S_1=\{T : \text{there exists an infinite } T\text{-supertile}\}$;
- $S_2=\{T : \text{there exist infinitely many pairwise nonequivalent finite } T\text{-supertiles}\}$.

## Remarks

The source's claims beyond the statement above. "It is easily shown that sets $S_1$ and $S_2$ are identical to the set $\{T \mid T \text{ is a tile system and there exists an infinite } T\text{-ribbon}\}$." (proof of Theorem 5.1, p. 2378). Infinite ribbons are defined in [The infinite ribbon problem is undecidable](the-infinite-ribbon-problem-is-undecidable.md).

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The infinite ribbon problem is undecidable](the-infinite-ribbon-problem-is-undecidable.md)

## Sources

- Leonard Adleman, Jarkko Kari, Lila Kari, Dustin Reishus and Petr Sosík, "The undecidability of the infinite ribbon problem: implications for computing by self-assembly", *SIAM Journal on Computing* 38(6), pp. 2356–2381, 2009, doi:[10.1137/080723971](https://doi.org/10.1137/080723971); read in the authors' copy at <https://cs.uwaterloo.ca/~lila/pdfs/The%20Undecidability%20of%20the%20Infinite%20Ribbon%20Problem%20Implications%20for%20Computing%20by%20Self-Assembly.pdf>, which carries the journal pagination: the notation of Section 2 (p. 2359), and Definitions 5.1 and 5.2 with Theorem 5.1 and its proof (p. 2378).
