# Legal toppling sequences topple no more than complete ones

For a [sandpile configuration on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md), if $a$ is a legal toppling sequence and $b$ is a complete toppling sequence for the same starting configuration, then every vertex $v$ occurs in $a$ at most as many times as in $b$: $N_a(v) \le N_b(v)$, where $N_a(v) = \#\{i : a_i = v\}$. In particular all legal complete toppling sequences have the same counts, the odometer $N$, and $N \le N_b$ for every complete sequence $b$.

## Depends on

- [Periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md)

## Proof depends on

None.

## Proof sketch

Assign each index $i$ of $a$ to the first unused index $j$ of $b$ with $b_j=a_i$, writing $\pi(i)=j$. Put $M=\max\{\pi(1),\ldots,\pi(i-1)\}$, with $\max\varnothing=0$. If an unused occurrence of $a_i$ exists through $M$, take the first. Otherwise the first $M$ terms of $b$ contain exactly as many topplings of $a_i$ as the first $i-1$ terms of $a$, and at least as many topplings of each neighbour. Thus after this prefix of $b$, the vertex $a_i$ has at least as many chips as just before its legal toppling in $a$. It is unstable, so completeness gives a later occurrence. This constructs the required injection.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); numbering of arXiv:1508.00161v2: Appendix A.1, Lemma 7 and its proof (stated there for any finite or countable graph; here on $\mathbb{Z}^3$), which proves Lemmas 1–2 of Section 1.
