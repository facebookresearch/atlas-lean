# The first subphase shrinks a minimal nonempty solution by a quarter

For suitable guesses, the first subphase of a phase of the recompression algorithm for context equations turns an equation whose smallest nonempty solution has size $N$ into one with a nonempty solution of size at most $3N/4$.

Let $\Sigma$ be a finite ranked signature with maximal arity $k \ge 1$ and a letter of each arity $0, \dots, k$, and $u = v$ a [context equation](equation.md) over $\Sigma$, as in the [recompression algorithm](context-equation-recompression.md), with $|u| > 1$ or $|v| > 1$. Suppose that $u = v$ has a [nonempty solution](is-nonempty.md), and let $N$ be the least value of $|S(u)|$, counted in [nodes](term-size.md), over its nonempty solutions $S$. Then for appropriate guesses, the equation $u' = v'$ obtained from $u = v$ by the first subphase of a phase has a nonempty solution $S'$ with $|S'(u')| \le \tfrac{3}{4} N$.

## Depends on

- [Context equations](equation.md)
- [Nonempty solutions](is-nonempty.md)
- [Size of a ground term](term-size.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)

## Proof depends on

- [A round of compression shrinks a tree by a quarter](compression-round-shrinks-trees.md)
- [Solutions with at most one new letter of each arity](context-solution-simpler-equivalent.md)
- [Solutions need no unary letter outside the equation](context-solution-without-new-unary-letters.md)
- [Cutting prefixes and suffixes leaves no crossing chain](cutting-prefixes-uncrosses-chains.md)
- [Chain compression with no crossing chains is sound and complete](chain-compression-is-complete.md)
- [Popping makes a partition noncrossing](popping-uncrosses-partitions.md)
- [Pair compression of a noncrossing partition is sound and complete](partition-compression-is-complete.md)
- [General popping leaves no crossing father-leaf pair](general-popping-uncrosses-leaf-pairs.md)
- [Leaf compression with no crossing father-leaf pairs is sound and complete](leaf-compression-is-complete.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 16 (Section 6.1.1); the source states it for "the size-minimal solution" of the equation. The page follows the source's convention in Section 3.1, "we are interested only in non-empty solutions", and reads solution as nonempty solution throughout, in $N$ included; it adds the hypothesis that a side has size above one, which the uses of Lemmas 2, 7 and 13 in the proof need
