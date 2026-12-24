# A uniform traversal bound characterizes resynchronizability

Let $T_1,T_2$ be two-way nondeterministic transducers with common finite input and output alphabets, on nonempty
inputs. Then $T_1\preceq T_2$ if and only if there is an integer $k\ge 0$ with the following property:
for **every** origin graph $\sigma'=(u,v,o')$ of $T_1$ there is an origin graph $\sigma=(u,v,o)$ of $T_2$
with the same input and output for which $(\sigma,\sigma')$ has $k$-traversal.

Thus $k$ is chosen before the graph of $T_1$, and the old origins in the traversal test are those of $T_2$.
On the containment side one bounded regular resynchronizer must work for the whole pair of transducers.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Traversal of input positions by old origins](origin-traversal.md)

## Proof depends on

- [A source bound for the traversal resynchronizer](traversal-source-bound.md)
- [Realizing all pairs with a given traversal bound](realizing-bounded-traversal.md)
- [Limited traversal is equivalent to boundedness](limited-traversal-and-boundedness.md)

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §3.3, Definition 7, p. 58:6, and §4.2, Theorem 17, p. 58:9.
