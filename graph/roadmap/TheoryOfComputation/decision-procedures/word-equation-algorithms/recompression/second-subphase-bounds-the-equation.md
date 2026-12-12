# The second subphase keeps the equation small and the solution no larger

For suitable guesses in the second subphase of a phase of the recompression algorithm for context equations, the stored equation has size $O(nk)$ at the end of the phase and a nonempty solution of size at most $N$ survives, where $N$ is the size of a nonempty solution after the first subphase.

Let $\Sigma$ be a finite ranked signature with maximal arity $k \ge 1$ and a letter of each arity $0, \dots, k$, and consider a run of the [recompression algorithm](context-equation-recompression.md) on a [context equation](equation.md) of size $n$. There is a constant $c$, independent of the equation, of $\Sigma$ and of the run, such that, for appropriate guesses in the second subphase of every phase:

1. the equation at the end of the phase has size at most $c\, n k$;
2. if the equation $u = v$ after the first subphase has a [nonempty solution](is-nonempty.md) of size $N$, then the equation $u' = v'$ after the second subphase has a nonempty solution of size at most $N$.

## Depends on

- [Context equations](equation.md)
- [Nonempty solutions](is-nonempty.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)

## Proof depends on

- [The recompression algorithm keeps few first-order variables](variable-occurrences-are-bounded.md)
- [Solutions with at most one new letter of each arity](context-solution-simpler-equivalent.md)
- [Cutting prefixes and suffixes leaves no crossing chain](cutting-prefixes-uncrosses-chains.md)
- [Chain compression with no crossing chains is sound and complete](chain-compression-is-complete.md)
- [Popping makes a partition noncrossing](popping-uncrosses-partitions.md)
- [Pair compression of a noncrossing partition is sound and complete](partition-compression-is-complete.md)
- [General popping leaves no crossing father-leaf pair](general-popping-uncrosses-leaf-pairs.md)
- [Leaf compression with no crossing father-leaf pairs is sound and complete](leaf-compression-is-complete.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 18 and its proof (Section 6.1.2); the source writes the size bound as $O(nk)$ and the second claim for "a solution $S$ of size $N$" of the equation after the first subphase. The page follows the source's convention in Section 3.1, "we are interested only in non-empty solutions", and reads solution as nonempty solution throughout
