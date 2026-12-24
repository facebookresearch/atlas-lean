# Testing pairwise comaximality by intersections

Let $(I_i)_{i\in T}$ be ideals of a commutative semiring $R$ indexed by a nonempty finite set $T$. They are pairwise comaximal, meaning $I_i+I_j=R$ whenever $i\ne j$, exactly when the sum over $i\in T$ of the intersections $\bigcap_{j\in T,\,j\ne i}I_j$ is $R$. An empty intersection is the whole semiring.

## Idea

With three ideals the test uses three pairwise intersections. A decomposition of one as a sum of elements from them provides pieces which vanish modulo all but their respective ideals, the pattern needed to combine residue data.

## Statements

- [Omitting one ideal at a time (`Ideal.iSup_iInf_eq_top_iff_pairwise`)](omitting-one-ideal-at-a-time.md)
