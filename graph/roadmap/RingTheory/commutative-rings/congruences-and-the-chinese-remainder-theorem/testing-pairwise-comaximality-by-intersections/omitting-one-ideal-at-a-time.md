# Omitting one ideal at a time

Let $(I_i)_{i\in T}$ be ideals of a commutative semiring $R$ indexed by a nonempty finite set $T$. They are pairwise comaximal, meaning $I_i+I_j=R$ whenever $i\ne j$, exactly when the sum over $i\in T$ of the intersections $\bigcap_{j\in T,\,j\ne i}I_j$ is $R$. An empty intersection is the whole semiring.

## Sources

Source: Mathlib, [`Ideal.iSup_iInf_eq_top_iff_pairwise`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Coprime/Ideal.lean#L38 "Ideal.iSup_iInf_eq_top_iff_pairwise").
