# Short distinguishing words for weighted orbit-finite automata

If two equivariant weighted orbit-finite automata over equality or ordered atoms differ, they differ on a word whose length is bounded in terms of state orbits and atom dimension, not the number of individual states.

Use a common orbit-finite input alphabet and field. Let $n$ be the number of orbits in the disjoint union of the state spaces and $k$ the largest size of a least support of a state (for a nonempty union). If the automata give different values to some word, there is a distinguishing word of length at most $2^{\mathrm{poly}(k)}n$. The word may be empty.

Take the disjoint union, negating the final weights in the second component. For a word $w$, its configuration vector sums prefix run weights at each state, without final weights; it has finite coefficient support. The spans of configurations of words of length at most $i$ form an increasing chain of equivariant subspaces. An equality at consecutive stages persists, by linearity of the transitions for every next letter. After stabilization every configuration is a linear combination of short ones. If their final evaluations were all zero, every word would have value zero in the difference automaton.

## Depends on

- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)
- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)

## Proof depends on

- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)
- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)
- [Finite length over ordered atoms](ordered-atom-orbit-finite-length.md)
- [Finite length over equality atoms](equality-atom-orbit-finite-length.md)

## Sources

- Mikołaj Bojańczyk, Joanna Fijalkow, Bartek Klin and Joshua Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §3, reduction to zeroness; §5, Lemma 5.1, using Theorem 4.8 and Corollary 4.9.
