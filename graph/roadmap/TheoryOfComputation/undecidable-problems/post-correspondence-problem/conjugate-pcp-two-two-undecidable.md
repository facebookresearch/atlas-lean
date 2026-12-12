# The (2,2)-permutational Post correspondence problem is undecidable

For the fixed parameters $(m,n)=(2,2)$, no algorithm decides whether two input morphisms $g,h:A^*\to B^*$ over finite alphabets have nonempty words $u,v\in A^+$ with $u\sim_2v$ and $g(u)\sim_2h(v)$.

The result holds with $B$ fixed to the eight-symbol alphabet `{a, b, d, e, f, #, $, £}`. The domain alphabet $A$ in the reduction is unbounded, so the result claims no fixed bound on the number of word pairs.

## Depends on

- [The permutational Post correspondence problem](conjugate-pcp-permutational-definition.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The (1,2)- and (2,2)-permutational PCP have the same solvable instances](conjugate-pcp-one-two-iff-two-two.md)
- [The conjugate Post correspondence problem is undecidable](conjugate-pcp-undecidable.md)

## Sources

- O. Finkel, V. Halava, T. Harju and E. Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO – Theoretical Informatics and Applications* 57 (2023), article 7, doi:10.1051/ita/2023008: Lemma 1.6 on pp. 3–4 together with Theorem 4.5 on p. 9; the alphabet restriction comes from the unchanged instance constructed in Section 4 on p. 6 of the published version.
