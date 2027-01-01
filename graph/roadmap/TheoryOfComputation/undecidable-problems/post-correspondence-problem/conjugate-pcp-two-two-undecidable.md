# The (2,2)-permutational Post correspondence problem is undecidable

For the fixed parameters $(m,n)=(2,2)$, no algorithm decides whether two input morphisms $g,h:A^*\to B^*$ over finite alphabets have nonempty words $u,v\in A^+$ with $u\sim_2v$ and $g(u)\sim_2h(v)$.

The permutational parameters are fixed, but both alphabets are finite and unbounded in the reduction. In particular, the domain alphabet $A$ is unbounded, so the result claims no fixed bound on the number of word pairs; it also claims no fixed bound on the target alphabet $B$.

## Depends on

- [The permutational Post correspondence problem](conjugate-pcp-permutational-definition.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The (1,2)- and (2,2)-permutational PCP have the same solvable instances](conjugate-pcp-one-two-iff-two-two.md)
- [The conjugate Post correspondence problem is undecidable](conjugate-pcp-undecidable.md)

## Sources

- O. Finkel, V. Halava, T. Harju and E. Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO – Theoretical Informatics and Applications* 57 (2023), article 7, doi:10.1051/ita/2023008: Lemma 1.6 on pp. 3–4 together with Theorem 4.5 on p. 9 of the published version. The equivalence preserves the instance, but no fixed alphabet-size restriction is claimed.
