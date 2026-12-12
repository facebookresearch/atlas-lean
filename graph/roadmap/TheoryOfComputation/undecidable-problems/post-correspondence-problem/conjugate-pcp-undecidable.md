# The conjugate Post correspondence problem is undecidable

No algorithm decides, for finite alphabets $A$ and $B$ and input morphisms $h,g:A^*\to B^*$, whether some nonempty word has conjugate images. The problem remains undecidable when $B$ is fixed to the eight-symbol alphabet `{a, b, d, e, f, #, $, £}`.

The published reduction lets the domain alphabet $A$ vary and includes one domain letter for each rewriting rule of the simulated system. Thus it establishes no fixed bound on $|A|$, equivalently on the number of pairs in the domino presentation; that parameter is unbounded.

## Depends on

- [The conjugate Post correspondence problem](conjugate-pcp-definition.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Blank-tape halting reduces to a phase-deterministic circular derivation](conjugate-pcp-phase-circular-undecidable.md)
- [The special circular word problem reduces to the conjugate PCP](conjugate-pcp-circular-reduction.md)

## Sources

- O. Finkel, V. Halava, T. Harju and E. Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO – Theoretical Informatics and Applications* 57 (2023), article 7, doi:10.1051/ita/2023008: Theorem 4.5 on p. 9, from Lemma 4.1 and Lemmas 4.3–4.4; the fixed eight-symbol target alphabet is displayed in the morphism construction on p. 6 of the published version.
