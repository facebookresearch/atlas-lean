# The finite-local-complexity problem is $\Sigma^0_1$-hard

**Lemma.** The finite-local-complexity problem for purely geometric subshifts is $\Sigma^0_1$-hard under computable
many-one reductions. More precisely, from a Turing machine $M$ one can effectively construct a finite polygon shapeset
$\mathcal S_M$ whose purely geometric subshift is nonempty and has finite local complexity if and only if $M$ halts on
the empty tape.

The construction geometrizes Robinson tiles modified by Gurevich and Koryakov. If $M$ halts, the smallest hierarchical
square witnessing the halting computation forces a periodic tiling. If $M$ does not halt, there are tilings made from two
independent half-planes of Robinson structure separated by a border along which either half-plane can slide continuously;
the resulting shear line prevents finite local complexity.

The source presents each polygon by the list of its vertices but does not specify how the coordinates in those lists are
encoded.

## Depends on

- [The finite-local-complexity decision problem for polygon tilings](finite-local-complexity-decision-problem.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [Polygon tilings have finite local complexity exactly when they have no shear line](polygon-tilings-have-flc-iff-no-shear-line.md)

## Expansion

This page becomes ready once:

- A page states the effective Robinson–Gurevich–Koryakov construction that takes a Turing machine $M$ to a nonempty purely geometric polygonal tiling space with finite local complexity exactly when $M$ halts on the empty tape (proof prerequisite; not yet stated).

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: Lemma 24 and its proof, with the numbering of that version.
- Yu. Sh. Gurevich and I. O. Koryakov, "Remarks on Berger's paper on the domino problem", *Siberian Mathematical Journal*, 1972, doi:10.1007/BF00971620; used through the construction and attribution in Lemma 24 of the source above.
