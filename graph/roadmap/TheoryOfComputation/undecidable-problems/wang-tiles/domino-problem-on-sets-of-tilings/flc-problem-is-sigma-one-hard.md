# The finite-local-complexity problem is $\Sigma^0_1$-hard

**Lemma (intended rational-coordinate form).** The finite-local-complexity problem for purely geometric subshifts is $\Sigma^0_1$-hard under computable
many-one reductions. More precisely, from a Turing machine $M$ one can effectively construct a finite polygon shapeset
$\mathcal S_M$ with rational vertices whose purely geometric subshift is nonempty for every $M$, and has finite local
complexity if and only if $M$ halts on the empty tape.

The rational-vertex clause is the input convention of [the decision-problem page](finite-local-complexity-decision-problem.md), not a clause stated in Lemma 24. The source gives polygonal realizations in Figures 13–15 but no vertex coordinates, so its reduction has not yet been shown to stay inside this rational input class.

The construction geometrizes Robinson tiles modified by Gurevich and Koryakov. If $M$ halts, the source says that the only tilings consist of copies of the smallest hierarchical square witnessing the computation, repeated periodically; hence every tiling is periodic and at each bounded size only finitely many patches occur up to translation. If $M$ does not halt, there are tilings made from two independent half-planes of Robinson structure separated by a border along which either half-plane can slide continuously; the resulting shear line prevents finite local complexity.

## Depends on

- [The finite-local-complexity decision problem for polygon tilings](finite-local-complexity-decision-problem.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every recognizable predicate many-one reduces to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Expansion

This page becomes ready once:

- A source or explicit formal construction gives rational coordinates for the polygonal Robinson–Gurevich–Koryakov tiles in Lemma 24, thereby placing its effective reduction inside the rational-coordinate input class (statement and proof prerequisite; not yet established).

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: Lemma 24 and its proof, with the numbering of that version.
- Yu. Sh. Gurevich and I. O. Koryakov, "Remarks on Berger's paper on the domino problem", *Siberian Mathematical Journal*, 1972, doi:10.1007/BF00971620; used through the construction and attribution in Lemma 24 of the source above.
