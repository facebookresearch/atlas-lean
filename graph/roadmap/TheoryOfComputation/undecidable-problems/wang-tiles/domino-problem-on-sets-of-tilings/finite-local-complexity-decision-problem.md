# The finite-local-complexity decision problem for polygon tilings

The *finite-local-complexity problem for purely geometric subshifts* takes as input a finite shapeset $\mathcal S$ of
polygonal tiles whose vertices have rational coordinates and asks whether the set of all geometric $\mathcal S$-tilings
has finite local complexity. Each rational coordinate is encoded by a signed numerator and a positive denominator in
lowest terms.

The rational-coordinate restriction is the input convention of this page. Definition 21 of the source lists polygon vertices but does not specify a coordinate encoding. Its hardness construction gives polygonal realizations in Figures 13–15 but no vertex coordinates, so that construction has not yet been shown to stay inside this rational input class.

A shapeset that admits no tiling is a yes-instance: its purely geometric subshift is empty and therefore has finite local complexity vacuously.

## Depends on

- [Geometric tilings and the domino problem on a set of tilings](geometric-tilings-and-the-domino-problem-on-a-se.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: Definition 21 for the problem statement and Lemma 24 with Figures 13–15 for the polygonal hardness construction, which does not specify a coordinate encoding or vertex coordinates, with the numbering of that version.
