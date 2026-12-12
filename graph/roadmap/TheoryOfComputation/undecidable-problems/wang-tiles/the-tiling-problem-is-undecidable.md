# The tiling problem is undecidable

Encode a finite Wang tile set by a finite list of quadruples of natural-number colors $(t_N,t_E,t_S,t_W)$, with
duplicate entries ignored. The *tiling problem* asks whether the decoded tile set admits a valid tiling of the plane,
in the sense of [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md). This predicate is not decidable by a
multi-stack machine (Berger; a simplified proof is due to Robinson). It is co-recognizable: enumerate square sizes
and their finitely many tile assignments until finding a square with no valid tiling; by compactness, this halts
exactly for tile sets that do not tile the plane.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Co-recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Single-tape nonhalting reduces to Wang tileability](single-tape-nonhalting-reduces-to-wang-tileability.md)
- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../computability/decidable-and-recognizable-predicates/not.md)
- [Compactness criterion for Wang tilings](exists-valid-iff-squares.md)
- [Searching a computable list with a computable test is computable](../../computability/decidable-and-recognizable-predicates/computable-list-any.md)
- [Existential projection preserves recursive enumerability](../../computability/decidable-and-recognizable-predicates/exists.md)
- [Multi-stack co-recognizable predicates are exactly the co-r.e. predicates](../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable-iff-re-pred-not.md)

## Sources

- J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science* 334(1–3):3–33, 2005: Theorem 4 (Berger and Robinson) and the compactness remark before it in Section 2.8.
