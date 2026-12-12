# Blank-tape nonhalting reduces to Wang tileability

Fix primitive recursive encodings of deterministic single-tape Turing machines and finite Wang tile sets. The
predicate that a machine does not halt from its all-blank initial configuration is many-one reducible to the
predicate that a finite Wang tile set admits a valid tiling of the plane. Concretely, a multi-stack machine computes
from an encoding of a machine $M$ an encoding of a tile set $T_M$ such that $T_M$ admits a valid plane tiling if and
only if $M$ does not halt from the blank tape.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Halting on an input](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Remarks

Durand, Romashchenko and Shen write that, to reduce a halting instance $M$ to the domino problem, one adds to the
program embedded in their variable-zoom construction "the parallel computation of $M$ on the empty tape; if it
terminates, this destroys the tiling." Their macro-tile simulation uses computation zones whose available running
time grows with the level.

## Sources

- B. Durand, A. Romashchenko and A. Shen, "Fixed-point tile sets and their applications", *Journal of Computer and
  System Sciences* 78(3):731–764, 2012, doi:10.1016/j.jcss.2011.11.001; openly readable full text
  [arXiv:0910.2415v7](https://arxiv.org/pdf/0910.2415v7), read 2026-12-12: Sections 2.1–2.3, pp. 5–9, for the
  effective macro-tile simulation, and Section 5, pp. 14–15, for the variable-zoom reduction from blank-tape
  halting to the domino problem.
