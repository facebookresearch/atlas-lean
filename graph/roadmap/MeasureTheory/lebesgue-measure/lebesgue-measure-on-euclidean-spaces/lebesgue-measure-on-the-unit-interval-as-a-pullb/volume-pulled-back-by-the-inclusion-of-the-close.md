# Volume pulled back by the inclusion of the closed unit interval

For the closed unit interval $I=[0,1]$ with its Borel sigma-algebra, the volume measure on $I$ is the pullback of real Lebesgue measure along the inclusion $I\hookrightarrow\mathbb R$.

Source: Mathlib, [`unitInterval.volume_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/UnitInterval.lean#L31 "unitInterval.volume_def").

## Remarks

The source's claims beyond the statement above.

For every subset $S\subseteq I$, measurable or not, its interval volume is the real-line Lebesgue measure of its image under the inclusion ([`unitInterval.volume_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/UnitInterval.lean#L43 "unitInterval.volume_apply")). The inclusion is a measurable embedding ([`unitInterval.measurableEmbedding_coe`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/UnitInterval.lean#L38 "unitInterval.measurableEmbedding_coe")). The interval has total mass one (probability-measure instance in the same pinned `UnitInterval.lean`, lines 33–36), and every singleton has mass zero (null-singleton instance, lines 49–50).
