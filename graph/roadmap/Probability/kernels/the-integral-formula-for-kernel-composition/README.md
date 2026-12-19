# The integral formula for kernel composition

For kernels $P:X\to Y$ and $Q:Y\to Z$ on measurable spaces, an input $x$ and a measurable set $C$ of outputs in $Z$, the composite has mass $\int_Y Q(y,C)\,P(x,dy)$ on $C$. The integral is the nonnegative extended integral.

## Idea

On a finite discrete intermediate space this is a sum over the possible intermediate states. Each term weights the second transition by how much mass the first sends to that state.

## Statements

- [Averaging a second transition over the first](averaging-a-second-transition-over-the-first.md) (`ProbabilityTheory.Kernel.comp_apply'`)

## In Mathlib

- [Composing with a deterministic output map gives a pushforward (`ProbabilityTheory.Kernel.deterministic_comp_eq_map`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/CompMap.lean#L37 "ProbabilityTheory.Kernel.deterministic_comp_eq_map").
- [Mass of a measure after a Markov transition (`MeasureTheory.Measure.comp_apply_univ`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/CompNotation.lean#L44 "MeasureTheory.Measure.comp_apply_univ").
- [Recovering a composite from the second marginal of a joint kernel (`ProbabilityTheory.Kernel.comp_eq_snd_compProd`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/KernelLemmas.lean#L36 "ProbabilityTheory.Kernel.comp_eq_snd_compProd").
- [Expressing a joint transition using copying and parallel composition (`ProbabilityTheory.Kernel.compProd_eq_parallelComp_comp_copy_comp`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/Lemmas.lean#L79 "ProbabilityTheory.Kernel.compProd_eq_parallelComp_comp_copy_comp").
- [Associativity when the initial input is a measure (`MeasureTheory.Measure.comp_assoc`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/MeasureComp.lean#L29 "MeasureTheory.Measure.comp_assoc").
