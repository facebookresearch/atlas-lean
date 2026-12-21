/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- **Tail comparison for a symmetrized real test about an arbitrary center.**
For real random quantities $X,Y$ with identical marginals, the probability of
$|X-Y|\ge t$ is at most twice the probability of $|X-a|\ge t/2$. The threshold $t$
and center $a$ are arbitrary real numbers. In particular the estimate applies to the
difference of independent draws from any real probability law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.12, p. 315, which asks for the factor-two tail comparison
after subtraction of an independent copy at any real threshold and center. The proof also gives
the same bound for an arbitrary coupling with identical marginals. -/
theorem symmetrized_test_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) (law : IdentDistrib X Y P P) (a t : ℝ) :
    P.real {ω | t ≤ |X ω-Y ω|} ≤ 2 * P.real {ω | t/2 ≤ |X ω-a|} := by
  let S := {x : ℝ | t/2≤|x-a|}
  have incl : {ω | t≤|X ω-Y ω|} ⊆ (X ⁻¹' S) ∪ (Y ⁻¹' S) := by
    intro ω h; by_contra notin
    have hx : |X ω-a|<t/2 := lt_of_not_ge (fun h => notin (Or.inl h))
    have hy : |Y ω-a|<t/2 := lt_of_not_ge (fun h => notin (Or.inr h))
    have d := abs_sub_le (X ω) a (Y ω); rw [abs_sub_comm a] at d
    change t≤|X ω-Y ω| at h; linarith
  have m : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have eq : P.real (X ⁻¹' S)=P.real (Y ⁻¹' S) := congrArg ENNReal.toReal (law.measure_mem_eq m)
  calc
    _ ≤ P.real ((X ⁻¹' S) ∪ (Y ⁻¹' S)) := measureReal_mono incl
    _ ≤ P.real (X ⁻¹' S)+P.real (Y ⁻¹' S) := measureReal_union_le _ _
    _ = _ := by rw [← eq,two_mul]; rfl

end MathlibExt.Complexity
