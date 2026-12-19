/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.WalkEntropyExtraction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# A lazy two-vertex extractor with exact contraction

One of four labels crosses and three stay. The zero-sum eigenvalue is one half, not zero.
Starting from a point mass, the first two steps reduce total variation from $1/2$ to $1/4$
and then $1/8$. Uniform input needs no steps and stays uniform.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace WalkEntropyExtractionTest

open MathlibExt.Combinatorics MathlibExt.InformationTheory.WalkEntropyExtraction
open MathlibExt.Probability.MarkovMixing Finset
open scoped BigOperators

/-- **A four-label lazy walk on two vertices.** Label zero switches the bit and the other
three labels leave it fixed. The reverse label is unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Theorem 6.22, pp. 183–184; The theorem uses powered expanders; the two-vertex rotation
map with one flip label and three holding labels is a test example here. -/
@[expose] def lazyGraph : RotationMap Bool (Fin 4) where
  rot z := (if z.2 = 0 then !z.1 else z.1, z.2)
  rot_rot := by rintro ⟨x,i⟩; by_cases h : i = 0 <;> simp [h]

private lemma step (f : Bool → ℝ) (b : Bool) : lazyGraph.normalizedWalk f b =
    (f (!b) + 3*f b)/4 := by
  simp [RotationMap.normalizedWalk, lazyGraph, Fin.sum_univ_succ]; ring

/-- **Actual spectral bound, nonzero residual error, and stationarity.** The labeled lazy
walk on two vertices has normalized spectral bound $1/2$. Its endpoint law from the false
vertex has TV $1/2,1/4,1/8$ at times zero, one and two, respectively. For every number of
steps, the uniform input yields the uniform output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Theorem 6.22 and remark, pp. 183–184; For the local lazy-walk example, the spectral
parameter, TV at times 0, 1, 2, and stationarity are checked here. -/
theorem lazy_mixes : let p := fun b : Bool ↦ if b then (0:ℝ) else 1
    let D := fun t ↦ tvDist (output lazyGraph t p) (fun _ ↦ 1/2)
    lazyGraph.IsNDLambdaGraph (1/2) ∧ D 0 = 1/2 ∧ D 1 = 1/4 ∧ D 2 = 1/8 ∧
      ∀ t, output lazyGraph t (fun _ ↦ 1/2) = fun _ ↦ 1/2 := by
  intro p D
  refine ⟨(lazyGraph.isWalkBound_iff_isNDLambdaGraph _).mp ⟨by norm_num, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro f hf
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool] at hf ⊢
    have he : f true = -f false := by linarith
    simp [step, he]; ring_nf; rfl
  · norm_num [D, output_eq, tvDist_eq_sum_abs_sub_div_two, Fintype.sum_bool, p]
  · norm_num [D, output_eq, tvDist_eq_sum_abs_sub_div_two, Fintype.sum_bool, step, p]
  · norm_num [D, output_eq, Function.iterate_succ_apply', tvDist_eq_sum_abs_sub_div_two,
      Fintype.sum_bool, step, p]
  · intro t; rw [output_eq]; exact Function.iterate_fixed (lazyGraph.normalizedWalk_const _) t

-- The endpoint, read from the power graph, follows the labels in order.
example {V L : Type*} (G : RotationMap V L) (x : V) (s : Fin 2 → L) :
    endpoint G 2 x s = (G.rot ((G.rot (x, s 0)).1, s 1)).1 := rfl

end WalkEntropyExtractionTest
