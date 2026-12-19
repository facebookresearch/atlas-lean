/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.UniformFiberRounding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Two maps with the same optimal min-entropy but different collision and TV

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Lemma 6.8, p. 172, compares entropy measures. The finite optimization
example here is a diagnostic, not an example stated in that lemma. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.InformationTheory.UniformFiberRounding MathlibExt.Probability.MarkovMixing Finset

namespace UniformFiberRoundingTest

/-- **Rounding four inputs onto three outputs.** The residue map has fibers $(2,1,1)$, while
splitting the inputs in halves gives $(2,2,0)$. Both have largest fiber two. Only the former
attains the minimum distance $1/6$ and collision $3/8$; the latter gives $1/3$ and $1/2$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Lemma 6.8, p. 172, states monotonicity and support bounds; these
sharpness and nonuniqueness checks for three specific objectives are computed here. -/
theorem four_three :
    let f := fun x : Fin 4 ↦ if x.val < 2 then (0 : Fin 3) else 1
    let u := fun _ : Fin 3 ↦ (1/3 : ℝ)
    tvDist (mass (modulo 4 3)) u = 1/6 ∧ (∑ y, mass (modulo 4 3) y ^ 2) = 3/8 ∧
      tvDist (mass f) u = 1/3 ∧ (∑ y, mass f y ^ 2) = 1/2 ∧ minBits f = minBits (modulo 4 3) := by
  intro f u
  have H (y : Fin 3) : fiber f y = if y = 2 then 0 else 2 := by dsimp only [f]; decide +revert
  have hm := (modulo_fibers 4 3).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hv := (variation_min _).2.mpr hm; norm_num at hv; simpa only [u,one_div] using hv
  · have hc := (collision_min _).2.mpr hm; norm_num at hc; exact hc
  · norm_num [tvDist_eq_sum_abs_sub_div_two, mass, CSLibExt.Privacy.DifferentialPrivacy.histFreq, H, Fin.sum_univ_three, u]
  · norm_num [mass, CSLibExt.Privacy.DifferentialPrivacy.histFreq, H, Fin.sum_univ_three]
  · have he : univ.sup (fiber f) = univ.sup (fiber (modulo 4 3)) := by dsimp only [f]; decide
    simp only [minBits, he]

-- Even an injection leaves three forced zero atoms when two inputs must fill five outputs.
example : tvDist (mass (modulo 2 5)) (fun _ ↦ (5 : ℝ)⁻¹) = 3/5 ∧
    (∑ y, mass (modulo 2 5) y ^ 2) = 1/2 := by
  have h := (modulo_fibers 2 5).2
  have hv := (variation_min _).2.mpr h; have hc := (collision_min _).2.mpr h
  norm_num at hv hc; exact ⟨by simpa only [one_div] using hv, hc⟩

-- A divisible case: four inputs onto two outputs. The residue map is balanced and attains
-- distance zero, while a constant map is not balanced and stays at positive distance.
example : tvDist (mass (modulo 4 2)) (fun _ ↦ (2 : ℝ)⁻¹) = 0 ∧
    ¬Balanced (fun _ : Fin 4 ↦ (0 : Fin 2)) ∧
    0 < tvDist (mass (fun _ : Fin 4 ↦ (0 : Fin 2))) (fun _ ↦ (2 : ℝ)⁻¹) := by
  have hv := (variation_min (modulo 4 2)).2.mpr (modulo_fibers 4 2).2
  have nb : ¬Balanced (fun _ : Fin 4 ↦ (0 : Fin 2)) := by
    intro h; have := h 1; revert this; decide
  have lt := (variation_min (fun _ : Fin 4 ↦ (0 : Fin 2))).1.lt_of_ne
    (fun e ↦ nb ((variation_min _).2.mp e.symm))
  norm_num at hv lt
  exact ⟨by simpa only [one_div] using hv, nb, by simpa only [one_div] using lt⟩

-- Positive and negative uses of `exact_iff`.
example : ∃ f : Fin 6 → Fin 3, mass f = fun _ ↦ (3 : ℝ)⁻¹ := (exact_iff 6 3).mpr ⟨2, rfl⟩
example : ¬∃ f : Fin 4 → Fin 3, mass f = fun _ ↦ (3 : ℝ)⁻¹ :=
  fun h ↦ absurd ((exact_iff 4 3).mp h) (by decide)

-- Empty input: every residue fiber is empty and the map is balanced, but `3 ∣ 0` gives no
-- uniform image, since every mass is `0` by totalisation; hence `exact_iff` needs `N > 0`.
example : (∀ y : Fin 3, fiber (modulo 0 3) y = 0) ∧ Balanced (modulo 0 3) ∧
    ∀ f : Fin 0 → Fin 3, mass f ≠ fun _ ↦ (3 : ℝ)⁻¹ := by
  refine ⟨fun y ↦ by simpa using (modulo_fibers 0 3).1 y, (modulo_fibers 0 3).2, ?_⟩
  intro f h; have := congrFun h 0; norm_num [mass, CSLibExt.Privacy.DifferentialPrivacy.histFreq] at this

end UniformFiberRoundingTest
