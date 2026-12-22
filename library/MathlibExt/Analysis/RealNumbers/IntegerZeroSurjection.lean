/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# A continuous real surjection undetected by integer samples

The function $x\sin(\pi x)$ is even and vanishes at the integers. Between successive
half-integers its values cross ever larger positive and negative levels. The intermediate
value theorem therefore gives the whole real line as its image on every right half-line.
-/

public section

open Set Bornology

namespace Real

private noncomputable abbrev wave (x : ℝ) := x * sin (x * π)

private lemma pos_peak (n : ℕ) : wave (2 * n + 1 / 2) = 2 * n + 1 / 2 := by
  rw [wave, show (2 * (n : ℝ) + 1 / 2) * π = π / 2 + n * (2 * π) by ring,
    sin_add_nat_mul_two_pi, sin_pi_div_two, mul_one]

private lemma neg_peak (n : ℕ) : wave (2 * n + 3 / 2) = -(2 * n + 3 / 2) := by
  rw [wave, show (2 * (n : ℝ) + 3 / 2) * π = (π / 2 + π) + n * (2 * π) by ring,
    sin_add_nat_mul_two_pi, sin_add_pi, sin_pi_div_two, mul_neg_one]

/-- **Every right half-line contains a preimage of each real level of the oscillation.**
For every $A\in\mathbb R$, the image of $[A,\infty)$ under $x\mapsto x\sin(\pi x)$
is the whole real line.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.3, Exercises 3.3.13 and 3.3.15(b), p. 137, https://www.jirka.org/ra/. The choice of this
function and its surjectivity even on each right half-line are derived here. -/
theorem image_mul_sin_pi_Ici (A : ℝ) : (fun x : ℝ ↦ x * sin (x * π)) '' Ici A = univ := by
  change wave '' Ici A = univ
  apply eq_univ_iff_forall.mpr
  intro y
  obtain ⟨n, hn⟩ := exists_nat_gt (max A |y|)
  have hA := (le_max_left A |y|).trans_lt hn
  obtain ⟨hl, hu⟩ := abs_lt.mp ((le_max_right A |y|).trans_lt hn)
  have hc : Continuous wave := by unfold wave; fun_prop
  have hy : y ∈ Icc (wave (2 * n + 3 / 2)) (wave (2 * n + 1 / 2)) := by
    rw [neg_peak, pos_peak]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc'
    (by linarith : 2 * (n : ℝ) + 1 / 2 ≤ 2 * n + 3 / 2) hc.continuousOn hy
  exact ⟨x, show A ≤ x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n], hxy⟩

/-- **Bounded integer samples do not bound a continuous real function.**
There exists a continuous function $f:\mathbb R\to\mathbb R$ whose values on the
integers form a bounded set although its full range is unbounded.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.3, Exercise 3.3.13, p. 137, https://www.jirka.org/ra/. The counterexample is derived here. -/
theorem exists_continuous_bounded_int_samples_unbounded_range :
    ∃ f : ℝ → ℝ, Continuous f ∧ IsBounded (range (fun k : ℤ ↦ f k)) ∧ ¬ IsBounded (range f) := by
  refine ⟨wave, by unfold wave; fun_prop, ?_, ?_⟩
  · have hz (k : ℤ) : wave k = 0 := by simp [wave, sin_int_mul_pi]
    simp only [hz, range_const]
    exact isBounded_singleton
  · intro hb
    obtain ⟨M, hM⟩ := hb.bddAbove
    have hmem : M + 1 ∈ wave '' Ici 0 := by rw [image_mul_sin_pi_Ici]; exact mem_univ _
    obtain ⟨x, _, hx⟩ := hmem
    linarith [hM (mem_range_self x)]

/-- **A continuous surjection with no opposite signs at symmetric arguments.**
There exists a continuous $f:\mathbb R\to\mathbb R$ with range $\mathbb R$ such that
$f(x)f(-x)\ge0$ for every real $x$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.3, Exercise 3.3.15(b), p. 137, https://www.jirka.org/ra/. The witness is derived here. -/
theorem exists_continuous_surjection_nonneg_mul_reflection :
    ∃ f : ℝ → ℝ, Continuous f ∧ range f = univ ∧ ∀ x, 0 ≤ f x * f (-x) := by
  refine ⟨wave, by unfold wave; fun_prop, eq_univ_iff_forall.mpr fun y ↦ ?_, fun x ↦ ?_⟩
  · have hmem : y ∈ wave '' Ici 0 := by rw [image_mul_sin_pi_Ici]; exact mem_univ _
    obtain ⟨x, _, hx⟩ := hmem
    exact ⟨x, hx⟩
  · have he : wave (-x) = wave x := by simp [wave, neg_mul]
    rw [he]
    exact mul_self_nonneg _

end Real
