/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RelativeSzemeredi
import Mathlib.Tactic

/-!
# Four corners of the middle progression face

In a cyclic group of order `N > 0` the middle linear form is a difference. In the doubled
face, fixing one coordinate as origin leaves a common shift and two independent starting
points. For a real weight the resulting average is its autocorrelation energy divided by `N³`.
-/

open Finset
open scoped BigOperators
open MathlibExt.Combinatorics.Additive
open RelativeSimplexCounting RelativeSzemeredi DenseModel

namespace MathlibExt.NumberTheory.PrimeClosure

variable {N : ℕ} [NeZero N]

/-- Weighted autocorrelation at a cyclic shift modulo `N > 0`. -/
@[expose] public noncomputable def corr (g : ZMod N → ℝ) (d : ZMod N) : ℝ :=
  ∑ x, g x * g (x + d)

private abbrev Cube (N : ℕ) := Fin 3 → Bool → ZMod N

private noncomputable def corners (x : Cube N) :=
  (x 1, x 2 false, x 2 false - x 2 true, x 0 false - x 2 false, x 0 true - x 2 false)

private theorem corners_bijective : Function.Bijective (corners (N := N)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp; ring⟩
  intro x y he
  simp only [corners, Prod.mk.injEq] at he
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := he
  rw [h₂] at h₃ h₄ h₅
  funext i j
  fin_cases i
  · cases j
    · exact sub_left_inj.mp h₄
    · exact sub_left_inj.mp h₅
  · exact congrFun h₁ j
  · cases j
    · exact h₂
    · exact sub_right_inj.mp h₃

omit [NeZero N] in
private theorem four_values (g : ZMod N → ℝ) (x : Cube N) :
    (∏ ω : Fin 2 → Bool, apHypergraph (m := 1) g 1
      (fun i => x ((1 : Fin 3).succAbove i) (ω i))) =
    let z := corners x
    let d := z.2.2.1
    let u := z.2.2.2.1
    let v := z.2.2.2.2
    g u * g (u + d) * (g v * g (v + d)) := by
  rw [← Equiv.prod_comp (finTwoArrowEquiv Bool).symm]
  simp [Fintype.prod_prod_type, apHypergraph, apLinearForm,
    Fin.sum_univ_two, Fin.succAbove, corners]
  norm_num
  ring_nf

private theorem corner_mean (g : ZMod N → ℝ) :
    (𝔼 x : Cube N, ∏ ω : Fin 2 → Bool, apHypergraph (m := 1) g 1
      (fun i => x ((1 : Fin 3).succAbove i) (ω i))) =
      (∑ d, corr g d ^ 2) / (N : ℝ) ^ 3 := by
  let e := Equiv.ofBijective _ (corners_bijective (N := N))
  rw [Fintype.expect_equiv e _ (fun z =>
    let d := z.2.2.1
    let u := z.2.2.2.1
    let v := z.2.2.2.2
    g u * g (u + d) * (g v * g (v + d))) (four_values g)]
  rw [Fintype.expect_eq_sum_div_card]
  have h (d : ZMod N) :
      ∑ u, ∑ v, g u * g (u + d) * (g v * g (v + d)) = corr g d ^ 2 := by
    simp only [corr, sq, sum_mul, mul_sum]
    rw [sum_comm]
  simp only [Fintype.sum_prod_type, h, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, ZMod.card, Nat.cast_mul, Nat.cast_pow]
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  field_simp

/-- In any positive cyclic modulus, a nonnegative weight bounded by a
majorant satisfying the parameter-one arithmetic linear forms condition
with error at most one has energy at most `2 N³`. -/
public theorem energy_bound {η : ℝ} (he : η ≤ 1)
    {ν g : ZMod N → ℝ} (h : IsArithLinearFormsPseudorandom (m := 1) ν η)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ ν x) :
    ∑ d, corr g d ^ 2 ≤ 2 * (N : ℝ) ^ 3 := by
  have ht := (abs_le.mp (h.2 (fun j _ => decide (j = 1)))).2
  have hm (x : Cube N) : (∏ j : Fin 3, ∏ ω : Fin 2 → Bool, if decide (j = 1) then
      apHypergraph (m := 1) ν j (fun i => x (j.succAbove i) (ω i)) else 1) =
      ∏ ω : Fin 2 → Bool, apHypergraph (m := 1) ν 1
        (fun i => x ((1 : Fin 3).succAbove i) (ω i)) := by
    rw [Fintype.prod_eq_single 1 (by intro j hj; simp [hj])]
    simp
  simp_rw [hm] at ht
  rw [corner_mean] at ht
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h₁ : (∑ d, corr ν d ^ 2) / (N : ℝ) ^ 3 ≤ 2 := by linarith
  refine le_trans (sum_le_sum fun d _ => ?_) ((div_le_iff₀ (by positivity)).mp h₁)
  exact pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (hg x).1 (hg _).1)
    (sum_le_sum fun x _ => mul_le_mul (hg x).2 (hg _).2 (hg _).1
      ((hg x).1.trans (hg x).2)) _

end MathlibExt.NumberTheory.PrimeClosure
