/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.ReciprocalDifferences
public import MathlibExt.NumberTheory.SquarefreeBinomial.DiscreteFirstDerivative
public import MathlibExt.NumberTheory.SquarefreeBinomial.Correlations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform cancellation for reciprocal phases

Measure a form of degree `d` and mass `m` on `[Y,2Y]` by the scale `G = m/Y^d`.
Below `Y/R` the first differences are small and monotone. Above `Y/R` we use
`R^8` translates spaced by `R^4`. The new scales then stay above `R`, but
the exponent in the upper bound `G ≤ R^B` drops by one. This gives uniform
cancellation on every subinterval, with the saving halved in the exponent
at each differencing step.
-/

public section

open Finset Filter Real
open scoped FourierTransform ComplexConjugate

namespace MathlibExt.NumberTheory.SquarefreeBinomial

private noncomputable def stepConst (d : ℕ) : ℝ := (d + 4 : ℝ) ^ (d + 1)

private lemma small_scale {d a b : ℕ} {Y m R : ℝ} {f : ℝ → ℝ}
    (hd : 1 ≤ (d : ℝ)) (hr : 2 * d ≤ R) (hy : 1 ≤ Y)
    (p : ReciprocalForm (d * Y) d m f) (hm : R * Y ^ d ≤ m) (hg : R * m ≤ Y ^ (d + 1))
    (ha : Y ≤ a) (hb : (b : ℝ) ≤ 2 * Y + 1) (hab : a ≤ b) :
    ‖∑ i ∈ Ico a b, (𝐞 (f i) : ℂ)‖ ≤ stepConst d * Y / R := by
  have hy' : 0 < Y := by linarith
  have hr' : 0 < R := by linarith
  let L := R / ((d + 4 : ℝ) ^ (d + 1) * Y)
  have ht := p.difference (h := 1) zero_le_one le_rfl
  have hs (i : ℕ) (hi : i ∈ Icc a b) :
      L ≤ f i - f (i + 1 : ℕ) ∧ f i - f (i + 1 : ℕ) ≤ 1 / 2 := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi
    have hi₁ := ha.trans (Nat.cast_le.mpr h₁)
    have hi₂ := (Nat.cast_le.mpr h₂).trans hb
    have hu : (i : ℝ) + (d * Y + 1) ≤ (d + 4 : ℝ) * Y := by linarith
    obtain ⟨hl, hh⟩ := ht.bounds hy' hi₁ hu
    simp only [mul_one] at hl hh
    push_cast
    constructor
    · refine le_trans ?_ hl
      rw [mul_pow, pow_succ Y]
      unfold L
      field_simp
      exact hm.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ R * Y ^ d).trans hm) hd)
    · refine hh.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hmp : 0 ≤ m := (by positivity : 0 ≤ R * Y ^ d).trans hm
      linarith [mul_le_mul_of_nonneg_right hr hmp]
  have h := first_difference_bound hab (fun i => f i) (L := L)
    (by unfold L; positivity) hs (by
      intro i hi
      have hi' := hy'.trans_le (ha.trans (Nat.cast_le.mpr (mem_Ico.mp hi).1))
      push_cast
      exact (ht.decreasing hi' (le_add_of_nonneg_right zero_le_one)).2)
  exact h.trans (le_of_eq (by unfold stepConst L; field_simp))

private lemma large_scale {d B : ℕ} {Y m R h : ℝ}
    (hd : 1 ≤ (d : ℝ)) (hd' : (d : ℝ) ≤ R) (hr : 1 ≤ R)
    (hy : R ^ 30 ≤ Y) (hg : Y ^ (d + 1) ≤ R * m) (hm : m ≤ R ^ (B + 1) * Y ^ d)
    (hl : R ^ 4 ≤ h) (hu : h ≤ R ^ 12) :
    R * Y ^ (d + 1) ≤ d * h * m ∧ d * h * m ≤ R ^ B * Y ^ (d + 1) := by
  have hY := (one_le_pow₀ hr).trans hy
  have hY' : 0 < Y := by linarith
  have hR : 0 < R := by linarith
  have hM : 0 ≤ m := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ Y ^ (d + 1)).trans hg) hR
  have hH : 0 ≤ h := (by positivity : 0 ≤ R ^ 4).trans hl
  constructor
  · calc
      _ ≤ R * (R * m) := by gcongr
      _ = R ^ 2 * m := by ring
      _ ≤ h * m := by gcongr; exact (pow_le_pow_right₀ hr (by decide : 2 ≤ 4)).trans hl
      _ ≤ d * h * m := by gcongr; exact le_mul_of_one_le_left hH hd
  · calc
      _ ≤ R * R ^ 12 * (R ^ (B + 1) * Y ^ d) := by gcongr
      _ = R ^ B * (Y ^ d * R ^ 14) := by rw [pow_succ R B]; ring
      _ ≤ R ^ B * (Y ^ d * Y) := by
        gcongr
        exact (pow_le_pow_right₀ hr (by decide : 14 ≤ 30)).trans hy
      _ = _ := by rw [pow_succ]

private lemma shift_correlation (a b i j : ℕ) (hij : i ≤ j) (f : ℝ → ℝ) :
    ∑ t ∈ Ico a b, (𝐞 (f (t + i : ℕ)) : ℂ) * conj (𝐞 (f (t + j : ℕ)) : ℂ) =
      ∑ t ∈ Ico (a + i) (b + i), (𝐞 (f t - f ((t : ℝ) + (j - i : ℕ))) : ℂ) := by
  rw [← sum_Ico_add']
  refine sum_congr rfl fun t _ => ?_
  rw [← Nat.cast_add, add_assoc, Nat.add_sub_of_le hij, AddChar.map_sub_eq_div, div_eq_mul_inv,
    Circle.coe_mul, Circle.coe_inv_eq_conj]

/-- For any natural exponent bound `B` and degree `d ≥ 1` there is a constant
`C ≥ 1` such that for all sufficiently large natural `R` the following holds.
Take `Q ≥ 1` with `Q^(2^B) ≤ R`, and `Y ≥ R^30`. A positive reciprocal form
of degree `d`, shifts at most `dY` and mass between `R Y^d` and `R^B Y^d`
has exponential sum of norm at most `C Y / Q` on each integer interval
`[a,b)` with `Y ≤ a` and `b ≤ 2Y + 1`. -/
theorem reciprocal_form_bound (B d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ (Q Y m : ℝ) (f : ℝ → ℝ) (a b : ℕ),
      1 ≤ Q → Q ^ (2 ^ B : ℕ) ≤ R → (R : ℝ) ^ 30 ≤ Y →
      ReciprocalForm (d * Y) d m f → R * Y ^ d ≤ m → m ≤ (R : ℝ) ^ B * Y ^ d →
      Y ≤ a → (b : ℝ) ≤ 2 * Y + 1 →
      ‖∑ i ∈ Ico a b, (𝐞 (f i) : ℂ)‖ ≤ C * Y / Q := by
  induction B generalizing d with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with R hr
    intro Q Y m f a b _ _ hy _ hl hu
    have hr' : 1 < (R : ℝ) := by exact_mod_cast hr
    have hY : 0 < Y := (by positivity : 0 < (R : ℝ) ^ 30).trans_le hy
    rw [pow_zero, one_mul] at hu
    exact (not_lt_of_ge (hl.trans hu) (lt_mul_of_one_lt_left (by positivity) hr')).elim
  | succ B ih =>
    obtain ⟨C, hC, hI⟩ := ih (d + 1) (by omega)
    have hst : 0 ≤ stepConst d := by unfold stepConst; positivity
    refine ⟨C + 4 + stepConst d, by linarith, ?_⟩
    filter_upwards [hI, eventually_ge_atTop (2 * d)] with R ihR hR
    intro Q Y m f a b hq hQ hy p hl hu ha hb
    have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have hr : 2 * (d : ℝ) ≤ R := by exact_mod_cast hR
    have hr₁ : 1 ≤ (R : ℝ) := by linarith
    have hy₁ : 1 ≤ Y := (one_le_pow₀ hr₁).trans hy
    have hY : 0 < Y := by linarith
    have hq' : 0 < Q := by linarith
    have hqr : Q ≤ R := (le_self_pow₀ hq (by positivity : (2 : ℕ) ^ (B + 1) ≠ 0)).trans hQ
    by_cases hab : a ≤ b
    · by_cases hg : R * m ≤ Y ^ (d + 1)
      · refine (small_scale hd₁ hr hy₁ p hl hg ha hb hab).trans ?_
        gcongr
        linarith
      have hc : 0 ≤ C := by linarith
      have hsh : ((b - a : ℕ) : ℝ) ≤ 2 * Y := by rw [Nat.cast_sub hab]; linarith
      have hq₂ : Q ^ 2 ≤ ((R ^ 8 : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        exact (pow_le_pow_left₀ hq'.le hqr 2).trans (pow_le_pow_right₀ hr₁ (by decide))
      have hk : ((R ^ 8 * R ^ 4 : ℕ) : ℝ) ≤ Y / Q := by
        rw [le_div_iff₀ hq', Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← pow_add]
        refine (mul_le_mul_of_nonneg_left hqr (by positivity : 0 ≤ (R : ℝ) ^ (8 + 4))).trans ?_
        rw [← pow_succ]
        exact (pow_le_pow_right₀ hr₁ (by decide)).trans hy
      refine le_trans (spaced_difference_bound a b (R ^ 8) (R ^ 4) (fun i => 𝐞 (f i))
        (by simp) hc hq' hsh hq₂ hk ?_) (by gcongr ?_ * _ / _; exact le_add_of_nonneg_right hst)
      intro i hi j hj hij
      by_cases hk' : R ^ 8 * R ^ 4 ≤ b
      · let u := i * R ^ 4
        let v := j * R ^ 4
        have huv : u ≤ v := Nat.mul_le_mul_right _ hij.le
        have hv : v ≤ R ^ 8 * R ^ 4 := Nat.mul_le_mul_right _ hj.le
        have hh₁ : (R : ℝ) ^ 4 ≤ ((v - u : ℕ) : ℝ) := by
          rw [← Nat.cast_pow, Nat.cast_le]
          exact Nat.le_sub_of_add_le (by
            rw [add_comm]
            simpa [u, v, Nat.succ_mul] using Nat.mul_le_mul_right (R ^ 4) hij)
        have hh₂ : ((v - u : ℕ) : ℝ) ≤ (R : ℝ) ^ 12 := by
          rw [← Nat.cast_pow, Nat.cast_le, show R ^ 12 = R ^ 8 * R ^ 4 by rw [← pow_add]]
          exact (Nat.sub_le _ _).trans hv
        have hstep : ((v - u : ℕ) : ℝ) ≤ Y :=
          hh₂.trans ((pow_le_pow_right₀ hr₁ (by decide : 12 ≤ 30)).trans hy)
        obtain ⟨hl', hu'⟩ := large_scale hd₁ (by linarith) hr₁ hy (le_of_not_ge hg) hu hh₁ hh₂
        rw [shift_correlation _ _ _ _ huv f]
        rw [pow_succ', pow_mul] at hQ
        apply ihR (Q ^ 2) Y _ _ _ _ (one_le_pow₀ hq) hQ hy
          (p.difference (Nat.cast_nonneg _) (by push_cast; linarith)) hl' hu'
        · exact ha.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
        · exact le_trans (Nat.cast_le.mpr (by omega)) hb
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hk'), Ico_eq_empty_of_le (Nat.zero_le _),
          sum_empty, norm_zero]
        positivity
    · rw [Ico_eq_empty_of_le (le_of_not_ge hab), sum_empty, norm_zero]
      positivity

end MathlibExt.NumberTheory.SquarefreeBinomial
