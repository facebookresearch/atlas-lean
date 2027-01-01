/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.VinogradovMeanValue.Decoupling
import MathlibExt.InformationTheory.GallagerExponent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed moments and weighted restriction

The two indices of a mixed moment are half the powers of the two sums. They are also
exactly the powers of the two square budgets in the estimates. Hölder interpolates these
indices, including the case when one vanishes. The weighted estimate pulls out the common
factor before summing the budgets, without charging for the number of classes.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace VinogradovMeanValue

variable {ι Ω : Type} [Fintype Ω] {f : ι → Ω → ℂ} {A B T : Finset ι}
  {a b r s i j k l : ℕ} {w U V X Y : ℝ}

/-- The mixed moment with powers `2 * a` and `2 * b` under uniform counting expectation. -/
@[expose] public def mix (a b : ℕ) (f : ι → Ω → ℂ) (A B : Finset ι) : ℝ :=
  𝔼 z, ‖total f A z‖ ^ (2 * a) * ‖total f B z‖ ^ (2 * b)

/-- Interchanging the two sets also interchanges the two powers. -/
public lemma mix_swap : mix a b f A B = mix b a f B A := by
  exact expect_congr rfl (fun _ _ ↦ mul_comm _ _)

/-- A mixed moment with only the first factor at the critical power is a pure moment. -/
public lemma mix_pure : mix (q k) 0 f A B = moment k f A := by
  simp only [mix, two_q, mul_zero, pow_zero, mul_one, moment]

private lemma combine (hx : 0 ≤ X) (hy : 0 ≤ Y) (hw : 0 < w) (hw' : w < 1)
    (ha : (r : ℝ) * w + i * (1 - w) = a) (hb : (s : ℝ) * w + j * (1 - w) = b) :
    (X ^ r * Y ^ s) ^ w * (X ^ i * Y ^ j) ^ (1 - w) = X ^ a * Y ^ b := by
  have aux {Z : ℝ} (hz : 0 ≤ Z) {d m n : ℕ}
      (hd : (m : ℝ) * w + n * (1 - w) = d) :
      (Z ^ m) ^ w * (Z ^ n) ^ (1 - w) = Z ^ d := by
    rw [← Real.rpow_natCast_mul hz, ← Real.rpow_natCast_mul hz,
      ← Real.rpow_add_of_nonneg hz (by positivity)
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hw'.le)), hd, Real.rpow_natCast]
  rw [Real.mul_rpow (pow_nonneg hx _) (pow_nonneg hy _),
    Real.mul_rpow (pow_nonneg hx _) (pow_nonneg hy _), mul_mul_mul_comm,
    aux hx ha, aux hy hb]

private lemma average_holder {F G : Ω → ℝ} (hF : ∀ z, 0 ≤ F z) (hG : ∀ z, 0 ≤ G z)
    (hw : 0 < w) (hw' : w < 1) :
    (𝔼 z, F z ^ w * G z ^ (1 - w)) ≤ (𝔼 z, F z) ^ w * (𝔼 z, G z) ^ (1 - w) := by
  have hs := MathlibExt.InformationTheory.GallagerExponent.sum_rpow_mul_rpow_le univ
    (fun z _ ↦ hF z) (fun z _ ↦ hG z) hw hw'
  simp only [expect_eq_sum_div_card]
  rw [Real.div_rpow (sum_nonneg fun z _ ↦ hF z) (by positivity),
    Real.div_rpow (sum_nonneg fun z _ ↦ hG z) (by positivity), div_mul_div_comm,
    ← Real.rpow_add_of_nonneg (by positivity) hw.le (sub_nonneg.mpr hw'.le),
    add_sub_cancel, Real.rpow_one]
  exact div_le_div_of_nonneg_right hs (by positivity)

/-- Interpolate two mixed bounds with common nonnegative budget factors `X,Y` and
nonnegative constants `U,V`. The real weight `0 < w < 1` must interpolate each index. -/
public lemma mix_interpolate (hx : 0 ≤ X) (hy : 0 ≤ Y) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hw : 0 < w) (hw' : w < 1)
    (ha : (r : ℝ) * w + i * (1 - w) = a) (hb : (s : ℝ) * w + j * (1 - w) = b)
    (h₁ : mix r s f A B ≤ U * (X ^ r * Y ^ s)) (h₂ : mix i j f A B ≤ V * (X ^ i * Y ^ j)) :
    mix a b f A B ≤ U ^ w * V ^ (1 - w) * (X ^ a * Y ^ b) := by
  let F (m n : ℕ) (z : Ω) := ‖total f A z‖ ^ (2 * m) * ‖total f B z‖ ^ (2 * n)
  have hn (m n : ℕ) (z : Ω) : 0 ≤ F m n z := by unfold F; positivity
  have he (z : Ω) : F r s z ^ w * F i j z ^ (1 - w) = F a b z := by
    simp only [F, pow_mul]
    exact combine (sq_nonneg _) (sq_nonneg _) hw hw' ha hb
  have h := average_holder (hn r s) (hn i j) hw hw'
  simp only [he] at h
  refine h.trans ((mul_le_mul (Real.rpow_le_rpow (expect_nonneg fun z _ ↦ hn r s z) h₁ hw.le)
    (Real.rpow_le_rpow (expect_nonneg fun z _ ↦ hn i j z) h₂ (sub_nonneg.mpr hw'.le))
    (Real.rpow_nonneg (expect_nonneg fun z _ ↦ hn i j z) _)
    (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow hu (by positivity), Real.mul_rpow hv (by positivity),
    mul_mul_mul_comm, combine hx hy hw hw' ha hb]

variable {p n h e : ℕ} [Fact p.Prime] {t : ι → ℤ} {c d : ℤ}

private def weight (l b : ℕ) (x : ℝ) : ℂ := ↑(x ^ (((2 * b : ℕ) : ℝ) / P l))

private lemma weighted_moment (hl : 1 ≤ l) :
    moment l (weighted f B (weight l b)) A = mix (q l) b f A B := by
  have hp : 0 < P l := Nat.mul_pos hl (Nat.succ_pos l)
  refine expect_congr rfl fun z _ ↦ ?_
  have he : total (weighted f B (weight l b)) A z =
      weight l b ‖total f B z‖ * total f A z := by simp only [total, weighted, mul_sum]
  rw [he, norm_mul, mul_pow, mul_comm, two_q, weight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul_natCast (norm_nonneg _), div_mul_cancel₀ _ (by positivity : (P l : ℝ) ≠ 0),
    Real.rpow_natCast]

private lemma sum_squares (hl : 1 ≤ l) (hk : 1 ≤ k) (hhn : h ≤ n) (hU : 0 ≤ U)
    (H : ∀ x, mix (q l) b f (cap p h t A x) B ≤ U * budget p k n t f (cap p h t A x) ^ q l) :
    (∑ x, square l (weighted f B (weight l b)) (cap p h t A x)) ^ q l ≤
      U * budget p k n t f A ^ q l := by
  let R := U ^ (q l : ℝ)⁻¹
  have hr : 0 ≤ R := Real.rpow_nonneg hU _
  have he : R ^ q l = U := Real.rpow_inv_natCast_pow hU (q_pos hl).ne'
  have h (x : ZMod (p ^ h)) : square l (weighted f B (weight l b)) (cap p _ t A x) ≤
      R * budget p k n t f (cap p _ t A x) := by
    apply le_of_pow_le_pow_left₀ (q_pos hl).ne' (mul_nonneg hr budget_nonneg)
    rw [square_pow hl, weighted_moment hl, mul_pow, he]
    exact H x
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ square_nonneg)
    (sum_le_sum fun x _ ↦ h x) (q l)).trans_eq ?_
  rw [← mul_sum, sum_budget hk hhn, mul_pow, he]

variable [Nonempty Ω]

/-- In a degree-`k` system on a finite nonempty sample space, let `A,B` be subsets of the
indices, `1 ≤ l ≤ k < p` with `p` prime. Suppose `A` lies in
one first digit `c` and `B` in a depth-`e` class centered at `d`, with `c ≠ d` modulo `p`.
At `e = 0` this does not restrict the labels of `B`. For `1 ≤ h ≤ n`
with `l * h ≤ (k - l + 1) * e` or `h = 1`, combine a common nonnegative bound `U` for the
children, after factoring off their budget to power `q l`, using a degree-`l` bound at depth
`h - 1` with constant `C₀ ≥ 1` and exponent `v`. The additional factor in the bound for
`A` is `C₀ * p ^ (P l * v * (h - 1))`, for any second half-power `b`. -/
public theorem mixed_split {v C₀ : ℝ} (hl : 1 ≤ l) (hlk : l ≤ k) (hp : k < p)
    (hT : System p k n t f T) (hAT : A ⊆ T) (hBT : B ⊆ T)
    (hA : OnCap p 1 t A c) (hB : OnCap p e t B d) (hne : (c : ZMod p) ≠ d)
    (hh : 1 ≤ h) (hhn : h ≤ n) (he : h = 1 ∨ l * h ≤ (k - l + 1) * e)
    (hC : 1 ≤ C₀) (D : Bound p l (h - 1) v C₀) (hU : 0 ≤ U)
    (H : ∀ x, mix (q l) b f (cap p h t A x) B ≤ U * budget p k n t f (cap p h t A x) ^ q l) :
    mix (q l) b f A B ≤ C₀ * (p : ℝ) ^ ((P l : ℝ) * v * (h - 1 : ℕ)) *
      (U * budget p k n t f A ^ q l) := by
  have hK : 1 ≤ k := hl.trans hlk
  have hS := sum_squares hl hK hhn hU H
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hS
    (mul_nonneg (zero_le_one.trans hC) (by positivity)))
  rw [← weighted_moment hl]
  rcases he with rfl | he
  · rw [hA.sum _ (square_empty hl _), square_pow hl, Nat.sub_self, Nat.cast_zero,
      mul_zero, Real.rpow_zero, mul_one]
    exact le_mul_of_one_le_left moment_nonneg hC
  have HS := hT.restrict_weighted hp hAT hBT hA hB hne le_rfl hh hhn hlk he (weight l b)
  have hb := D _ _ _ HS
  unfold budget at hb
  rw [hA.sum_zoom hh _ (square_empty hl _)] at hb
  exact hb

end VinogradovMeanValue
