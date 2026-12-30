/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.ShiftGram
public import MathlibExt.NumberTheory.GapCover.PrimeSupport
import MathlibExt.NumberTheory.GapCover.ProductCut
import Mathlib.Tactic

/-!
# Products of two truncated sums of shifted tests

At each prime the two masks determine one of four local factors. We bound the
sum of their means, the absolute means, and the mean absolute deviations.
The additive cutoff estimate then gives a lower bound for the sum over
retained masks in the independent model.
-/

open Finset Real
open scoped BigOperators

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

/-- The product of the two entries selected by two bits, using one for an absent entry. -/
@[expose] public def pairFactor (b : Bool × Bool) (x y : ℝ) : ℝ :=
  (if b.1 then x else 1) * (if b.2 then y else 1)

variable {I : Type*} [Fintype I] [DecidableEq I] (r : I → ℕ)

/-- Sum of products of `X` over masks with product of the selected `r i` at most `R`. -/
@[expose] public def masked (R : ℕ) (X : I → ℝ) : ℝ :=
  ∑ s ∈ masks r R, ∏ i, if s i then X i else 1

/-- Expansion of two masked sums over the corresponding pairs of masks. -/
public theorem masked_mul (R : ℕ) (X Y : I → ℝ) :
    masked r R X * masked r R Y =
      ∑ s ∈ pairedMasks r R, ∏ i, pairFactor (s i) (X i) (Y i) := by
  simp only [masked, sum_pairedMasks, pairFactor, prod_mul_distrib, sum_mul_sum]

/-- The sum has absolute value at most `R²` for distinct primes `r i` and `|X i| ≤ r i`. -/
public theorem abs_masked_le [∀ i, Fact (r i).Prime] (hr : Function.Injective r)
    (R : ℕ) (X : I → ℝ) (hX : ∀ i, |X i| ≤ r i) : |masked r R X| ≤ (R : ℝ) ^ 2 := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [sq]
  refine (sum_le_card_nsmul _ _ (R : ℝ) ?_).trans ?_
  · intro s hs
    rw [abs_prod]
    refine le_trans (b := (maskProd r s : ℝ)) ?_ (Nat.cast_le.mpr (mem_filter.mp hs).2)
    rw [maskProd, Nat.cast_prod]
    apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro i _
    split <;> simp [hX]
  · rw [nsmul_eq_mul]
    gcongr
    exact card_masks_le r hr R

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

private lemma abs_deviation (X : Ω → ℝ) :
    (𝔼 x, |X x - 𝔼 y, X y|) ≤ 2 * 𝔼 x, |X x| := by
  calc
    _ ≤ 𝔼 x, (|X x| + |𝔼 y, X y|) :=
      expect_le_expect fun _ _ => abs_sub _ _
    _ ≤ _ := by
      rw [expect_add_distrib, Fintype.expect_const, two_mul]
      exact add_le_add le_rfl (abs_expect_le ..)

/-- For injective roots and a nonempty finite injective sample of size between `r - 1` and `r`,
let `B` index the omitted roots. Suppose the root indices and values have decidable equality.
If `1 ≤ k ≤ r / 100` bounds both active set sizes, the load is
nonnegative and the sum of the four means is at least `exp (load - 100 (k/r)²)`. The
absolute means sum to at most `1 + load + 100 (k/r)²`, and the mean absolute deviations sum
to at most `20 k²/r`. -/
public theorem pairFactor_bounds {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {a : ι → α} {v : Ω → α} {B : Finset ι} {r k : ℝ} (hk : 1 ≤ k) (hr : 100 * k ≤ r)
    (hn : r - 1 ≤ Fintype.card Ω) (hn' : (Fintype.card Ω : ℝ) ≤ r)
    (hv : Function.Injective v) (ha : Function.Injective a)
    (hB : ∀ j, j ∈ B ↔ a j ∉ Set.range v) (U V : Finset ι)
    (hU : (U.card : ℝ) ≤ k) (hV : (V.card : ℝ) ≤ k) :
    let Z := fun b x => pairFactor b (shiftTest r a U (v x)) (shiftTest r a V (v x))
    let m := shiftLoad r B U V
    let e := 100 * (k / r) ^ 2
    0 ≤ m ∧ exp (m - e) ≤ ∑ b, 𝔼 x, Z b x ∧
    (∑ b, |𝔼 x, Z b x|) ≤ 1 + m + e ∧
    (∑ b, 𝔼 x, |Z b x - 𝔼 y, Z b y|) ≤ 20 * k ^ 2 / r := by
  dsimp only
  obtain ⟨hm, hl, hu, hc⟩ := shiftGram hk hr hn hn' hv ha hB U V hU hV
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pairFactor, Bool.false_eq_true,
    ite_true, ite_false, mul_one, one_mul, Fintype.expect_const, abs_one, sub_self, abs_zero,
    add_zero]
  refine ⟨hm, by linarith, by linarith, ?_⟩
  let X := fun x => shiftTest r a U (v x)
  let Y := fun x => shiftTest r a V (v x)
  have h := add_le_add (add_le_add (abs_deviation (fun x => X x * Y x)) (abs_deviation X))
    (abs_deviation Y)
  refine h.trans ?_
  dsimp only [X, Y]
  linarith [show 20 * k ^ 2 / r = 2 * (10 * k ^ 2 / r) by ring]

variable [∀ i, Fact (r i).Prime]

omit [DecidableEq I] in
private lemma log_cost_le {R : ℕ} (hr : ∀ i, r i ≤ R) (m e : I → ℝ)
    (he : ∀ i, 0 ≤ e i) (hδ : ∑ i, e i ≤ 1 / 100) :
    ∑ i, (m i + e i) * log (r i) ≤ (∑ i, m i * log (r i)) + log R / 100 := by
  simp only [add_mul, sum_add_distrib]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ i, e i * log R := by
      apply sum_le_sum
      intro i _
      have hp := (Fact.out : (r i).Prime).pos
      exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by exact_mod_cast hr i)) (he i)
    _ = (∑ i, e i) * log R := (sum_mul ..).symm
    _ ≤ _ := by
      by_cases hR : R = 0
      · simp [hR]
      have hl : 0 ≤ log R := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hR)
      linarith [mul_le_mul_of_nonneg_right hδ hl]

private lemma cost_local (w : Bool × Bool → ℝ) {b L : ℝ} (hL : 0 ≤ L)
    (h : w (false, false) = 1) (hu : ∑ a, |w a| ≤ 1 + b) :
    ∑ a, |w a| * (if a = (false, false) then 0 else L) ≤ b * L := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq, Bool.true_eq_false,
    true_and, false_and, ite_false, ite_true, mul_zero, add_zero, h, abs_one] at hu ⊢
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hL

/-- Let `r` be a family of primes at most `R > 1` indexed by a finite type with decidable
equality. Suppose the local means equal one for the empty choice, their sums are at least
`exp (m - e)`, and the sums of their absolute values are at most
`1 + m + e` for nonnegative loads and errors with total error at most `1/100`. Then the
paired sum at cutoff `R` is at least
`exp (∑ i, m i) * (1/2 - 2 (∑ i, m i * log (r i)) / log R)`.
Each absolute sum is at most `exp (m + e)`, and the exponential of the sum of
loads and errors is at most twice that of the loads. -/
public theorem masked_bounds {R : ℕ} (hR : 1 < R) (hr : ∀ i, r i ≤ R)
    (w : I → Bool × Bool → ℝ) (m e : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (he : ∀ i, 0 ≤ e i) (hδ : ∑ i, e i ≤ 1 / 100)
    (h0 : ∀ i, w i (false, false) = 1)
    (hl : ∀ i, exp (m i - e i) ≤ ∑ a, w i a)
    (hu : ∀ i, ∑ a, |w i a| ≤ 1 + m i + e i) :
    exp (∑ i, m i) * (1 / 2 - 2 * (∑ i, m i * log (r i)) / log R) ≤
        (∑ s ∈ pairedMasks r R, ∏ i, w i (s i)) ∧
      exp (∑ i, (m i + e i)) ≤ 2 * exp (∑ i, m i) ∧
      (∀ i, ∑ a, |w i a| ≤ exp (m i + e i)) := by
  have hp (i : I) : 0 ≤ log (r i) :=
    log_nonneg (by exact_mod_cast (Fact.out : (r i).Prime).one_le)
  have hT : 0 < log R := log_pos (by exact_mod_cast hR)
  have hδ' : 0 ≤ ∑ i, e i := sum_nonneg fun i _ => he i
  have hx : exp (∑ i, (m i + e i)) ≤ 2 * exp (∑ i, m i) := by
    rw [sum_add_distrib, exp_add, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    refine (exp_bound_div_one_sub_of_interval hδ' (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - ∑ i, e i)]
    linarith
  have hy (i : I) : ∑ a, |w i a| ≤ exp (m i + e i) :=
    (hu i).trans (by linarith [add_one_le_exp (m i + e i)])
  refine ⟨?_, hx, hy⟩
  refine le_trans ?_ (product_cut_lower w
    (fun i a => if a = (false, false) then 0 else log (r i))
    (fun i => m i - e i) (fun i => m i + e i) (fun i => (m i + e i) * log (r i))
    (fun i a => by split <;> first | exact le_rfl | exact hp i) (fun i => add_nonneg (hm i) (he i))
    hl hy (fun i => cost_local _ (hp i) (h0 i) (by linarith [hu i])) hT
    (pairedMasks r R) (fun _ hs => log_le_used r (by omega) hs))
  have h1 := mul_le_mul_of_nonneg_left (show 99/100 ≤ exp (-(∑ i, e i)) by
    linarith [add_one_le_exp (-(∑ i, e i))]) (exp_pos (∑ i, m i)).le
  have h2 := div_le_div_of_nonneg_right (mul_le_mul hx (log_cost_le r hr m e he hδ)
    (sum_nonneg fun i _ => mul_nonneg (add_nonneg (hm i) (he i)) (hp i))
    (by positivity)) hT.le
  rw [sum_sub_distrib, sub_eq_add_neg (∑ i, m i), exp_add]
  refine le_trans ?_ (sub_le_sub h1 h2)
  field_simp
  linarith [mul_pos (exp_pos (∑ i, m i)) hT]

end

end MathlibExt.NumberTheory.GapCover
