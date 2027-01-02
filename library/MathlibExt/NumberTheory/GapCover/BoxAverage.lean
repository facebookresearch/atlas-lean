/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.MaskedGram
import MathlibExt.NumberTheory.JointResidueDiscrepancy
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Interval averages of products of two truncated sums

Apply the joint residue discrepancy estimate to the moduli selected by each
pair of masks and one additional coprimality restriction. Both the number of
pairs and the product of the selected primes are bounded by the square of
the cutoff.
-/

open Finset Real
open scoped BigOperators

namespace MathlibExt.NumberTheory.GapCover

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private lemma average_product (r : I → ℕ) [∀ i, NeZero (r i)]
    (hc : Pairwise (fun i j => (r i).Coprime (r j))) (f : ∀ i, ZMod (r i) → ℝ)
    (B : I → ℝ) (hf : ∀ i x, |f i x| ≤ B i) (y : ℕ) :
    |(∑ j ∈ range y, ∏ i, f i (j + 1 : ℕ)) - y * ∏ i, 𝔼 x, f i x| ≤
      2 * (∏ i, (r i : ℝ)) * ∏ i, B i := by
  classical
  let F (x : ∀ i, ZMod (r i)) := ∏ i, f i (x i)
  have h := ZMod.joint_residue_discrepancy r hc (fun x => (F x : ℂ)) y
  simp only [Complex.real_smul, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Nat.cast_prod] at h
  have hm : (y : ℝ) * (∏ i, 𝔼 x, f i x) =
      y / (∏ i, (r i : ℝ)) * ∑ x, F x := by
    simp only [Fintype.expect_eq_sum_div_card, ZMod.card, prod_div_distrib, Fintype.prod_sum, F]
    ring
  rw [hm]
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (sum_le_card_nsmul _ _ (∏ i, B i) ?_).trans_eq ?_
  · intro x _
    rw [show F x = ∏ i, f i (x i) from rfl, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hf i _)
  · simp [nsmul_eq_mul, Fintype.card_pi, ZMod.card]

variable (W : ℕ) [NeZero W]

private noncomputable def unitTest (x : ZMod W) : ℝ :=
  ∑ u : (ZMod W)ˣ, if (u : ZMod W) = x then 1 else 0

private lemma unitTest_nat (n : ℕ) : unitTest W n = if n.Coprime W then 1 else 0 := by
  unfold unitTest
  rw [sum_ite_zero _ _ (fun _ _ _ _ hx hy => Units.ext (hx.trans hy.symm))]
  simp only [mem_univ, true_and, ← ZMod.isUnit_iff_coprime]
  rfl

private lemma unitTest_mean : 𝔼 x, unitTest W x = (W.totient : ℝ) / W := by
  rw [Fintype.expect_eq_sum_div_card]
  unfold unitTest
  rw [sum_comm]
  simp [ZMod.card, ZMod.card_units_eq_totient]

omit [DecidableEq I] in
private lemma average_coprime (r : I → ℕ) [∀ i, Fact (r i).Prime]
    (hr : Function.Injective r) (hW : ∀ i, W.Coprime (r i))
    (f : ∀ i, ZMod (r i) → ℝ) (B : I → ℝ) (hf : ∀ i x, |f i x| ≤ B i) (y : ℕ) :
    |(∑ j ∈ range y, (if (j + 1).Coprime W then 1 else 0) * ∏ i, f i (j + 1 : ℕ)) -
      y * ((W.totient : ℝ) / W * ∏ i, 𝔼 x, f i x)| ≤
      2 * (W * ∏ i, (r i : ℝ)) * ∏ i, B i := by
  classical
  let q : Option I → ℕ := fun i => i.elim W r
  let : ∀ i, NeZero (q i) := fun i => by
    cases i
    · exact (inferInstance : NeZero W)
    · exact (inferInstance : NeZero (r _))
  have hc : Pairwise (fun i j => (q i).Coprime (q j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hW _
    · exact (hW _).symm
    · rename_i i j
      change (r i).Coprime (r j)
      exact (Nat.coprime_primes Fact.out Fact.out).mpr (hr.ne (fun h => hij (congrArg _ h)))
  let g : ∀ i, ZMod (q i) → ℝ
    | none => unitTest W
    | some i => f i
  have hg (i : Option I) (x : ZMod (q i)) : |g i x| ≤ i.elim 1 B := by
    cases i with
    | none =>
      change ZMod W at x
      change |unitTest W x| ≤ 1
      rw [← ZMod.natCast_zmod_val x, unitTest_nat]
      split <;> norm_num
    | some i => exact hf i _
  have h := average_product q hc g (fun i => i.elim 1 B) hg y
  simp_rw [← unitTest_nat W, ← unitTest_mean W]
  simpa only [Fintype.prod_option, q, g, Option.elim, one_mul] using! h

variable (r : I → ℕ) [∀ i, Fact (r i).Prime]

private lemma one_pair (hr : Function.Injective r) (hW : ∀ i, W.Coprime (r i))
    {R : ℕ} {s : I → Bool × Bool} (hs : s ∈ pairedMasks r R)
    (f : ∀ i, ZMod (r i) → ℝ) (hf : ∀ i x, |f i x| ≤ (r i : ℝ) ^ 2)
    (h0 : ∀ i, s i = (false, false) → ∀ x, f i x = 1) (y : ℕ) :
    |(∑ j ∈ range y, (if (j + 1).Coprime W then 1 else 0) * ∏ i, f i (j + 1 : ℕ)) -
      y * ((W.totient : ℝ) / W * ∏ i, 𝔼 x, f i x)| ≤ 2 * W * (R : ℝ) ^ 6 := by
  have eq (g : I → ℝ) (hg : ∀ i, s i = (false, false) → g i = 1) :
      ∏ i, g i = ∏ i : used s, g i := by
    rw [← prod_subtype (used s) (fun _ => Iff.rfl)]
    exact (prod_subset (subset_univ _) (fun i _ hi => hg i (by simpa [used] using hi))).symm
  have eq' (j : ℕ) := eq (fun i => f i (j + 1 : ℕ)) (fun i hi => h0 i hi _)
  simp_rw [eq', eq (fun i => 𝔼 x, f i x) (fun i hi => by simp [h0 i hi])]
  refine (average_coprime W (fun i : used s => r i) (hr.comp Subtype.val_injective)
    (fun i => hW i) (fun i => f i) (fun i => (r i : ℝ) ^ 2) (fun i => hf i) y).trans ?_
  have hq : ∏ i : used s, (r i : ℝ) ≤ (R : ℝ) ^ 2 := by
    rw [← prod_subtype (used s) (fun _ => Iff.rfl) (fun i => (r i : ℝ))]
    exact_mod_cast used_prod_le r hs
  rw [prod_pow]
  calc
    _ ≤ 2 * (W * (R : ℝ) ^ 2) * ((R : ℝ) ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

/-- Take a finite family of distinct primes coprime to the positive integer `W`, with decidable
equality on the index type. Let the four local factors at each prime have absolute values at
most the square of that prime, with value one for the empty choice. Summing over integers
from one to `y` coprime to `W` and pairs of masks at cutoff `R` differs from the independent
model scaled by `y φ(W)/W` by at most `2 W R⁸`. -/
public theorem box_average (hr : Function.Injective r) (hW : ∀ i, W.Coprime (r i))
    (R y : ℕ) (K : ∀ i, Bool × Bool → ZMod (r i) → ℝ)
    (hf : ∀ i a x, |K i a x| ≤ (r i : ℝ) ^ 2) (h0 : ∀ i x, K i (false, false) x = 1) :
    |(∑ j ∈ range y, (if (j + 1).Coprime W then 1 else 0) *
        ∑ s ∈ pairedMasks r R, ∏ i, K i (s i) (j + 1 : ℕ)) -
      y * ((W.totient : ℝ) / W * ∑ s ∈ pairedMasks r R, ∏ i, 𝔼 x, K i (s i) x)| ≤
      2 * W * (R : ℝ) ^ 8 := by
  simp only [mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_card_nsmul _ _ (2 * W * (R : ℝ) ^ 6) (fun s hs =>
    one_pair W r hr hW hs (fun i => K i (s i)) (fun i => hf i (s i))
      (fun i hi x => by rw [hi, h0]) y)).trans ?_
  rw [nsmul_eq_mul, pairedMasks, card_map, card_product, Nat.cast_mul]
  have h : ((masks r R).card : ℝ) ≤ R := Nat.cast_le.mpr (card_masks_le r hr R)
  calc
    _ ≤ ((R : ℝ) * R) * (2 * W * (R : ℝ) ^ 6) := by gcongr
    _ = _ := by ring

end MathlibExt.NumberTheory.GapCover
