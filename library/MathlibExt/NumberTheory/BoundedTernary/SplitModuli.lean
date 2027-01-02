/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.IndexCount
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity

/-!
# From split indices to squarefree moduli

For `n > 0`, write each positive split index through `H` as a square times a
squarefree number. Removing the primes dividing `2n` from the squarefree part
leaves a member of `moduli n H`. For `1 ≤ J ≤ H`, discarding indices divisible by
a square with root greater than `J` costs at most `H/J` indices.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Finset

variable {n H J : ℕ}

/-- The positive squarefree integers at most `H` that are coprime to `2n`
and at every prime divisor of which `n` is a square. -/
@[expose] public noncomputable def moduli (n H : ℕ) : Finset ℕ := by
  classical
  exact {a ∈ Icc 1 H | Squarefree a ∧ a.Coprime (2 * n) ∧
    ∀ p : ℕ, p.Prime → p ∣ a → IsSquare (n : ZMod p)}

private lemma decompose (hn : 0 < n) {m : ℕ} (hm : m ∈ indices n H) :
    ∃ j ∈ Icc 1 H, ∃ v ∈ (2 * n).divisors, ∃ a ∈ moduli n H, j ^ 2 * (v * a) = m := by
  classical
  obtain ⟨h, hs⟩ := mem_filter.mp hm
  obtain ⟨hm, hu⟩ := mem_Icc.mp h
  obtain ⟨d, j, hd, hj, he, hf⟩ := Nat.sq_mul_squarefree_of_pos hm
  let v := d.gcd (2 * n)
  let a := d / v
  have hv : v ∣ d := Nat.gcd_dvd_left _ _
  have hv' : v ∣ 2 * n := Nat.gcd_dvd_right _ _
  have ha : a ∣ d := Nat.div_dvd_of_dvd hv
  have h₁ : v * a = d := Nat.mul_div_cancel' hv
  have h₂ : d ≤ H :=
    (Nat.le_of_dvd hm (he ▸ dvd_mul_left _ _ : d ∣ m)).trans hu
  have h₃ : j ≤ H := by
    refine (Nat.le_of_dvd hm ?_).trans hu
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  refine ⟨j, mem_Icc.mpr ⟨hj, h₃⟩, v, Nat.mem_divisors.mpr ⟨hv', by positivity⟩, a,
    mem_filter.mpr ?_, by rwa [h₁]⟩
  have hc : a.Coprime (2 * n) := Nat.coprime_div_gcd_of_squarefree hf
  refine ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ha hd, (Nat.le_of_dvd hd ha).trans h₂⟩,
    hf.squarefree_of_dvd ha, hc, fun p hp hd' => ?_⟩
  apply hs p hp (hc.of_dvd_left hd')
  rw [← he, Nat.factorization_mul (by positivity) hd.ne', Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_one_of_squarefree hf hp (hd'.trans ha)]
  exact ⟨_, rfl⟩

private def multiples (H j : ℕ) := {k ∈ range H.succ | k ≠ 0 ∧ j ^ 2 ∣ k}

private lemma tail (hj : 0 < J) (hj' : J ≤ H) :
    (((Ioc J H).biUnion (multiples H)).card : ℝ) ≤ H / (J : ℝ) := by
  refine ((Nat.cast_le (α := ℝ)).mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  have h (i) (hi : i ∈ Ioc J H) : ((multiples H i).card : ℝ) ≤ H * ((i : ℝ) ^ 2)⁻¹ := by
    have hi' := hj.trans (mem_Ioc.mp hi).1
    rw [multiples, Nat.card_multiples', ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self H (i ^ 2)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((sum_Ioc_inv_sq_le_sub hj.ne' hj').trans (sub_le_self _ (by positivity))) (by positivity)

/-- For positive `n` and `1 ≤ J ≤ H`, the number of split indices through `H`
is at most `J τ(2n)` times the number of moduli through `H`, plus `H/J`. -/
public theorem indices_le_moduli (hn : 0 < n) (hj : 0 < J) (hj' : J ≤ H) :
    ((indices n H).card : ℝ) ≤
      J * ((2 * n).divisors.card : ℝ) * (moduli n H).card + H / (J : ℝ) := by
  classical
  let S := (Icc 1 J ×ˢ (2 * n).divisors) ×ˢ moduli n H
  let f (z : (ℕ × ℕ) × ℕ) := z.1.1 ^ 2 * (z.1.2 * z.2)
  have hs : indices n H ⊆ S.image f ∪ (Ioc J H).biUnion (multiples H) := by
    intro m hm
    obtain ⟨j, hj, v, hv, a, ha, he⟩ := decompose hn hm
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hj
    rcases le_or_gt j J with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨((j, v), a), mem_product.mpr
        ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h₁, h⟩, hv⟩, ha⟩, he⟩)
    · have h₃ := mem_Icc.mp (mem_filter.mp hm).1
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_Ioc.mpr ⟨h, h₂⟩, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le h₃.2), Nat.ne_of_gt h₃.1, v * a, he.symm⟩⟩)
  have h := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    card_image_le _))
  refine ((Nat.cast_le (α := ℝ)).mpr h).trans ?_
  rw [Nat.cast_add]
  refine add_le_add ?_ (tail hj hj')
  simp [S, Nat.card_Icc]

end MathlibExt.NumberTheory.BoundedTernary
