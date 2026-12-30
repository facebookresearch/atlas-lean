/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimitivePairs.CharacterExpansion
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sieving both coordinates

Start with the same core on both coordinates. For each omitted prime use orthogonality
to measure failures against the actual core count. This retains the dependence on the sum
of the reciprocals of the omitted primes.
-/

namespace MetaMathlibExt.PrimitivePairs

open Finset
open PrimitiveSum (weight weight_nonneg)

variable {F : Type} [Field F] [Fintype F]

private noncomputable def loss (w : F → ℝ) (χ : MulChar F ℂ) (z : F → F) (x : F) : ℝ :=
  if χ (z x) = 1 then w x else 0

private lemma loss_le {p : ℕ} (hp : p.Prime) {χ : MulChar F ℂ} (ho : orderOf χ = p)
    (w : F → ℝ) (z : F → F) (hz : ∀ x, z x = 0 → w x = 0) (B : ℝ)
    (hb : ∀ ρ : MulChar F ℂ, orderOf ρ = p → ‖∑ x, w x * ρ (z x)‖ ≤ B) :
    ∑ x, loss w χ z x ≤ (1 / (p : ℝ)) * ∑ x, w x + (1 - 1 / (p : ℝ)) * B := by
  have he (x : F) : (p : ℝ) * loss w χ z x - w x =
      ∑ i ∈ range (p - 1), ((w x : ℂ) * (χ ^ (i + 1)) (z x)).re := by
    rw [← Complex.re_sum, ← mul_sum]
    by_cases hx : z x = 0
    · simp [loss, hz x hx]
    simp_rw [MulChar.pow_apply' _ (Nat.succ_ne_zero _)]
    have hpow : χ (z x) ^ p = 1 := by
      rw [← MulChar.pow_apply' _ hp.ne_zero, ← ho, pow_orderOf_eq_one,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
    unfold loss
    split_ifs with h
    · simp [h, Nat.cast_sub hp.one_le]
      ring
    have hs := sum_range_succ' (fun i => χ (z x) ^ i) (p - 1)
    rw [Nat.sub_add_cancel hp.one_le, geom_sum_eq h, hpow, sub_self, zero_div, pow_zero] at hs
    simp [eq_neg_of_add_eq_zero_left hs.symm]
  have h : (p : ℝ) * ∑ x, loss w χ z x - ∑ x, w x ≤ (p - 1 : ℝ) * B := by
    rw [mul_sum, ← sum_sub_distrib]
    simp_rw [he]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ range (p - 1), B := by
        refine sum_le_sum fun i hi => ?_
        rw [← Complex.re_sum]
        refine (Complex.re_le_norm _).trans (hb _ ?_)
        have hc : (orderOf χ).Coprime (i + 1) := by
          rw [ho]
          exact Nat.coprime_of_lt_prime (by omega) (by have := mem_range.mp hi; omega) hp
        exact hc.orderOf_pow.trans ho
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  field_simp
  linarith only [h]

private lemma primitive_of_avoids (ρ : MulChar F ℂ) (x : F) (hx : x ≠ 0)
    (ha : ∀ p ∈ (Fintype.card F - 1).primeFactors, (ρ ^ ((Fintype.card F - 1) / p)) x ≠ 1) :
    IsPrimitiveRoot x (Fintype.card F - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  refine orderOf_eq_of_pow_and_pow_div_prime (FiniteField.pow_card_sub_one_eq_one x hx)
    fun p hp hd he => ?_
  have hN := Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))
  have hn := Nat.div_pos (Nat.le_of_dvd hN hd) hp.pos
  apply ha p (Nat.mem_primeFactors.mpr ⟨hp, hd, hN.ne'⟩)
  rw [MulChar.pow_apply' _ hn.ne', ← map_pow, he, map_one]

private lemma union_bound (ρ : MulChar F ℂ) (S D : Finset ℕ)
    (hcover : (Fintype.card F - 1).primeFactors ⊆ S ∪ D) (x y : F)
    (hbad : ¬(IsPrimitiveRoot x (Fintype.card F - 1) ∧
      IsPrimitiveRoot y (Fintype.card F - 1))) :
    let η := fun p => ρ ^ ((Fintype.card F - 1) / p)
    let w := weight η S x * weight η S y
    w ≤ ∑ p ∈ D, ((if η p x = 1 then w else 0) + (if η p y = 1 then w else 0)) := by
  classical
  intro η w
  have hw : 0 ≤ w := mul_nonneg (weight_nonneg ..) (weight_nonneg ..)
  have hm (p : ℕ) : 0 ≤ (if η p x = 1 then w else 0) + (if η p y = 1 then w else 0) :=
    add_nonneg (by split <;> simp [hw]) (by split <;> simp [hw])
  by_cases hz : w = 0
  · exact hz.le.trans (sum_nonneg fun p _ => hm p)
  have good (t : F) (ht : weight η S t ≠ 0) (ha : ∀ p ∈ D, η p t ≠ 1) :
      IsPrimitiveRoot t (Fintype.card F - 1) := by
    have ht0 : t ≠ 0 := by intro h; simp [weight, h] at ht
    apply primitive_of_avoids ρ t ht0
    intro p hp
    rcases mem_union.mp (hcover hp) with hs | hd
    · rw [weight, ite_eq_right ht0, prod_ne_zero_iff] at ht
      intro he
      exact ht p hs (ite_eq_left (show η p t = 1 from he))
    · exact ha p hd
  have hf : ∃ p ∈ D, η p x = 1 ∨ η p y = 1 := by
    by_contra! h
    exact hbad ⟨good x (left_ne_zero_of_mul hz) (fun p hp => (h p hp).1),
      good y (right_ne_zero_of_mul hz) (fun p hp => (h p hp).2)⟩
  obtain ⟨p, hp, hf⟩ := hf
  refine le_trans ?_ (single_le_sum (f := fun p =>
    (if η p x = 1 then w else 0) + (if η p y = 1 then w else 0)) (fun i _ => hm i) hp)
  rcases hf with h | h <;> rw [ite_eq_left h] <;> split <;> linarith

private lemma absorb {Q W A u U s : ℝ} (hq : 0 < Q) (hw : 0 ≤ W)
    (hu : u ≤ U) (hd : 0 < 1 - 2 * U) (hs : u = U ∨ 1 ≤ s)
    (ha : Q - W * (2 * √Q) ≤ A)
    (hl : A ≤ 2 * (u * A + (s - u) * (W * (2 * √Q)))) :
    (1 - 2 * U) * √Q ≤ 2 * W * (2 * s + 1 - 4 * U) := by
  let B := W * (2 * √Q)
  have hb : 0 ≤ B := by unfold B; positivity
  have he : (1 - 2 * U) * Q ≤ (2 * s + 1 - 4 * U) * B := by
    by_cases h : B ≤ A
    · change Q - B ≤ A at ha
      change A ≤ 2 * (u * A + (s - u) * B) at hl
      linarith only [mul_le_mul_of_nonneg_left ha hd.le,
        mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h), hl]
    rcases hs with rfl | hs
    · change Q - B ≤ A at ha
      change A ≤ 2 * (u * A + (s - u) * B) at hl
      linarith only [mul_le_mul_of_nonneg_left ha hd.le, hl]
    · have hq' : Q ≤ 2 * B := by change Q - B ≤ A at ha; linarith
      linarith only [mul_le_mul_of_nonneg_left hq' hd.le,
        mul_le_mul_of_nonneg_right hs hb, hb]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hq)
  rw [mul_assoc, Real.mul_self_sqrt hq.le]
  unfold B at he
  linarith only [he]

/-- Let `F : Type` be a finite field of size `Q ≥ 4` without a primitive pair. Let
`S` and `D` partition the prime divisors of `Q - 1`. If the reciprocal sum over `D` is
at most `U < 1/2`, with `U = 0` for an empty tail, then
`(1 - 2U) √Q ≤ 2 · 4 ^ S.card · (2 · D.card + 1 - 4U)`. -/
public theorem sieve_bound (hq : 4 ≤ Fintype.card F)
    (hbad : ¬ ∃ x : F, IsPrimitiveRoot x (Fintype.card F - 1) ∧
      IsPrimitiveRoot (x + x⁻¹) (Fintype.card F - 1))
    (S D : Finset ℕ) (hdj : Disjoint S D) (he : S ∪ D = (Fintype.card F - 1).primeFactors)
    (U : ℝ) (hu : ∑ p ∈ D, 1 / (p : ℝ) ≤ U) (h0 : D = ∅ → U = 0) (hd : 0 < 1 - 2 * U) :
    (1 - 2 * U) * √(Fintype.card F) ≤ 2 * 4 ^ S.card * (2 * D.card + 1 - 4 * U) := by
  classical
  have hN := (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))).ne'
  obtain ⟨ρ, hρ⟩ := MulChar.exists_mulChar_orderOf F dvd_rfl (Complex.isPrimitiveRoot_exp _ hN)
  let η : ℕ → MulChar F ℂ := fun p => ρ ^ ((Fintype.card F - 1) / p)
  have ht (p) (hp : p ∈ S ∪ D) : p.Prime ∧ orderOf (η p) = p := by
    rw [he] at hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    unfold η
    rw [← hρ]
    exact orderOf_pow_orderOf_div (hρ ▸ hN) (hρ ▸ Nat.dvd_of_mem_primeFactors hp)
  have hr : 2 ≤ √(Fintype.card F) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hq
  let y := fun x : F => x + x⁻¹
  let w := fun x => weight η S x * weight η S (y x)
  let B := 4 ^ S.card * (2 * √(Fintype.card F))
  have hz (x : F) (h : x = 0 ∨ y x = 0) : w x = 0 := by
    rcases h with h | h <;> simp [w, h, weight]
  have hw (x : F) (χ : MulChar F ℂ) :
      (w x : ℂ) * (χ x * (1 : MulChar F ℂ) (y x)) = (w x : ℂ) * χ x := by
    by_cases h : y x = 0
    · simp [hz x (.inr h)]
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr h), mul_one]
  have hv (x : F) : (w x : ℂ) * (1 : MulChar F ℂ) x = w x := by
    by_cases h : x = 0
    · simp [hz x (.inl h)]
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr h), mul_one]
  have ht' := weighted_bound hr η S (fun p hp => ht p (mem_union_left _ hp))
  have h1 : ∀ p ∈ S, ¬p ∣ orderOf (1 : MulChar F ℂ) := fun p hp => by
    simpa using (ht p (mem_union_left _ hp)).1.ne_one
  have ha : (Fintype.card F : ℝ) - B ≤ ∑ x, w x := by
    have H := ht' 1 1 h1 h1
    change ‖(∑ x, (w x : ℂ) * ((1 : MulChar F ℂ) x * (1 : MulChar F ℂ) (y x))) -
      (if (1 : MulChar F ℂ) = 1 ∧ (1 : MulChar F ℂ) = 1 then (Fintype.card F : ℂ) else 0)‖ ≤ B at H
    simp_rw [hw, hv] at H
    have hh : |(∑ x, w x) - (Fintype.card F : ℝ)| ≤ B := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      simpa using H
    linarith [(abs_le.mp hh).1]
  refine absorb (by positivity) (by positivity) hu hd ?_ ha ?_
  · rcases eq_empty_or_nonempty D with h | h
    · left
      simp [h0 h, h]
    · right
      exact_mod_cast card_pos.mpr h
  calc
    _ ≤ ∑ x, ∑ p ∈ D, (loss w (η p) id x + loss w (η p) y x) :=
      sum_le_sum fun x _ => union_bound ρ S D he.ge x (y x) (fun h => hbad ⟨x, h⟩)
    _ ≤ ∑ p ∈ D, 2 * (1 / (p : ℝ) * (∑ x, w x) + (1 - 1 / (p : ℝ)) * B) := by
      rw [sum_comm]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpp, ho⟩ := ht p (mem_union_right _ hp)
      have hc (χ : MulChar F ℂ) (hχ : orderOf χ = p) : ∀ q ∈ S, ¬q ∣ orderOf χ := by
        intro q hq hd
        rw [hχ] at hd
        have heq := (Nat.prime_dvd_prime_iff_eq (ht q (mem_union_left _ hq)).1 hpp).mp hd
        exact disjoint_left.mp hdj hq (heq.symm ▸ hp)
      have hn (χ : MulChar F ℂ) (hχ : orderOf χ = p) : χ ≠ 1 := by
        rintro rfl
        exact hpp.ne_one (by simpa using hχ.symm)
      rw [sum_add_distrib, two_mul]
      apply add_le_add
      · apply loss_le hpp ho w id (fun x h => hz x (.inl h))
        intro χ hχ
        change ‖∑ x, (w x : ℂ) * χ x‖ ≤ B
        have H := ht' χ 1 (hc χ hχ) h1
        rw [ite_eq_right (fun h => hn χ hχ h.1), sub_zero] at H
        exact le_trans (le_of_eq (congrArg norm (sum_congr rfl fun x _ => (hw x χ).symm))) H
      · apply loss_le hpp ho w y (fun x h => hz x (.inr h))
        intro χ hχ
        have H := ht' 1 χ h1 (hc χ hχ)
        rw [ite_eq_right (fun h => hn χ hχ h.2), sub_zero] at H
        refine le_trans (le_of_eq (congrArg norm (sum_congr rfl fun x _ => ?_))) H
        exact (show (w x : ℂ) * ((1 : MulChar F ℂ) x * χ (y x)) = _ by
          rw [← mul_assoc, hv]).symm
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib,
        sum_const, nsmul_eq_mul, mul_one]

end MetaMathlibExt.PrimitivePairs
