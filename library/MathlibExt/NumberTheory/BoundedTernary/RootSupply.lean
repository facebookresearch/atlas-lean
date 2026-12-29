/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.SplitModuli
public import MathlibExt.NumberTheory.BoundedTernary.ManyRoots
import MathlibExt.NumberTheory.SquaresChineseRemainder
import Mathlib.Tactic.Linarith

/-!
# Root data from squarefree moduli

For each positive squarefree `a ≤ H` coprime to `2n` such that `n` is a square
modulo every prime dividing `a`, combine the local roots to obtain a root datum
of modulus `a`. For `n > 0`, `R ≥ 1` and `H ≤ √n R`, at least `2√n` such moduli
suffice for `ManyRoots n R`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Finset Real

variable {n a H : ℕ}

/-- Every member of `moduli n H` occurs as the modulus of a root datum for `n`. -/
public theorem root_of_mem_moduli (h : a ∈ moduli n H) :
    ∃ p : RootDatum n, p.a = a := by
  classical
  obtain ⟨_, ha, hc, hp⟩ := mem_filter.mp h
  have : NeZero a := ⟨ha.ne_zero⟩
  have hs := ZMod.exists_sq_eq_intCast_iff_primeFactors ha.ne_zero (n : ℤ)
  push_cast at hs
  obtain ⟨r, hr⟩ := hs.mpr fun p => by
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp p.property
    rw [Nat.factorization_eq_one_of_squarefree ha hp' hd, pow_one]
    obtain ⟨x, hx⟩ := hp p hp' hd
    exact ⟨x, by rw [sq, ← hx]⟩
  have he : n ≡ r.val ^ 2 [MOD a] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by rw [Nat.cast_pow, ZMod.natCast_zmod_val, hr])
  obtain ⟨c, h'⟩ := Nat.modEq_iff_dvd.mp he
  rw [Nat.cast_pow] at h'
  have hd : (r.val : ℤ) ^ 2 - a * c = n := by linarith
  obtain ⟨h₂, hn⟩ := Nat.coprime_mul_iff_right.mp hc
  have h₁ := (Nat.isCoprime_iff_coprime.mpr hn).add_mul_left_right c
  rw [show (n : ℤ) + a * c = r.val * (r.val : ℤ) by linarith] at h₁
  have h₂' : IsCoprime (a : ℤ) 2 := by simpa using Nat.isCoprime_iff_coprime.mpr h₂
  exact ⟨⟨a, r.val, c, r.val_lt, hd, h₂'.mul_right h₁.of_mul_right_right⟩, rfl⟩

/-- If `R ≥ 1`, `H ≤ √n R`, and `moduli n H` has at least `2√n` members,
then `ManyRoots n R` holds for positive `n`. -/
public theorem manyRoots_of_moduli {R : ℝ} (hr : 1 ≤ R) (hh : H ≤ √n * R)
    (hm : 2 * √n ≤ (moduli n H).card) (hn : 0 < n) : ManyRoots n R := by
  classical
  let A := (moduli n H).filter (fun a : ℕ => √n ≤ a)
  have hcard : √n ≤ (A.card : ℝ) := by
    have h : moduli n H ⊆ A ∪ Icc 1 ⌊√n⌋₊ := by
      intro a ha
      by_cases h : √n ≤ (a : ℝ)
      · exact mem_union_left _ (mem_filter.mpr ⟨ha, h⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1,
          Nat.le_floor (le_of_not_ge h)⟩)
    have h' := (card_le_card h).trans (card_union_le _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h'
    have h'' := (Nat.cast_le (α := ℝ)).mpr h'
    rw [Nat.cast_add] at h''
    linarith [Nat.floor_le (sqrt_nonneg (n : ℝ))]
  have hA : A.Nonempty := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp
    ((sqrt_pos.mpr (Nat.cast_pos.mpr hn)).trans_le hcard))
  obtain ⟨a, ha⟩ := hA
  have : Nonempty (RootDatum n) := (root_of_mem_moduli (mem_filter.mp ha).1).nonempty
  choose! f hf using fun i (hi : i ∈ A) => root_of_mem_moduli (mem_filter.mp hi).1
  have hinj : Set.InjOn f A := fun i hi j hj he => by rw [← hf i hi, ← hf j hj, he]
  refine ⟨A.image f, ?_, ?_, ?_⟩
  · intro p hp q hq he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
    simp only [hf i hi, hf j hj] at he
    rw [he]
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨hi', hs⟩ := mem_filter.mp hi
    have hh' := (mem_Icc.mp (mem_filter.mp hi').1).2
    rw [RootDatum.InBand, hf i hi]
    exact ⟨hs.trans (le_mul_of_one_le_right (by positivity) hr),
      (Nat.cast_le.mpr hh').trans hh⟩
  · rw [card_image_of_injOn hinj]
    exact hcard.trans (le_mul_of_one_le_left (by positivity) hr)

end MathlibExt.NumberTheory.BoundedTernary
