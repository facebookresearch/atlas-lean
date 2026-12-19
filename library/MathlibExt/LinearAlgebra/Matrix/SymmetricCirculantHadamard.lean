/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # The order obstruction for symmetric circulant Hadamard matrices

In characteristic two, the self-convolution of a binary indicator only counts the fixed
points of the reflection about half the shift. For an even cyclic group these are either
absent or two antipodal points. This forces a generator and its half-turn to agree away
from two exceptional indices, which is incompatible with orthogonality in order above four.
-/

public section

open Finset

namespace Matrix

variable {n : ℕ} [NeZero n]

-- In the square of a cyclic indicator modulo two, non-fixed terms cancel in pairs.
private lemma convolution_mod_two (b : ZMod n → ZMod 2) (g : ZMod n) :
    ∑ t, b t * b (g - t) = ∑ t, if t + t = g then b t else 0 := by
  let f (t : ZMod n) := if t + t = g then 0 else b t * b (g - t)
  have refl (t : ZMod n) : g - (g - t) = t := by abel
  have fix (t : ZMod n) : g - t = t ↔ t + t = g := by rw [sub_eq_iff_eq_add, eq_comm]
  have hcancel : ∑ t, f t = 0 := by
    apply sum_ninvolution (fun t ↦ g - t)
    · intro t
      have he : f (g - t) = f t := by
        have hf : g - t + (g - t) = g ↔ t + t = g := by
          calc
            _ ↔ g - (g - t) = g - t := (fix _).symm
            _ ↔ t = g - t := by rw [refl]
            _ ↔ g - t = t := eq_comm
            _ ↔ _ := fix _
        simp only [f, hf, refl, mul_comm (b (g - t)) (b t)]
      rw [he]; exact ZModModule.add_self _
    · intro t h h'; exact h (by simp [f, (fix t).mp h'])
    · intro _; exact mem_univ _
    · exact refl
  calc
    _ = (∑ t : ZMod n, if t + t = g then b t else 0) + ∑ t, f t := ?_
    _ = _ := by rw [hcancel, add_zero]
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro t _
  by_cases ht : t + t = g
  · simp only [f, ht, ite_true, (fix t).mpr ht, add_zero]
    exact (show ∀ x : ZMod 2, x * x = x by decide) _
  · simp [f, ht]

-- The only solutions of 2t = 0 are zero and the half-turn; 2t = 1 has no solutions.
private lemma double_fibres {m : ℕ} (hn : n = m + m) (hm : 0 < m) (hn1 : 1 < n) :
    (∀ t : ZMod n, t + t = 0 ↔ t = 0 ∨ t = (m : ZMod n)) ∧
      (∀ t : ZMod n, t + t ≠ 1) := by
  have hmv : (m : ZMod n).val = m := ZMod.val_natCast_of_lt (by omega)
  have hdouble (t : ZMod n) : (t + t).val = t.val + t.val ∨
      t.val + t.val = (t + t).val + n := by
    by_cases h : t.val + t.val < n
    · exact Or.inl (ZMod.val_add_of_lt h)
    · exact Or.inr (ZMod.val_add_val_of_le (by omega))
  constructor
  · intro t; constructor
    · intro h
      have hd := hdouble t; rw [h, ZMod.val_zero] at hd
      by_cases ht : t.val = 0
      · exact Or.inl ((ZMod.val_eq_zero _).mp ht)
      · exact Or.inr (ZMod.val_injective _ (by omega))
    · rintro (rfl | rfl)
      · simp
      · rw [← Nat.cast_add, ← hn, ZMod.natCast_self]
  · intro t h; have hd := hdouble t
    rw [h, ZMod.val_one'' (Ne.symm hn1.ne)] at hd; omega

-- Compute the integer convolution by expanding the binary indicator of the negative entries.
private lemma equal_convolutions (v : ZMod n → ℝ) (hh : (circulant v).IsHadamard)
    (hs : (circulant v).IsSymm) :
    let b := fun t ↦ if v t = -1 then (1 : ℤ) else 0
    ∀ g : ZMod n, g ≠ 0 → (n : ℤ) - 4 * ∑ t, b t + 4 * ∑ t, b t * b (g - t) = 0 := by
  let b := fun t ↦ if v t = -1 then (1 : ℤ) else 0
  have hv (t : ZMod n) : v t = 1 - 2 * (b t : ℝ) := by
    have h := Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hh.apply_mem t 0)
    simp only [circulant_apply, sub_zero] at h
    rcases h with h | h <;> norm_num [b, h]
  have hsq : circulant v * circulant v = (n : ℝ) • 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hs.eq, ZMod.card] using hh.mul_conjTranspose
  dsimp only
  intro g hg
  have h := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℝ ↦ M g 0) hsq
  simp only [Matrix.mul_apply, circulant_apply, sub_zero, Matrix.smul_apply,
    one_apply_ne hg, smul_zero] at h
  have he (t : ZMod n) : v (g - t) * v t =
      ((1 - 2 * b t - 2 * b (g - t) + 4 * (b t * b (g - t)) : ℤ) : ℝ) := by
    rw [hv (g - t), hv t]; push_cast; ring
  simp_rw [he] at h
  have h' : ∑ t, (1 - 2 * b t - 2 * b (g - t) + 4 * (b t * b (g - t))) = 0 := by
    exact_mod_cast h
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one] at h'
  rw [show (∑ i, b (g - i)) = ∑ i, b i from (Equiv.subLeft g).sum_comp b] at h'
  change (n : ℤ) - 4 * ∑ t, b t + 4 * ∑ t, b t * b (g - t) = 0
  linarith

private lemma half_turn_agreement (v : ZMod n → ℝ) (hh : (circulant v).IsHadamard)
    (hs : (circulant v).IsSymm) {m : ℕ} (hn : n = m + m) (hm : 0 < m) (hn1 : 1 < n) :
    ∀ r : ZMod n, r ≠ 0 → r ≠ (m : ZMod n) → v (r + m) = v r := by
  let b (t : ZMod n) : ℤ := if v t = -1 then 1 else 0
  let c (t : ZMod n) : ZMod 2 := b t
  have hc := equal_convolutions v hh hs
  have ho : (1 : ZMod n) ≠ 0 := fun h ↦ by
    have := congrArg ZMod.val h; rw [ZMod.val_one'' (Ne.symm hn1.ne), ZMod.val_zero] at this; omega
  obtain ⟨hzero, hodd⟩ := double_fibres hn hm hn1
  have hconv (g : ZMod n) (hg : g ≠ 0) : ∑ t, c t * c (g - t) = 0 := by
    have h₁ := hc 1 ho
    have h₂ := hc g hg
    change (n : ℤ) - 4 * ∑ t, b t + 4 * ∑ t, b t * b (1 - t) = 0 at h₁
    change (n : ℤ) - 4 * ∑ t, b t + 4 * ∑ t, b t * b (g - t) = 0 at h₂
    have eq : ∑ t, b t * b (g - t) = ∑ t, b t * b (1 - t) := by omega
    have eq' := congrArg (fun a : ℤ ↦ (a : ZMod 2)) eq
    push_cast at eq'
    change (∑ t, c t * c (g - t)) = ∑ t, c t * c (1 - t) at eq'
    rw [eq', convolution_mod_two]
    simp [hodd]
  have hmv : (m : ZMod n).val = m := ZMod.val_natCast_of_lt (by omega)
  have hm0 : (m : ZMod n) ≠ 0 := by intro h; rw [h, ZMod.val_zero] at hmv; omega
  intro r hr hrm
  have h := hconv (r + r) (fun e ↦ ((hzero r).mp e).elim hr hrm)
  rw [convolution_mod_two] at h
  have hfix (t : ZMod n) : t + t = r + r ↔ t = r ∨ t = r + m := by
    have he : t + t = r + r ↔ (t - r) + (t - r) = 0 := by
      rw [show (t - r) + (t - r) = (t + t) - (r + r) by abel, sub_eq_zero]
    rw [he, hzero, sub_eq_zero, sub_eq_iff_eq_add, add_comm (m : ZMod n)]
  have hnrm : r ≠ r + m := by simpa using hm0
  have hsplit (t : ZMod n) : (if t + t = r + r then c t else 0) =
      (if t = r then c t else 0) + (if t = r + m then c t else 0) := by
    by_cases ht : t = r
    · subst t; simp [hnrm]
    · by_cases ht' : t = r + m <;> simp [hfix, ht, ht', hm0]
  simp_rw [hsplit] at h
  rw [sum_add_distrib] at h
  simp only [sum_ite_eq', mem_univ, ite_true] at h
  have hv (x : ZMod n) : v x = 1 ∨ v x = -1 := by
    simpa only [circulant_apply, sub_zero] using
      Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hh.apply_mem x 0)
  rcases hv r with h₁ | h₁ <;> rcases hv (r + m) with h₂ | h₂ <;>
    first | exact h₂.trans h₁.symm | norm_num [b, c, h₁, h₂] at h

private lemma necessary_order {v : ZMod n → ℝ}
    (hh : (circulant v).IsHadamard) (hs : (circulant v).IsSymm) : n = 1 ∨ n = 4 := by
  by_cases h1 : n = 1
  · exact Or.inl h1
  right
  have hn1 : 1 < n := by have := NeZero.ne n; omega
  have ho : (1 : ZMod n) ≠ 0 := fun h ↦ by
    have := congrArg ZMod.val h; rw [ZMod.val_one'' h1, ZMod.val_zero] at this; omega
  have he := equal_convolutions v hh hs 1 ho
  have hd : 4 ∣ n := by omega
  let m := n / 2
  have hn : n = m + m := by dsimp [m]; omega
  have hm : 0 < m := by omega
  have hmv : (m : ZMod n).val = m := ZMod.val_natCast_of_lt (by omega)
  have hm0 : (m : ZMod n) ≠ 0 := by intro h; rw [h, ZMod.val_zero] at hmv; omega
  have hmneg : -(m : ZMod n) = m := by
    apply neg_eq_iff_add_eq_zero.mpr; rw [← Nat.cast_add, ← hn, ZMod.natCast_self]
  have ha := half_turn_agreement v hh hs hn hm hn1
  have hsym := circulant_isSymm_iff.mp hs
  have hsq : circulant v * circulant v = (n : ℝ) • 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hs.eq, ZMod.card] using hh.mul_conjTranspose
  have h := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℝ ↦ M m 0) hsq
  simp only [Matrix.mul_apply, circulant_apply, sub_zero, Matrix.smul_apply,
    one_apply_ne hm0, smul_zero] at h
  have hv (t : ZMod n) : v t = 1 ∨ v t = -1 := by
    simpa only [circulant_apply, sub_zero] using
      Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hh.apply_mem t 0)
  -- Only positions zero and m can contribute -1 instead of +1 to the half-turn row pairing.
  have hbound (t : ZMod n) : (1 : ℝ) - (if t = 0 then 2 else 0) - (if t = m then 2 else 0) ≤
      v (m - t) * v t := by
    by_cases ht : t = 0 ∨ t = m
    · rcases ht with rfl | rfl <;> simp only [sub_zero, sub_self, ite_true, ite_eq_right hm0,
        ite_eq_right (Ne.symm hm0), sub_zero] <;> rcases hv 0 with h₀ | h₀ <;>
        rcases hv m with hₘ | hₘ <;> norm_num [h₀, hₘ]
    · push Not at ht
      rw [show (m : ZMod n) - t = -(t + m) by rw [neg_add_rev, hmneg]; abel,
        hsym, ha t ht.1 ht.2]
      rcases hv t with h | h <;> norm_num [h, ht.1, ht.2]
  have htotal := sum_le_sum (s := univ) (fun t _ ↦ hbound t)
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, h] at htotal
  have hn4 : n ≤ 4 := by exact_mod_cast (show (n : ℝ) ≤ 4 by linarith)
  omega

private lemma order_four_witness :
    let v := fun t : ZMod 4 ↦ if t = 0 then (-1 : ℝ) else 1
    (circulant v).IsSymm ∧ (circulant v).IsHadamard := by
  let v := fun t : ZMod 4 ↦ if t = 0 then (-1 : ℝ) else 1
  change (circulant v).IsSymm ∧ (circulant v).IsHadamard
  refine ⟨circulant_isSymm_iff.mpr (fun t ↦ by simp [v]), ?_⟩
  apply IsHadamard.of_mul_conjTranspose
  · intro i j; apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    change (if i - j = 0 then (-1 : ℝ) else 1) = 1 ∨ _
    by_cases h : i - j = 0 <;> simp [v, h]
  · let J : Matrix (ZMod 4) (ZMod 4) ℝ := of fun _ _ ↦ 1
    have hJ : J * J = (4 : ℝ) • J := by
      ext i j; change (∑ _ : ZMod 4, (1 : ℝ) * 1) = 4 * 1; simp
    have H : circulant v = J - (2 : ℝ) • 1 := by
      ext i j; by_cases h : i = j <;> norm_num [J, v, one_apply, sub_eq_zero, h]
    rw [conjTranspose_eq_transpose_of_trivial, (circulant_isSymm_iff.mpr (fun t ↦ by simp [v])).eq,
      H, sub_mul, mul_sub, mul_sub, hJ]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_smul, ZMod.card]
    module
  · norm_num [ZMod.card, isRegular_iff_ne_zero]

/-- **Orders of symmetric real circulant Hadamard matrices.**
For a positive integer $n$, there is a real symmetric circulant Hadamard matrix of order $n$
if and only if $n=1$ or $n=4$. The whole matrix is circulant, with entries $H_{ij}=v(i-j)$.

Source: R. Craigen and H. Kharaghani, *On the Nonexistence of Hermitian Circulant Complex
Hadamard Matrices*, Australasian Journal of Combinatorics 7 (1993), 225–227, §1, Theorem 1,
Lemma 2 and the examples preceding Theorem 1, pp. 225–226
(https://ajc.maths.uq.edu.au/pdf/7/ocr-ajc-v7-p225.pdf), for the real symmetric case. -/
theorem exists_symmetric_circulant_isHadamard_iff :
    (∃ v : ZMod n → ℝ, (circulant v).IsSymm ∧ (circulant v).IsHadamard) ↔ n = 1 ∨ n = 4 := by
  constructor
  · rintro ⟨v, hs, hh⟩; exact necessary_order hh hs
  · rintro (rfl | rfl)
    · refine ⟨fun _ ↦ 1, circulant_isSymm_iff.mpr (by simp), ?_⟩
      constructor
      · intro _ _; simp
      · ext i j; simp [Matrix.mul_apply, Subsingleton.elim i j]
      · ext i j; simp [Matrix.mul_apply, Subsingleton.elim i j]
    · exact ⟨_, order_four_witness⟩

end Matrix
