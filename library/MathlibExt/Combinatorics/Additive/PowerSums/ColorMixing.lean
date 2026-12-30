/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.PowerSums.WeightedArcs
import MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting ordered pairs with a prescribed sum

We square each Fourier coefficient to count sums. We use its squared norm only to
bound the error from the nonzero frequencies. Representatives in the lower half
prevent wraparound.
-/

open Finset

namespace MathlibExt.Combinatorics.Additive.PowerSums

@[expose] public noncomputable section

variable {L : ℕ} [NeZero L]

private def spec (s : Finset (ZMod L)) (m : ZMod L) : ℂ := ∑ x ∈ s, ZMod.stdAddChar (m * x)

open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted in
/-- Apply `FiniteAbelianUncertainty.sum_norm_sq_dftFun` to the indicator of `s`, indexing
characters by `AddChar.zmodAddEquiv`. -/
private theorem parseval (s : Finset (ZMod L)) :
    ∑ m : ZMod L, ‖spec s m‖ ^ 2 = (L : ℝ) * s.card := by
  let f : ZMod L → ℂ := fun x => if x ∈ s then 1 else 0
  have h := MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty.sum_norm_sq_dftFun f
  rw [← Equiv.sum_comp AddChar.zmodAddEquiv.toEquiv, ZMod.card] at h
  have hf (m : ZMod L) : dftFun f (AddChar.zmodAddEquiv.toEquiv m) = spec s m := by
    change ∑ x : ZMod L, ZMod.stdAddChar (m * x) * f x = _
    simp [f, spec]
  simp_rw [hf] at h
  simpa [f, apply_ite] using h

private theorem pairs (s : Finset (ZMod L)) (u : ZMod L) :
    (∑ m : ZMod L, spec s m ^ 2 * ZMod.stdAddChar (-(m * u))) =
    ∑ x ∈ s, ∑ y ∈ s, if x + y = u then (L : ℂ) else 0 := by
  simp only [spec, pow_two, Finset.sum_mul, Finset.mul_sum, ← AddChar.map_add_eq_mul,
    ← mul_add, ← sub_eq_add_neg, ← mul_sub]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar L), ZMod.card, sub_eq_zero, add_comm x]

private theorem diagonal (s : Finset (ZMod L)) (hs : ∀ x ∈ s, 2 * x.val < L) (u : ZMod L)
    (h : ∀ x ∈ s, ∀ y ∈ s, x + y = u → x = y) :
    ‖∑ m : ZMod L, spec s m ^ 2 * ZMod.stdAddChar (-(m * u))‖ ≤ L := by
  rw [pairs]
  let b := u.val / 2
  calc
    _ ≤ ∑ x ∈ s, ‖∑ y ∈ s, if x + y = u then (L : ℂ) else 0‖ := norm_sum_le ..
    _ ≤ ∑ x ∈ s, if x.val = b then (L : ℝ) else 0 := by
      apply sum_le_sum
      intro x hx
      have he : (∑ y ∈ s, if x + y = u then (L : ℂ) else 0) =
          if x + x = u then (L : ℂ) else 0 := by
        apply sum_eq_single_of_mem x hx
        intro y hy hne
        exact ite_eq_right (fun he => hne (h x hx y hy he).symm)
      rw [he]
      split_ifs with h₁ h₂
      · simp
      · have h₃ := hs x hx
        have hv := ZMod.val_add_of_lt (a := x) (b := x) (by omega)
        rw [h₁] at hv
        unfold b at h₂
        omega
      · simp
      · simp
    _ ≤ L := by
      by_cases hb : b < L
      · have he (x : ZMod L) : x.val = b ↔ x = (b : ZMod L) := by
          exact ⟨fun h => ZMod.val_injective L (h.trans (ZMod.val_natCast_of_lt hb).symm),
            fun h => h.symm ▸ ZMod.val_natCast_of_lt hb⟩
        simp_rw [he]
        rw [sum_ite_eq']
        split <;> simp
      · rw [sum_eq_zero (fun x _ => ite_eq_right (show x.val ≠ b by have := x.val_lt; omega))]
        positivity

private theorem fourier (k D N : ℕ) (hL : L = prog k D N) {η : ℝ}
    (hm : ∀ α : ℝ, (∑ x ∈ range (prog k D N), phase (α * x)) = 0 →
      ‖weighted k D N α‖ < η * prog k D N) (m : ZMod L) (hne : m ≠ 0) :
    ‖∑ j ∈ range N, (step k D j : ℂ) * ZMod.stdAddChar (-(m * (prog k D j : ZMod L)))‖ ≤ η * L := by
  let a := (-m).val
  have ha : (a : ZMod L) = -m := ZMod.natCast_zmod_val _
  have h₀ : ((a : ℤ) : ZMod L) ≠ 0 := by simpa [ha] using (neg_ne_zero.mpr hne)
  have hsum := interval_sum (M := L) (x := 0) (y := L) (dvd_zero _) dvd_rfl (Nat.zero_le _) (a : ℤ)
  rw [ite_eq_right h₀, mul_zero, Nat.Ico_zero_eq_range] at hsum
  have hh := hm ((a : ℤ) / (L : ℝ)) (by rw [← hL]; exact hsum)
  unfold weighted at hh
  simp_rw [phase_rat (N := L), Int.cast_natCast, ha, mul_neg, mul_comm _ m] at hh
  rw [← hL] at hh
  exact hh.le

/-- Let `L = prog k D N` be positive and `η > 0`. Suppose that whenever the phase sum
on `[0,L)` vanishes, the corresponding weighted sum has norm less than `η L`. A set `s`
of residues modulo `L` with `2 x.val < L` for each member and `|s|² > L + η L |s|` has
two distinct members whose representatives sum to `prog k D j` for some `j < N`. -/
theorem find_pair (k D N : ℕ) (hL : L = prog k D N) {η : ℝ} (he : 0 < η)
    (hm : ∀ α : ℝ, (∑ x ∈ range (prog k D N), phase (α * x)) = 0 →
      ‖weighted k D N α‖ < η * prog k D N) (s : Finset (ZMod L))
    (hs : ∀ x ∈ s, 2 * x.val < L) (hc : L + η * L * s.card < (s.card : ℝ) ^ 2) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ∃ j < N, x.val + y.val = prog k D j := by
  by_contra! h
  let F := fun m : ZMod L => (spec s m) ^ 2 *
    ∑ j ∈ range N, (step k D j : ℂ) * ZMod.stdAddChar (-(m * (prog k D j : ZMod L)))
  have he (j : ℕ) (hj : j < N) : prog k D j < L := hL.symm ▸ prog_inc k D hj
  have hmass : (∑ j ∈ range N, (step k D j : ℝ)) = L := by
    have aux (j) : (step k D j : ℝ) = (prog k D (j + 1) : ℝ) - prog k D j :=
      Nat.cast_sub ((prog_inc k D) (Nat.lt_succ_self j)).le
    simp_rw [aux]
    rw [sum_range_sub (fun j => (prog k D j : ℝ)), prog_zero, Nat.cast_zero, sub_zero, hL]
  have hsum : ‖∑ m, F m‖ ≤ (L : ℝ) * L := by
    unfold F
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    have eq (j : ℕ) : (∑ m, spec s m ^ 2 * ((step k D j : ℂ) *
        ZMod.stdAddChar (-(m * (prog k D j : ZMod L))))) = (step k D j : ℂ) *
        ∑ m, spec s m ^ 2 * ZMod.stdAddChar (-(m * (prog k D j : ZMod L))) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    simp_rw [eq]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ j ∈ range N, (step k D j : ℝ) * L := by
        apply sum_le_sum
        intro j hj
        rw [norm_mul, Complex.norm_natCast]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply diagonal s hs
        intro x hx y hy hu
        by_contra hxy
        have hx' := hs _ hx
        have hy' := hs _ hy
        have hv := ZMod.val_add_of_lt (a := x) (b := y) (by omega)
        rw [hu, ZMod.val_natCast_of_lt (he j (mem_range.mp hj))] at hv
        exact h _ hx _ hy hxy j (mem_range.mp hj) hv.symm
      _ = _ := by rw [← sum_mul, hmass]
  have hrest : ‖∑ m ∈ univ.erase 0, F m‖ ≤ η * L * ((L : ℝ) * s.card) := by
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ m ∈ univ.erase 0, η * L * ‖spec s m‖ ^ 2 := by
        refine sum_le_sum fun m hm' => ?_
        rw [mul_comm (η * L)]
        unfold F
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (fourier k D N hL hm m (mem_erase.mp hm').1) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum, ← parseval s]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (erase_subset ..)
          (fun _ _ _ => sq_nonneg _)) (by positivity)
  have h0 : ‖F 0‖ = (s.card : ℝ) ^ 2 * L := by
    have hsum' : (∑ j ∈ range N, (step k D j : ℂ)) = L := by exact_mod_cast hmass
    simp [F, spec, hsum']
  have hmain := norm_sub_le (∑ m, F m) (∑ m ∈ univ.erase 0, F m)
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod L)), add_sub_cancel_left, h0,
    sum_erase_add _ _ (mem_univ (0 : ZMod L))] at hmain
  have hpos : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  linarith [mul_lt_mul_of_pos_right hc hpos]

end

end MathlibExt.Combinatorics.Additive.PowerSums
