/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Positivity of generalized Vandermonde determinants

If `d` is a strictly increasing sequence of `p` natural numbers and `0 < y 0 < ⋯ < y (p - 1)` are
real numbers, the determinant of the matrix `(y j ^ d i)` is positive (`det_pow_pos`).
-/

noncomputable section

open Polynomial Matrix

namespace SecantConjecture

lemma signVariations_lt_card (P : ℝ[X]) (hP : P ≠ 0) : P.signVariations < P.support.card := by
  induction hn : P.support.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  have h1 := signVariations_le_eraseLead_succ (P := P)
  by_cases h0 : P.eraseLead = 0
  · have h2 : P.support.card ≤ 1 := card_support_le_one_of_eraseLead_eq_zero h0
    have h3 : 0 < P.support.card := Finset.card_pos.mpr (nonempty_support_iff.mpr hP)
    have h4 : P = monomial P.natDegree P.leadingCoeff := by
      have := P.eraseLead_add_monomial_natDegree_leadingCoeff
      rw [h0, zero_add] at this; exact this.symm
    rw [h4, signVariations_monomial]
    omega
  · have h2 := eraseLead_support_card_lt hP
    have h3 := ih _ (by omega) P.eraseLead h0 rfl
    omega

/-- If `d` is strictly increasing and `0 < y 0 < ⋯ < y (p - 1)`, then `0 < det (y j ^ d i)`. -/
public theorem det_pow_pos {p : ℕ} (d : Fin p → ℕ) (hd : StrictMono d) (y : Fin p → ℝ)
    (hy0 : ∀ j, 0 < y j) (hy : StrictMono y) :
    0 < (Matrix.of fun i j : Fin p => y j ^ d i).det := by
  induction p with
  | zero => simp
  | succ p ih =>
    set c : Fin (p + 1) → ℝ := fun i => (-1) ^ ((i : ℕ) + p) *
      (Matrix.of fun (a b : Fin p) => y b.castSucc ^ d (i.succAbove a)).det with hc
    set F : ℝ[X] := ∑ i, C (c i) * X ^ d i with hF
    have hFeval : ∀ u, F.eval u =
        (Matrix.of fun i j : Fin (p + 1) => (Fin.snoc (fun b : Fin p => y b.castSucc) u :
          Fin (p + 1) → ℝ) j ^ d i).det := by
      intro u
      rw [Matrix.det_succ_column _ (Fin.last p), hF, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X, hc, of_apply, Fin.snoc_last, Fin.val_last]
      rw [mul_right_comm]
      congr 2
      ext a b
      simp [Fin.succAbove_last]
    have hclast : 0 < c (Fin.last p) := by
      have := ih (fun a => d a.castSucc) (fun a b h => hd (Fin.castSucc_lt_castSucc_iff.mpr h))
        (fun b => y b.castSucc) (fun b => hy0 _) (fun a b h =>
          hy (Fin.castSucc_lt_castSucc_iff.mpr h))
      simp only [hc, Fin.val_last, Fin.succAbove_last]
      rw [← two_mul, pow_mul]
      simpa using this
    have hcoeff : F.coeff (d (Fin.last p)) = c (Fin.last p) := by
      rw [hF, finsetSum_coeff, Finset.sum_eq_single (Fin.last p)]
      · simp
      · intro b _ hb
        rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hb (hd.injective h).symm)]
      · simp
    have hF0 : F ≠ 0 := by
      intro h; rw [h, coeff_zero] at hcoeff; exact hclast.ne hcoeff
    have hdeg : F.natDegree = d (Fin.last p) := by
      apply le_antisymm
      · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
        exact (natDegree_C_mul_X_pow_le _ _).trans (hd.monotone (Fin.le_last i))
      · exact le_natDegree_of_ne_zero (by rw [hcoeff]; exact hclast.ne')
    have hlc : 0 < F.leadingCoeff := by rw [leadingCoeff, hdeg, hcoeff]; exact hclast
    have hsupp : F.support.card ≤ p + 1 := by
      have h1 : F.support ⊆ Finset.univ.image d := by
        intro k hk
        rw [mem_support_iff, hF, finsetSum_coeff] at hk
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        rw [coeff_C_mul_X_pow] at hi
        have : k = d i := by by_contra h; exact hi (ite_eq_right h)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, this.symm⟩
      calc F.support.card ≤ (Finset.univ.image d).card := Finset.card_le_card h1
        _ ≤ (Finset.univ : Finset (Fin (p + 1))).card := Finset.card_image_le
        _ = p + 1 := by simp
    have hroots : ∀ b : Fin p, F.eval (y b.castSucc) = 0 := by
      intro b
      rw [hFeval]
      apply Matrix.det_zero_of_column_eq (Fin.castSucc_lt_last b).ne
      intro a; simp
    have hmain : F.eval (y (Fin.last p)) = (Matrix.of fun i j : Fin (p + 1) => y j ^ d i).det := by
      rw [hFeval]
      congr 1
      ext i j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    rw [← hmain]
    by_contra hneg
    push Not at hneg
    -- a further root beyond `y_p`
    obtain ⟨r, hr1, hr2⟩ : ∃ r, y (Fin.last p) ≤ r ∧ F.eval r = 0 := by
      have hdeg0 : 0 < F.degree := by
        rw [← natDegree_pos_iff_degree_pos]
        by_contra h0
        have h1 := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
        rw [h1, eval_C] at hneg
        rw [leadingCoeff, Nat.eq_zero_of_not_pos h0] at hlc
        exact absurd hneg (not_le.mpr hlc)
      have ht := tendsto_atTop_of_leadingCoeff_nonneg (P := F) hdeg0 hlc.le
      obtain ⟨M, hM1, hM2⟩ := ((ht.eventually_ge_atTop 0).and
        (Filter.eventually_ge_atTop (y (Fin.last p)))).exists
      obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc hM2 F.continuous.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (F.eval (y (Fin.last p))) (F.eval M) from ⟨hneg, hM1⟩)
      exact ⟨r, hr.1, hr'⟩
    have hcount : p + 1 ≤ F.roots.countP (0 < ·) := by
      set s : Fin (p + 1) → ℝ := Fin.snoc (fun b : Fin p => y b.castSucc) r with hs
      have hsmono : StrictMono s := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        rcases Nat.lt_or_ge ((i : ℕ) + 1) p with h | h
        · have h1 : i.succ = (⟨i + 1, h⟩ : Fin p).castSucc := by ext; simp
          rw [h1, hs, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hy (by rw [Fin.lt_def]; simp)
        · have h1 : i.succ = Fin.last p := by ext; simp; omega
          rw [h1, hs, Fin.snoc_castSucc, Fin.snoc_last]
          exact (hy (Fin.castSucc_lt_last i)).trans_le hr1
      have h1 : Finset.univ.image s ⊆ (F.roots.filter (0 < ·)).toFinset := by
        intro t ht
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        rw [Multiset.mem_toFinset, Multiset.mem_filter, mem_roots hF0, IsRoot]
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [hs, Fin.snoc_last]; exact ⟨hr2, (hy0 _).trans_le hr1⟩
        · rw [hs, Fin.snoc_castSucc]; exact ⟨hroots i, hy0 _⟩
      calc p + 1 = (Finset.univ.image s).card := by
            rw [Finset.card_image_of_injective _ hsmono.injective]; simp
        _ ≤ (F.roots.filter (0 < ·)).toFinset.card := Finset.card_le_card h1
        _ ≤ (F.roots.filter (0 < ·)).card := Multiset.toFinset_card_le _
        _ = F.roots.countP (0 < ·) := (Multiset.countP_eq_card_filter _ _).symm
    have h1 := roots_countP_pos_le_signVariations (P := F)
    have h2 := signVariations_lt_card F hF0
    omega

end SecantConjecture
