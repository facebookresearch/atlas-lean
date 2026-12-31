/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDateDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Weighted earliness-tardiness about a common due date is in NP

This module proves `weightedEarlinessTardinessCommonDueDate_mem_NP`.

The certificate lists one start time per job. The check on decoded data tests that the instance is
well formed, that distinct jobs do not overlap, and that the total weighted deviation from the due
date `d` is at most the bound `K`. Jobs of weight zero can be moved after every job of positive
weight, so a well-formed feasible instance with `n` jobs has a schedule of total weighted
deviation at most `K` in which every job completes by `d + K + n * d`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le)

-- The certificate `c` lists the start times of the jobs; a missing entry is read as `0`, and
-- entries past the last job are ignored. The processing times must be positive with sum at most
-- `d`, two distinct jobs must not overlap, and the total weighted deviation, with `|C - d|` written
-- as `(C - d) + (d - C)` in truncated subtraction, must be at most `K`.
private def check : WeightedEarlinessTardinessCommonDueDateInstance × List ℕ → Bool
  | ((js, d, K), c) =>
    (js.all fun job => decide (0 < job.1)) && decide ((js.map Prod.fst).sum ≤ d) &&
    ((List.range js.length).all fun j => (List.range js.length).all fun k =>
      decide (j = k) || decide (c.getD j 0 + (js.getD j (0, 0)).1 ≤ c.getD k 0) ||
        decide (c.getD k 0 + (js.getD k (0, 0)).1 ≤ c.getD j 0)) &&
    decide (((List.range js.length).map fun j => (js.getD j (0, 0)).2 *
      ((c.getD j 0 + (js.getD j (0, 0)).1 - d) + (d - (c.getD j 0 + (js.getD j (0, 0)).1)))).sum
        ≤ K)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

private theorem natAbs_sub (c d : ℕ) : ((c : ℤ) - d).natAbs = (c - d) + (d - c) := by
  omega

-- The check passes exactly when the instance is well formed and the listed start times are a
-- schedule of total weighted deviation at most the bound.
private theorem check_iff (i : WeightedEarlinessTardinessCommonDueDateInstance) (c : List ℕ) :
    check (i, c) = true ↔ WellFormed i ∧
      (∀ j k : Fin i.1.length, j ≠ k →
        c.getD j 0 + (i.1.get j).1 ≤ c.getD k 0 ∨ c.getD k 0 + (i.1.get k).1 ≤ c.getD j 0) ∧
      ∑ j : Fin i.1.length, (i.1.get j).2 *
        (((c.getD j 0 + (i.1.get j).1 : ℕ) : ℤ) - i.2.1).natAbs ≤ i.2.2 := by
  obtain ⟨js, d, K⟩ := i
  have hget (j : Fin js.length) : js.getD j (0, 0) = js.get j := List.getD_eq_getElem _ _ j.2
  have hsum : ((List.range js.length).map fun j => (js.getD j (0, 0)).2 *
      ((c.getD j 0 + (js.getD j (0, 0)).1 - d) + (d - (c.getD j 0 + (js.getD j (0, 0)).1)))).sum =
      ∑ j : Fin js.length, (js.get j).2 *
        (((c.getD j 0 + (js.get j).1 : ℕ) : ℤ) - d).natAbs := by
    refine (Finset.sum_range _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hget, natAbs_sub]
  simp only [check, hsum, WellFormed, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_range, and_assoc, or_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun h j k hjk => ?_, fun h j hj k hk => ?_⟩
  · have := h j j.2 k k.2
    rw [hget, hget] at this
    exact this.resolve_left fun he => hjk (Fin.ext he)
  · by_cases hjk : j = k
    · exact Or.inl hjk
    · have := h ⟨j, hj⟩ ⟨k, hk⟩ fun he => hjk (congrArg Fin.val he)
      rw [← hget, ← hget] at this
      exact Or.inr this

private theorem normalize {i : WeightedEarlinessTardinessCommonDueDateInstance}
    (hw : WellFormed i) (hf : WeightedEarlinessTardinessCommonDueDateFeasible i) :
    ∃ S : Fin i.1.length → ℕ,
      (∀ j k, j ≠ k → S j + (i.1.get j).1 ≤ S k ∨ S k + (i.1.get k).1 ≤ S j) ∧
      ∑ j, (i.1.get j).2 * (((S j + (i.1.get j).1 : ℕ) : ℤ) - i.2.1).natAbs ≤ i.2.2 ∧
      ∀ t, S t + (i.1.get t).1 ≤ i.2.1 + i.2.2 + i.1.length * i.2.1 := by
  obtain ⟨S, hs, hc⟩ := hf
  have hp (t : Fin i.1.length) : (i.1.get t).1 ≤ i.2.1 :=
    (List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem i.1 t))).trans hw.2
  have hpos (t : Fin i.1.length) (h : 0 < (i.1.get t).2) :
      S t + (i.1.get t).1 ≤ i.2.1 + i.2.2 := by
    have h₁ := (Finset.single_le_sum
      (f := fun j => (i.1.get j).2 * (((S j + (i.1.get j).1 : ℕ) : ℤ) - i.2.1).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hc
    have h₂ := Int.le_natAbs (a := ((S t + (i.1.get t).1 : ℕ) : ℤ) - i.2.1)
    generalize (((S t + (i.1.get t).1 : ℕ) : ℤ) - i.2.1).natAbs = e at h₁ h₂
    have h₃ : e ≤ (i.1.get t).2 * e := Nat.le_mul_of_pos_left _ h
    omega
  have hstep (t : Fin i.1.length) (k : ℕ) (hk : t.val < k) :
      t.val * i.2.1 + (i.1.get t).1 ≤ k * i.2.1 := by
    have := Nat.mul_le_mul_right i.2.1 (show t.val + 1 ≤ k from hk)
    rw [Nat.succ_mul] at this
    have := hp t
    omega
  let T (t : Fin i.1.length) : ℕ :=
    if 0 < (i.1.get t).2 then S t else i.2.1 + i.2.2 + t.val * i.2.1
  refine ⟨T, ?_, ?_, ?_⟩
  · intro j k hjk
    by_cases hj : 0 < (i.1.get j).2 <;> by_cases hk : 0 < (i.1.get k).2
    · simpa only [T, hj, hk, ↓reduceIte] using hs j k hjk
    · simp only [T, hj, hk, ↓reduceIte]
      exact Or.inl ((hpos j hj).trans (Nat.le_add_right _ _))
    · simp only [T, hj, hk, ↓reduceIte]
      exact Or.inr ((hpos k hk).trans (Nat.le_add_right _ _))
    · simp only [T, hj, hk, ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h
      · have := hstep j k h
        exact Or.inl (by omega)
      · have := hstep k j h
        exact Or.inr (by omega)
  · refine le_trans (Finset.sum_le_sum fun t _ => ?_) hc
    by_cases h : 0 < (i.1.get t).2
    · simp only [T, h, ↓reduceIte, le_refl]
    · rw [Nat.eq_zero_of_not_pos h]
      simp
  · intro t
    by_cases h : 0 < (i.1.get t).2
    · simp only [T, h, ↓reduceIte]
      exact (hpos t h).trans (Nat.le_add_right _ _)
    · simp only [T, h, ↓reduceIte]
      have := hstep t i.1.length t.isLt
      omega

-- A well-formed feasible instance with an encoding of length `n` has a certificate that passes the
-- check and has an encoding of length at most `n (2 n + 1)`.
private theorem exists_cert (i : WeightedEarlinessTardinessCommonDueDateInstance)
    (h : WellFormed i ∧ WeightedEarlinessTardinessCommonDueDateFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1) : Polynomial ℕ).eval
        (bitEncode i).length := by
  obtain ⟨S, hs, hb, hM⟩ := normalize h.1 h.2
  have hget (t : Fin i.1.length) : (List.ofFn S).getD t 0 = S t := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨List.ofFn S, (check_iff _ _).mpr ⟨h.1, ?_⟩, ?_⟩
  · simp only [hget]
    exact ⟨hs, hb⟩
  · obtain ⟨js, d, K⟩ := i
    set n := (bitEncode (js, d, K)).length with hn
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hn
    have hjs := PolyRaw.length_le_encode_list js
    have hentry : ∀ s ∈ List.ofFn S, (bitEncode s).length ≤ n := by
      intro s hs
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hs
      rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
      have hd : (js.length + 1) * d ≤ 2 ^ (js.length + d.size) := by
        rw [pow_add]
        exact Nat.mul_le_mul Nat.lt_two_pow_self (Nat.lt_size_self d).le
      have hd' : 2 ^ (js.length + d.size) ≤ 2 ^ (n - 1) :=
        Nat.pow_le_pow_right two_pos (by omega)
      have hK : K < 2 ^ (n - 1) :=
        (Nat.lt_size_self K).trans_le (Nat.pow_le_pow_right two_pos (by omega))
      have hn' : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
      have hT := hM t
      dsimp only at hT
      rw [Nat.succ_mul] at hd
      omega
    refine (length_bitEncode_list_le hentry).trans ?_
    simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)

/-- **WEIGHTED EARLINESS-TARDINESS ABOUT A COMMON DUE DATE belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem weightedEarlinessTardinessCommonDueDate_mem_NP :
    weightedEarlinessTardinessCommonDueDateDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ WeightedEarlinessTardinessCommonDueDateFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) (polyCanonical_prod cn cn))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) (polyDecodable_prod dn dn))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check
    (fun i c h => ((check_iff i c).mp h).imp_right fun hc => ⟨fun t => c.getD t 0, hc⟩)
    _ exists_cert
  unfold weightedEarlinessTardinessCommonDueDateDec
  cases bitDecode (α := WeightedEarlinessTardinessCommonDueDateInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate
