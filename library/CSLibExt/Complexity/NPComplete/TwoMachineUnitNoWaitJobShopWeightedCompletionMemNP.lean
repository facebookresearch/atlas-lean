/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME, belongs to NP

This module proves that the two-machine unit-time no-wait job shop with total weighted completion
time belongs to NP (`twoMachineUnitNoWaitJobShopWeightedCompletion_mem_NP`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances and start times -/

-- Two jobs `((μ, n, w), S)` with their start times never use the same machine at the same time:
-- their intervals `[S, S + n)` are disjoint, or `μ + S` has different parities.
private def apart (a b : (ℕ × ℕ × ℕ) × ℕ) : Bool :=
  !decide (b.2 < a.2 + a.1.2.1) || !decide (a.2 < b.2 + b.1.2.1) ||
    !decide ((a.1.1 + a.2) % 2 = (b.1.1 + b.2) % 2)

-- The certificate is the list of the start times of the jobs' first operations.
private def check (q : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance × List ℕ) : Bool :=
  (q.1.1.all fun job => (decide (job.1 = 1) || decide (job.1 = 2)) && decide (0 < job.2.1)) &&
    decide (q.2.length = q.1.1.length) &&
    decide ((q.1.1.zip q.2).Pairwise fun a b => apart a b = true) &&
    !decide (q.1.2 < ((q.1.1.zip q.2).map fun p => p.1.2.2 * (p.2 + p.1.2.1)).sum)

/-! ### Polynomial time -/

attribute [local fun_prop] PolyRaw.listPairwise PolyRaw.listSum PolyRaw.zip BinaryNatGcd.mod2

private theorem polyCheck : PolyRaw check := by
  unfold check apart
  fun_prop

/-! ### The check on decoded data -/

section Decoded

variable {i : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance}

-- The total weighted completion time as a sum over the jobs.
private theorem cost_zip {c : List ℕ} (hl : c.length = i.1.length) :
    ((i.1.zip c).map fun p => p.1.2.2 * (p.2 + p.1.2.1)).sum = ∑ j : Fin i.1.length,
      (i.1.get j).2.2 * (c[j.1]'(j.2.trans_eq hl.symm) + (i.1.get j).2.1) := by
  rw [← Fin.sum_univ_fun_getElem]
  have hz : (i.1.zip c).length = i.1.length := by simp [hl]
  refine Fintype.sum_equiv (finCongr hz) _ _ fun j => ?_
  simp [List.getElem_zip]

private theorem apart_comm (a b : (ℕ × ℕ × ℕ) × ℕ) : apart a b = apart b a := by
  grind [apart]

private theorem check_iff (c : List ℕ) :
    check (i, c) = true ↔ WellFormed i ∧ ∃ hl : c.length = i.1.length,
      (∀ j j' : Fin i.1.length, j ≠ j' → apart (i.1.get j, c[j.1]'(j.2.trans_eq hl.symm))
        (i.1.get j', c[j'.1]'(j'.2.trans_eq hl.symm)) = true) ∧
      ∑ j : Fin i.1.length,
        (i.1.get j).2.2 * (c[j.1]'(j.2.trans_eq hl.symm) + (i.1.get j).2.1) ≤ i.2 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.pairwise_iff_getElem,
    List.getElem_zip, List.length_zip, and_assoc]
  refine and_congr Iff.rfl ⟨fun ⟨hl, hp, hk⟩ => ⟨hl, fun j j' hne => ?_, cost_zip hl ▸ hk⟩,
    fun ⟨hl, hp, hk⟩ => ⟨hl, fun j j' hj hj' hlt => hp ⟨j, by omega⟩ ⟨j', by omega⟩
      (Fin.ne_of_lt hlt), (cost_zip hl).symm ▸ hk⟩⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact hp j j' (by omega) (by omega) h
  · rw [apart_comm]
    exact hp j' j (by omega) (by omega) h

private theorem sound {c : List ℕ} (hc : check (i, c) = true) :
    WellFormed i ∧ TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible i := by
  obtain ⟨hw, hl, hp, hk⟩ := (check_iff c).mp hc
  refine ⟨hw, fun o => c[o.1.1]'(o.1.2.trans_eq hl.symm) + o.2.1, fun o o' hne hm => ?_,
    fun j k k' hk' => by simp only; omega, fun j => c[j.1]'(j.2.trans_eq hl.symm) + (i.1.get j).2.1,
    fun j k hk' => by simp only; omega, hk⟩
  obtain ⟨j, k⟩ := o
  obtain ⟨j', k'⟩ := o'
  have hk := k.2
  have hk' := k'.2
  simp only
  by_cases hj : j = j'
  · subst hj
    have : k.1 ≠ k'.1 := fun h => hne (by rw [Fin.ext h])
    omega
  · have h := hp j j' hj
    have hμ := (hw _ (List.get_mem i.1 j)).1
    have hμ' := (hw _ (List.get_mem i.1 j')).1
    simp only [apart, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
    unfold machine at hm
    simp only at hm
    split_ifs at hm <;> omega

-- Two distinct jobs of a feasible schedule never use the same machine at the same time.
private theorem apart_of_feasible {σ : Operation i → ℕ} (hw : WellFormed i)
    (h1 : ∀ o o', o ≠ o' → machine i o = machine i o' → σ o + 1 ≤ σ o' ∨ σ o' + 1 ≤ σ o)
    {S : Fin i.1.length → ℕ} (hσ : ∀ j (k : Fin (i.1.get j).2.1), σ ⟨j, k⟩ = S j + k.1)
    {j j' : Fin i.1.length} (hne : j ≠ j') : apart (i.1.get j, S j) (i.1.get j', S j') = true := by
  by_contra hna
  simp only [apart, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    not_or, not_le] at hna
  obtain ⟨⟨ha, hb⟩, hpar⟩ := hna
  have hμ := hw _ (List.get_mem i.1 j)
  have hμ' := hw _ (List.get_mem i.1 j')
  -- a common time of the two jobs
  obtain ⟨t, ht⟩ : ∃ t, S j ≤ t ∧ S j' ≤ t ∧ t < S j + (i.1.get j).2.1 ∧
      t < S j' + (i.1.get j').2.1 :=
    ⟨if S j ≤ S j' then S j' else S j, by split_ifs <;> omega⟩
  let o : Operation i := ⟨j, ⟨t - S j, by omega⟩⟩
  let o' : Operation i := ⟨j', ⟨t - S j', by omega⟩⟩
  have hm : machine i o = machine i o' := by
    unfold machine
    simp only [o, o']
    split_ifs <;> omega
  have h := h1 o o' (fun h => hne (congrArg Sigma.fst h)) hm
  rw [hσ, hσ] at h
  simp only at h
  omega

-- A feasible schedule within the bound gives start times that pass the check, all at most `K`
-- plus the total number of operations: the jobs of weight `0` are moved after `K`, one after
-- another.
private theorem complete (hw : WellFormed i)
    (hf : TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible i) :
    ∃ c : List ℕ, check (i, c) = true ∧
      ∀ s ∈ c, s ≤ i.2 + ∑ l : Fin i.1.length, (i.1.get l).2.1 := by
  obtain ⟨σ, h1, h2, C, h3, hsum⟩ := hf
  have hpos (j : Fin i.1.length) : 0 < (i.1.get j).2.1 := (hw _ (List.get_mem i.1 j)).2
  let S : Fin i.1.length → ℕ := fun j => σ ⟨j, ⟨0, hpos j⟩⟩
  have hσ (j : Fin i.1.length) (k : Fin (i.1.get j).2.1) : σ ⟨j, k⟩ = S j + k.1 := by
    obtain ⟨k, hk⟩ := k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [h2 j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, ih (by omega)]
      rfl
  have hC (j : Fin i.1.length) : C j = S j + (i.1.get j).2.1 := by
    have hj := hpos j
    rw [h3 j ⟨(i.1.get j).2.1 - 1, by omega⟩ (by simp only; omega), hσ]
    simp only
    omega
  have hle (j : Fin i.1.length) (hj : 0 < (i.1.get j).2.2) :
      S j + (i.1.get j).2.1 ≤ i.2 := by
    rw [← hC]
    calc C j ≤ (i.1.get j).2.2 * C j := Nat.le_mul_of_pos_left _ hj
      _ ≤ ∑ j, (i.1.get j).2.2 * C j :=
        Finset.single_le_sum (f := fun j => (i.1.get j).2.2 * C j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ i.2 := hsum
  -- the operations of the weight-`0` jobs before `j`
  let P : Fin i.1.length → ℕ := fun j => ∑ l : Fin i.1.length,
    if l < j ∧ (i.1.get l).2.2 = 0 then (i.1.get l).2.1 else 0
  have hP (j : Fin i.1.length) : P j ≤ ∑ l : Fin i.1.length, (i.1.get l).2.1 :=
    Finset.sum_le_sum fun l _ => by split_ifs <;> omega
  have hPlt {j j' : Fin i.1.length} (hjj : j < j') (hz : (i.1.get j).2.2 = 0) :
      P j + (i.1.get j).2.1 ≤ P j' := by
    have e : P j + (i.1.get j).2.1 = ∑ l : Fin i.1.length,
        ((if l < j ∧ (i.1.get l).2.2 = 0 then (i.1.get l).2.1 else 0) +
          if l = j then (i.1.get l).2.1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [P]
    rw [e]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hl : l = j
    · subst hl
      have h1 : ¬ (l < l ∧ (i.1.get l).2.2 = 0) := fun h => lt_irrefl l h.1
      rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left ⟨hjj, hz⟩, zero_add]
    · rw [ite_eq_right hl, add_zero]
      by_cases h : l < j ∧ (i.1.get l).2.2 = 0
      · rw [ite_eq_left h, ite_eq_left ⟨h.1.trans hjj, h.2⟩]
      · rw [ite_eq_right h]
        exact Nat.zero_le _
  let S' : Fin i.1.length → ℕ := fun j => if 0 < (i.1.get j).2.2 then S j else i.2 + P j
  refine ⟨List.ofFn S', (check_iff _).mpr ⟨hw, by simp, fun j j' hne => ?_, ?_⟩, ?_⟩
  · simp only [List.getElem_ofFn, Fin.eta]
    have happ := apart_of_feasible hw h1 hσ hne
    have hl := hle j
    have hl' := hle j'
    simp only [apart, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt] at happ ⊢
    by_cases hw1 : 0 < (i.1.get j).2.2 <;> by_cases hw2 : 0 < (i.1.get j').2.2
    · simp only [S', ite_eq_left hw1, ite_eq_left hw2]
      exact happ
    · simp only [S', ite_eq_left hw1, ite_eq_right hw2]
      have := hl hw1
      omega
    · simp only [S', ite_eq_right hw1, ite_eq_left hw2]
      have := hl' hw2
      omega
    · simp only [S', ite_eq_right hw1, ite_eq_right hw2]
      rcases lt_or_gt_of_ne hne with hjj | hjj
      · have := hPlt hjj (by omega)
        omega
      · have := hPlt hjj (by omega)
        omega
  · simp only [List.getElem_ofFn, Fin.eta]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hsum
    rw [hC]
    by_cases hj : 0 < (i.1.get j).2.2
    · simp only [S', ite_eq_left hj]
    · simp only [S', ite_eq_right hj, Nat.eq_zero_of_not_pos hj, zero_mul]
  · intro s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    simp only [S']
    split_ifs with hj
    · have := hle j hj
      omega
    · have := hP j
      omega

end Decoded

/-- **TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME, belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineUnitNoWaitJobShopWeightedCompletion_mem_NP :
    twoMachineUnitNoWaitJobShopWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  obtain ⟨q, hq⟩ := PolyRaw.length_bound
    (f := fun i : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance =>
      i.2 + (i.1.map fun job => job.2.1).sum) (by fun_prop)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn (polyCanonical_prod hn hn))) hn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd))) hd)
    (polyCanonical_list hn) (polyDecodable_list hd)
    (P := fun i => WellFormed i ∧ TwoMachineUnitNoWaitJobShopWeightedCompletionFeasible i)
    (fun x => ?_) polyCheck (fun i c => sound) (Polynomial.X * (2 * q + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := TwoMachineUnitNoWaitJobShopWeightedCompletionInstance) x <;>
      simp [twoMachineUnitNoWaitJobShopWeightedCompletionDec, h]
  · obtain ⟨c, hc, hs⟩ := complete hw hf
    have hsum : ∑ l : Fin i.1.length, (i.1.get l).2.1 = (i.1.map fun job => job.2.1).sum :=
      Fin.sum_univ_fun_getElem i.1 fun job => job.2.1
    have hlen : c.length ≤ (bitEncode i).length := ((check_iff c).mp hc).2.1.trans_le
      ((PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i))
    refine ⟨c, hc, (PolyRaw.length_encode_list_le c _ fun s h =>
      (PolyRaw.length_encode_nat_mono (hsum ▸ hs s h)).trans (hq i)).trans ?_⟩
    simpa using hlen

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion
