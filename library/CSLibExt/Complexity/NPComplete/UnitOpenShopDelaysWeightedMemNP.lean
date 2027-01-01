/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopDelaysWeightedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# NP membership for the two-machine unit open shop with delays and weights

A certificate lists the two start times of each job in input order. The verifier checks delays
and machine conflicts for positive-weight jobs and sums the weighted completion times directly.
In a schedule meeting the budget, each start of a positive-weight job is at most the budget.
We can record zeros for the other jobs and schedule them later without changing the cost.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open UnitFlowShopDelaysWeighted (UnitFlowShopDelaysWeightedInstance WellFormed)

-- Pair the input (delay, weight) with the proposed starts on machines 0 and 1.
private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ)

private def job (p : Row) : Bool :=
  decide (p.1.2 = 0) || decide (p.2.1 + 1 + p.1.1 ≤ p.2.2) ||
    decide (p.2.2 + 1 + p.1.1 ≤ p.2.1)

private def separate (p q : Row) : Bool :=
  decide (p.1.2 = 0) || decide (q.1.2 = 0) ||
    (!decide (p.2.1 = q.2.1) && !decide (p.2.2 = q.2.2))

private def cost (p : Row) := p.1.2 * (max p.2.1 p.2.2 + 1)

private def verify (z : UnitFlowShopDelaysWeightedInstance × List (ℕ × ℕ)) : Bool :=
  let rows := z.1.1.zip z.2
  decide (z.2.length = z.1.1.length) && rows.all job &&
    decide (rows.Pairwise fun p q => separate p q = true) &&
    decide ((rows.map cost).sum ≤ z.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip in
private theorem verify_poly : PolyRaw verify := by
  unfold verify
  refine PolyRaw.and_comp (PolyRaw.and_comp (PolyRaw.and_comp ?_ ?_) ?_) ?_
  · fun_prop
  · unfold job
    fun_prop
  · refine PolyRaw.listPairwise (R := fun _ => separate) (by fun_prop) ?_
    unfold separate
    fun_prop
  · unfold cost
    simp only [max_def]
    fun_prop

private theorem verify_ofFn (i : UnitFlowShopDelaysWeightedInstance)
    (r : Fin i.1.length → ℕ × ℕ) :
    verify (i, List.ofFn r) = true ↔
      (∀ j, (i.1.get j).2 = 0 ∨ (r j).1 + 1 + (i.1.get j).1 ≤ (r j).2 ∨
        (r j).2 + 1 + (i.1.get j).1 ≤ (r j).1) ∧
      (∀ ⦃j k⦄, j < k → (i.1.get j).2 = 0 ∨ (i.1.get k).2 = 0 ∨
        (r j).1 ≠ (r k).1 ∧ (r j).2 ≠ (r k).2) ∧
      ∑ j, (i.1.get j).2 * (max (r j).1 (r j).2 + 1) ≤ i.2 := by
  have hz : i.1.zip (List.ofFn r) = List.ofFn fun j => (i.1.get j, r j) := by
    apply List.ext_getElem <;> simp
  simp only [verify, hz, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, List.forall_mem_ofFn_iff, decide_eq_true_eq, List.pairwise_ofFn,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, job, separate, cost, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, or_assoc, and_assoc]

/-! ### Soundness, including arbitrary delays on the jobs of weight zero -/

private theorem fill_zero {n : ℕ} (d w x y : Fin n → ℕ)
    (hd : ∀ j, w j ≠ 0 → x j + 1 + d j ≤ y j ∨ y j + 1 + d j ≤ x j)
    (hs : ∀ j k, j ≠ k → w j ≠ 0 → w k ≠ 0 → x j ≠ x k ∧ y j ≠ y k) :
    ∃ σ : Fin 2 → Fin n → ℕ,
      UnitOpenShopTransportationDelays.IsUnitOpenShopScheduleWithDelays d σ ∧
      ∀ j, w j * (max (σ 0 j) (σ 1 j) + 1) = w j * (max (x j) (y j) + 1) := by
  -- A exceeds every start and delay. Put the uncharged jobs at A + j and 2A + j.
  let A := (∑ j, (x j + y j + d j)) + 1
  have bound (j : Fin n) : x j + y j + d j < A := Nat.lt_succ_of_le
    (Finset.single_le_sum (f := fun i => x i + y i + d i) (by intros; omega) (Finset.mem_univ j))
  let σ := fun (m : Fin 2) (j : Fin n) => if w j = 0 then A + m.val * A + j.val
    else if m = 0 then x j else y j
  have delay (j : Fin n) : σ 0 j + 1 + d j ≤ σ 1 j ∨ σ 1 j + 1 + d j ≤ σ 0 j := by
    by_cases h : w j = 0
    · have := bound j
      simp [σ, h]; omega
    · simpa [σ, h] using hd j h
  refine ⟨σ, ⟨⟨?_, ?_, ?_⟩, delay⟩, ?_⟩
  · intro m j k e
    have bj := bound j
    have bk := bound k
    by_contra hne
    by_cases hj : w j = 0 <;> by_cases hk : w k = 0
    · apply hne
      apply Fin.ext
      simpa [σ, hj, hk] using e
    · simp [σ, hj, hk] at e; split at e <;> omega
    · simp [σ, hj, hk] at e; split at e <;> omega
    · obtain ⟨hx, hy⟩ := hs j k hne hj hk
      simp [σ, hj, hk] at e
      split at e <;> contradiction
  · intro j a b e
    have := delay j
    change σ a j = σ b j at e
    have two (m : Fin 2) : m = 0 ∨ m = 1 := by omega
    rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;> first | rfl | omega
  · intro j k h
    exact False.elim (List.not_mem_nil h)
  · intro j
    by_cases h : w j = 0 <;> simp [σ, h]

private theorem sound (i : UnitFlowShopDelaysWeightedInstance) (rs : List (ℕ × ℕ))
    (h : verify (i, rs) = true) : UnitOpenShopDelaysWeightedFeasible i := by
  have hl : rs.length = i.1.length := by
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  let r := fun j : Fin i.1.length => rs.get (Fin.cast hl.symm j)
  have hr : rs = List.ofFn r := (List.ofFn_get rs).symm.trans (List.ofFn_congr hl rs.get)
  rw [hr, verify_ofFn] at h
  obtain ⟨hd, hs, hcost⟩ := h
  obtain ⟨σ, hσ, hw⟩ := fill_zero (fun j => (i.1.get j).1) (fun j => (i.1.get j).2)
    (fun j => (r j).1) (fun j => (r j).2) (fun j hj => (hd j).resolve_left hj) (by
      intro j k hne hj hk
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ((hs hlt).resolve_left hj).resolve_left hk
      · obtain ⟨hx, hy⟩ := ((hs hlt).resolve_left hk).resolve_left hj
        exact ⟨hx.symm, hy.symm⟩)
  exact ⟨σ, hσ, (Finset.sum_congr rfl fun j _ => hw j).trans_le hcost⟩

/-! ### Constructing short certificates -/

private theorem complete (i : UnitFlowShopDelaysWeightedInstance)
    (h : UnitOpenShopDelaysWeightedFeasible i) :
    ∃ rs, verify (i, rs) = true ∧
      (bitEncode rs).length ≤ (bitEncode i).length * (6 * (bitEncode i).length + 3) := by
  obtain ⟨σ, hσ, hcost⟩ := h
  let r := fun j => if (i.1.get j).2 = 0 then (0, 0) else (σ 0 j, σ 1 j)
  have charged (j) (hj : (i.1.get j).2 ≠ 0) : r j = (σ 0 j, σ 1 j) := ite_eq_right hj
  refine ⟨List.ofFn r, (verify_ofFn i r).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    by_cases hj : (i.1.get j).2 = 0
    · exact Or.inl hj
    · rw [charged j hj]
      exact Or.inr (hσ.2 j)
  · intro j k hjk
    by_cases hj : (i.1.get j).2 = 0
    · exact Or.inl hj
    by_cases hk : (i.1.get k).2 = 0
    · exact Or.inr (Or.inl hk)
    rw [charged j hj, charged k hk]
    exact Or.inr (Or.inr ⟨fun e => hjk.ne (hσ.1.1 0 e), fun e => hjk.ne (hσ.1.1 1 e)⟩)
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hcost
    by_cases hj : (i.1.get j).2 = 0
    · rw [hj, Nat.zero_mul, Nat.zero_mul]
    · rw [charged j hj]
  · have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    refine (PolyRaw.length_encode_list_le _ (3 * (bitEncode i).length + 1) ?_).trans
      (Nat.mul_le_mul (by rwa [List.length_ofFn]) (by omega))
    rw [List.forall_mem_ofFn_iff]
    intro j
    have hm : max (r j).1 (r j).2 ≤ i.2 := by
      by_cases hj : (i.1.get j).2 = 0
      · rw [show r j = (0, 0) from ite_eq_left hj]
        exact Nat.zero_le _
      have hc := (Finset.single_le_sum (f := fun k => (i.1.get k).2 *
        (max (σ 0 k) (σ 1 k) + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hcost
      rw [charged j hj]
      exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj)).trans hc)
    have hx := (PolyRaw.length_encode_nat_mono (max_le_iff.mp hm).1).trans
      (PolyRaw.length_encode_snd_le i)
    have hy := (PolyRaw.length_encode_nat_mono (max_le_iff.mp hm).2).trans
      (PolyRaw.length_encode_snd_le i)
    rw [PolyRaw.length_encode_prod]
    omega

/-- **OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|∑ w_i C_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopDelaysWeighted_mem_NP :
    unitOpenShopDelaysWeightedDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := UnitOpenShopDelaysWeightedFeasible)
    (polyCanonical_prod hc polyCanonical_nat) (polyDecodable_prod hd polyDecodable_nat)
    hc hd ?_ verify_poly sound (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)) ?_
  · intro x
    cases hx : bitDecode (α := UnitFlowShopDelaysWeightedInstance) x <;>
      simp [unitOpenShopDelaysWeightedDec, hx, WellFormed]
  · intro i h
    simpa using complete i h

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted
