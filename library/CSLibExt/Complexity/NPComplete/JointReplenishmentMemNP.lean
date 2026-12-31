/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JointReplenishmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# JOINT REPLENISHMENT (FINITE HORIZON) belongs to NP

The certificate is the table of orders, one row per item. The verifier compares the units ordered
with the demand up to every period, and the cost of the orders with the bound. It counts the
periods along the first demand row, so without items it runs through no period, however large the
binary horizon is.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JointReplenishment

open BitstringEncoding Finset Cslib.Complexity.PolynomialEncoding FrameLoop PolyRaw

/-! ### The check on decoded data -/

-- The order of item `a` in period `t` in the table `c`; a missing entry is read as `0`.
private def order (c : List (List ℕ)) (a t : ℕ) : ℕ := (c.getD a []).getD t 0

-- The sum of `f s` over the positions `s` of the list `l` with `s ≤ t`.
private def upTo (l : List ℕ) (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((List.range l.length).map fun s => if s ≤ t then f s else 0).sum

-- The cost of the orders in `c` when the periods are the positions of the list `l`.
private def cost (i : JointReplenishmentInstance) (l : List ℕ) (c : List (List ℕ)) : ℕ :=
  ((List.range l.length).map fun t =>
    if (List.range i.2.1.length).any fun a => !decide (order c a t = 0) then i.2.2.2.2.1
    else 0).sum +
  ((List.range i.2.1.length).map fun a => ((List.range l.length).map fun t =>
    if order c a t = 0 then 0 else minorCost i a).sum).sum +
  ((List.range i.2.1.length).map fun a => ((List.range l.length).map fun t =>
    holdingCost i a * (upTo l (order c a) t - upTo l (demand i a) t)).sum).sum

-- The check of a table of orders, with the positions of the first demand row as the periods. The
-- instance must be well formed, the orders of each item must cover its demand up to every period,
-- and the cost of the orders must be at most the bound.
private def check (z : JointReplenishmentInstance × List (List ℕ)) : Bool :=
  (z.1.2.1.all fun r => decide (r.length = z.1.1)) &&
  decide (z.1.2.2.1.length = z.1.2.1.length) && decide (z.1.2.2.2.1.length = z.1.2.1.length) &&
  ((List.range z.1.2.1.length).all fun a => (List.range (z.1.2.1.headD []).length).all fun t =>
    decide (upTo (z.1.2.1.headD []) (demand z.1 a) t ≤ upTo (z.1.2.1.headD []) (order z.2 a) t)) &&
  decide (cost z.1 (z.1.2.1.headD []) z.2 ≤ z.1.2.2.2.2.2)

attribute [local fun_prop] le listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check cost upTo order demand minorCost holdingCost
  fun_prop

private theorem sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j := Finset.sum_range f

-- A table passes the check exactly when the instance is well formed and the plan that the table
-- lists meets every demand without backlogging and costs at most the bound.
private theorem check_iff (i : JointReplenishmentInstance) (c : List (List ℕ)) :
    check (i, c) = true ↔ WellFormed i ∧
      (∀ a t, demanded i a t ≤ ordered i (fun a t => order c a t) a t) ∧
      planCost i (fun a t => order c a t) ≤ i.2.2.2.2.2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.all_eq_true, WellFormed]
  refine and_congr_right fun h => and_congr_right fun _ => and_congr_right fun _ => ?_
  obtain ⟨T, _ | ⟨d, ds⟩, hs, ks, K, B⟩ := i
  · have : IsEmpty (Fin (numItems (T, [], hs, ks, K, B))) := Fin.isEmpty
    simp [cost, planCost]
  obtain rfl : d.length = T := h d (by simp)
  simp only [cost, upTo, sum_map_range, planCost, ordered, demanded, sum_filter, List.headD_cons,
    List.any_eq_true, List.mem_range, Fin.forall_iff, Fin.exists_iff, numItems, Fin.le_def, ite_not,
    Bool.not_eq_true', decide_eq_false_iff_not, exists_prop, ne_eq]
  congr!

/-! ### Certificates of feasible instances -/

-- Every feasible instance has a plan whose orders are at most the total demand for their item:
-- cutting larger orders to that demand leaves no demand unmet and does not raise the cost.
private theorem exists_capped {i : JointReplenishmentInstance} (h : JointReplenishmentFeasible i) :
    ∃ x : Fin (numItems i) → Fin i.1 → ℕ, (∀ a t, demanded i a t ≤ ordered i x a t) ∧
      planCost i x ≤ i.2.2.2.2.2 ∧ ∀ a t, x a t ≤ ∑ s : Fin i.1, demand i a s := by
  obtain ⟨x, hx, hc⟩ := h
  refine ⟨fun a t => min (x a t) (∑ s : Fin i.1, demand i a s), fun a t => ?_, le_trans ?_ hc,
    fun _ _ => min_le_right _ _⟩
  · by_cases h : ∃ s ≤ t, ∑ s : Fin i.1, demand i a s ≤ x a s
    · obtain ⟨s, hs, h⟩ := h
      refine (sum_le_sum_of_subset (subset_univ _)).trans ((min_eq_right h).ge.trans ?_)
      exact single_le_sum (f := fun s => min (x a s) _) (fun _ _ => Nat.zero_le _)
        (by simpa using hs)
    · refine (hx a t).trans_eq (sum_congr rfl fun s hs => (min_eq_left ?_).symm)
      exact le_of_not_ge fun e => h ⟨s, by simpa using hs, e⟩
  · unfold planCost ordered
    refine add_le_add (add_le_add (sum_le_sum fun t _ => ?_) (sum_le_sum fun a _ =>
      sum_le_sum fun t _ => ?_)) (sum_le_sum fun a _ => sum_le_sum fun t _ => ?_)
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
    · gcongr
      exact min_le_left _ _

-- The sum of a list has an encoding no longer than that of the list.
private theorem length_encode_sum_le (l : List ℕ) :
    (bitEncode l.sum).length ≤ (bitEncode l).length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have := length_encode_add_le d l.sum
    rw [encode_cons, List.sum_cons, List.length_append, length_delimit]
    omega

-- A well-formed feasible instance with an encoding of length `n` has a table that passes the check
-- and has an encoding of length at most `n (2 n (2 n + 1) + 1)`.
private theorem exists_cert (i : JointReplenishmentInstance)
    (h : WellFormed i ∧ JointReplenishmentFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤ (Polynomial.X * (Polynomial.C 2 *
      (Polynomial.X * (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)) + Polynomial.C 1)).eval
        (bitEncode i).length := by
  obtain ⟨hw, hf⟩ := h
  obtain ⟨x, hx, hc, hb⟩ := exists_capped hf
  have he : (fun (a : Fin (numItems i)) (t : Fin i.1) =>
      order (List.ofFn fun a => List.ofFn (x a)) a t) = x := by
    funext a t
    simp [order]
  refine ⟨List.ofFn fun a => List.ofFn (x a), (check_iff i _).2 ⟨hw, by rwa [he], by rwa [he]⟩, ?_⟩
  set n := (bitEncode i).length
  have hds : (bitEncode i.2.1).length ≤ n :=
    (length_encode_fst_le i.2).trans (length_encode_snd_le i)
  refine (length_encode_list_le _ (n * (2 * n + 1)) fun r hr => ?_).trans ?_
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
    have hm : i.2.1.getD a [] ∈ i.2.1 := by
      rw [List.getD_eq_getElem _ _ a.2]
      exact List.getElem_mem a.2
    have hr := (length_encode_mem_le hm).trans hds
    have hT := hw.1 _ hm
    refine (length_encode_list_le _ n fun y hy => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hy
      refine (length_encode_nat_mono ((hb a t).trans_eq ?_)).trans
        ((length_encode_sum_le _).trans hr)
      rw [← Finset.sum_range (demand i a), ← hT, Finset.sum_range, ← Fin.sum_univ_getElem]
      exact sum_congr rfl fun s _ => List.getD_eq_getElem _ _ s.2
    · rw [List.length_ofFn, ← hT]
      exact (length_le_encode_list _).trans hr
  · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Nat.mul_le_mul_right _ ((length_le_encode_list _).trans hds)

/-- **JOINT REPLENISHMENT (FINITE HORIZON) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem jointReplenishment_mem_NP :
    jointReplenishmentDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ JointReplenishmentFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cl) (polyCanonical_prod cl
      (polyCanonical_prod cl (polyCanonical_prod cn cn)))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dl) (polyDecodable_prod dl
      (polyDecodable_prod dl (polyDecodable_prod dn dn)))))
    (polyCanonical_list cl) (polyDecodable_list dl) (fun x => ?_) polyRaw_check
    (fun i c h => ⟨((check_iff i c).1 h).1, _, ((check_iff i c).1 h).2⟩) _ exists_cert
  unfold jointReplenishmentDec
  cases bitDecode (α := JointReplenishmentInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.JointReplenishment
