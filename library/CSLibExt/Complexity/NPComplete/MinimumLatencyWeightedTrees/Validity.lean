/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Catalog
import Mathlib.Tactic.Linarith

/-!
# Correctness of the cumulative-load tree
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

variable {n m : ℕ} {J : List Job} {w : Fin n → ℕ} {v : Token n m → ℕ} {P C s b : ℕ}

private theorem total_eq (A : Catalog J P C w v) : total J = ∑ x, v x := by
  rw [total, ← Fin.sum_univ_fun_getElem]
  exact (Fintype.sum_equiv A.idx _ _ fun x => (congrArg Prod.fst (A.row x)).symm).symm

private theorem base_eq (A : Catalog J P C w v) : minimumCost J = base v := by
  simp only [minimumCost, ← Fin.sum_univ_fun_getElem, ← List.get_eq_getElem, base]
  symm
  apply Fintype.sum_equiv A.idx
  intro x
  rw [A.row]
  apply Fintype.sum_equiv A.idx
  intro y
  rw [A.row]

private theorem row_cost (w : Fin n → ℕ) (s b P C : ℕ) (x : Token n m) :
    let v := mass (m := m) s b P w
    C * (if ratio x = 0 then v x else P * ratio x * v x) = parentCost P C w v x := by
  dsimp only
  rcases x with ⟨i,k⟩ | ⟨d,c⟩ | ⟨⟩
  · by_cases hk : k.val = 0
    · simp [ratio, hk, parentCost, owner, point, fromRoot, mass, anchor, leg, Fin.ext_iff]
    · simp [ratio, hk, parentCost, owner, point, leg, Fin.ext_iff, Ne.symm hk, mul_assoc]
  · have hn : 2 * start d + (if c then 2 else 1) ≠ 0 := by split <;> omega
    simp only [parentCost, owner, ite_true, fromRoot, leg, anchor, ratio, hn, ite_false,
      add_zero, mul_assoc]
  · simp [parentCost, owner, fromRoot, leg, anchor, ratio, mul_assoc]

private theorem realize (m b : ℕ) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (C : ℕ) (hC : 0 < C) :
    let us := List.ofFn w
    let P := scale m b us
    Nonempty (Catalog (roster m b us) P C w (mass (m := m) us.sum b P w)) := by
  have hp : 0 < scale m b (List.ofFn w) := Nat.succ_pos _
  exact ⟨⟨order m b w, fun x => rfl, roster_get m b w, row_cost w _ _ _ _, hp, hC,
    mass_pos hp hw⟩⟩

/-- For positive weights of total `m * b`, the instance is valid and feasible iff they balance. -/
public theorem tree_iff (m b : ℕ) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (hb : (List.ofFn w).sum = m * b) :
    WellFormed (instanceOf m b (List.ofFn w)) ∧
      MinimumLatencyWeightedTreesFeasible (instanceOf m b (List.ofFn w)) ↔ Balanced m b w := by
  let us := List.ofFn w
  let s := us.sum
  let J := roster m b us
  let W := total (regular m b us)
  let P := scale m b us
  let C := 1 + 2 * (total J) ^ 2
  let v := mass (m := m) s b P w
  let K := budget m s b P C w
  have hC : 0 < C := Nat.add_pos_left Nat.one_pos _
  obtain ⟨A⟩ : Nonempty (Catalog J P C w v) := realize m b w hw C hC
  have hs : ∑ i, w i = s := List.sum_ofFn.symm
  have hscale : P = (1 + W) * (1 + (m + 1) * s) + 1 := rfl
  have hu : W * ((m + 1) * s) < P := by rw [hscale]; nlinarith
  have hp : (m + 1) * s < P := by rw [hscale]; nlinarith
  have hfull : (∑ y, v y) = W + P * terminalScale m s := by
    rw [← total_eq A]
    simp only [J, total, roster, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl
  have hc : 2 * (∑ y, v y) ^ 2 < C := by rw [← total_eq A]; unfold C; omega
  have hk : limit m b us P C J = K := by
    have hsq : (us.map fun a => a ^ 2).sum = ∑ i, w i ^ 2 := by
      rw [show us = List.ofFn w from rfl, List.map_ofFn, List.sum_ofFn]; rfl
    unfold limit
    rw [base_eq A, hsq]
    rfl
  have hi : instanceOf m b (List.ofFn w) = tree J P C K := congrArg (tree J P C) hk
  rw [hi, and_iff_right (graph_valid (A.data K))]
  let L := (A.frame K).layout
  constructor
  · intro h
    obtain ⟨g,t,he,ht,hr,hcost⟩ := schedule_from_walk L A.hp A.hc hw A.hv h
    have hc' := cheap_of_due (b := b) hp hC hw he ht hr hcost
    exact balanced_of_cheap hc' he hw hs hb
  · intro h
    obtain ⟨g,he,-,hc'⟩ := cheap_of_balanced hs hb h P
    obtain ⟨t,ht,hr,hcost⟩ := due_of_cheap he hc' hfull hu hc
    exact walk_from_schedule L he ht hr hcost

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
