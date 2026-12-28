/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.DisjointCuts

/-!
# Cutting at disjoint pairs of incoming corners

Switching the outgoing continuations of two incoming corners multiplies the face successor on
the right. If the paired corners are at one vertex, this splits that vertex in two. A list of
cuts on distinct vertices therefore adds exactly one vertex per cut. This count does not require
that cutting preserve connectedness or that the two corners be on distinct faces.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm MetaMathlibExt

variable {D : Type*} [DecidableEq D]

/-- Reconnect the outgoing continuations at a list of pairs of incoming corners. -/
@[expose] public def switches (cs : List (Band D)) : Perm D :=
  (cs.map (fun e ↦ swap e.val.1 e.val.2)).prod

private theorem cut_refines (v : Perm D) {x y : D} (h : v.SameCycle x y) :
    SameCycle.setoid (v * swap x y) ≤ SameCycle.setoid v := by
  apply sameCycle_setoid_le_iff.mpr
  intro d
  apply SameCycle.apply_right
  by_cases left : d = x
  · simpa [left] using h
  by_cases right : d = y
  · simpa [right] using h.symm
  simpa only [swap_apply_of_ne_of_ne left right] using SameCycle.refl v d

private theorem stays_together [Finite D] (v : Perm D) (x y a b : D) (pair : v.SameCycle x y)
    (sep : ¬v.SameCycle x a) (old : v.SameCycle a b) : (v * swap x y).SameCycle a b := by
  obtain ⟨k, hk⟩ := old.exists_nat_pow_eq
  have iter (i : ℕ) : ((v * swap x y) ^ i) a = (v ^ i) a := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hx : (v ^ i) a ≠ x := fun e ↦ sep (e ▸ (sameCycle_pow_right.mpr
        (SameCycle.refl v a)) : v.SameCycle a x).symm
      have hy : (v ^ i) a ≠ y := fun e ↦ sep (pair.trans (e ▸ (sameCycle_pow_right.mpr
        (SameCycle.refl v a)) : v.SameCycle a y).symm)
      rw [pow_succ', pow_succ' v, mul_apply, ih, mul_apply, swap_apply_of_ne_of_ne hx hy]
      rfl
  exact ⟨k, by simpa only [zpow_natCast, iter] using hk⟩

/-- Splitting one pair on each of distinct original vertex cycles raises the number of vertex
cycles by the number of pairs. The corresponding old and new face permutations are `p` and
`p * switches cuts`; `v` here is `pairing edges * p`. -/
public theorem split_vertex_count [Fintype D] (v : Perm D) (cuts : List (Band D))
    (hp : ∀ e ∈ cuts, v.SameCycle e.val.1 e.val.2)
    (hd : cuts.Pairwise (fun e f ↦ ¬v.SameCycle e.val.1 f.val.1)) :
    cycleQuotientCount (v * switches cuts) = cycleQuotientCount v + cuts.length := by
  induction cuts generalizing v with
  | nil => simp [switches]
  | cons e cs ih =>
    let v' := v * swap e.val.1 e.val.2
    have same := hp e List.mem_cons_self
    have sep := List.pairwise_cons.mp hd
    have more : cycleQuotientCount v' = cycleQuotientCount v + 1 := by
      rw [show v' = swap (v e.val.1) (v e.val.2) * v from mul_swap_eq_swap_mul ..]
      exact cycleQuotientCount_swap_mul_of_sameCycle (v.injective.ne e.property)
        (same.apply_left.apply_right)
    have rest := ih v' (fun f hf ↦ stays_together v _ _ _ _ same (sep.1 f hf)
      (hp f (List.mem_cons_of_mem _ hf)))
      (sep.2.imp (fun {a b} hab hv ↦ hab (cut_refines v same hv)))
    simp only [switches, List.map_cons, List.prod_cons, ← mul_assoc, List.length_cons] at ⊢
    change cycleQuotientCount (v' * switches cs) = _
    rw [rest, more]; omega

/-- Changing successors only at boundary corners creates no component without boundary. On
a component disjoint from the marked boundary, the original face and edge moves still preserve
membership, contradicting original connectedness. -/
public theorem every_piece_meets_boundary (p q : Perm D) (es : List (Band D)) (marked : D → Prop)
    (nonempty : ∃ z, marked z) (closed : ∀ z, marked z → marked (p z))
    (fixed : ∀ z, ¬marked z → q z = p z) (conn : (sew (disks p) es).cc = ⊤) (d : D) :
    ∃ t, marked t ∧ (sew (disks q) es).cc d t := by
  let C := (sew (disks q) es).cc
  let P (x : D) := ∃ t, marked t ∧ C x t
  have keep (x y : D) (h : C x y) : P x ↔ P y :=
    ⟨fun ⟨z, hz, hx⟩ ↦ ⟨z, hz, C.trans' (C.symm' h) hx⟩,
      fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, C.trans' h hy⟩⟩
  have mark (z : D) (hz : marked z) : P z := ⟨z, hz, C.refl' _⟩
  obtain ⟨face, edge⟩ := (sew_cc_le (S := disks q) (es := es)).mp le_rfl
  have all : (sew (disks p) es).cc ≤ Setoid.ker P := by
    apply sew_cc_le.mpr
    refine ⟨sameCycle_setoid_le_iff.mpr (fun z ↦ propext ?_),
      fun e he ↦ propext (keep _ _ (edge e he))⟩
    by_cases hz : marked z
    · exact iff_of_true (mark z hz) (mark _ (closed z hz))
    · rw [← fixed z hz]
      exact keep _ _ (face (SameCycle.refl q z).apply_right)
  obtain ⟨z, hz⟩ := nonempty
  exact Eq.mp (show P z = P d from all (conn ▸ trivial)) (mark _ hz)

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
