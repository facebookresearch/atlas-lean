/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.ComponentSum
public import MathlibExt.GroupTheory.WiegoldNormalRank.SignIncidence
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Enumerating the circuits after the turn cuts

Use one circuit per orbit of the actual successor. A fixed dart is a one-dart face, not an empty
list. Summing cyclic changes over such an enumeration amounts to counting the changed successors
once on the underlying dart set.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv.Perm

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [Fintype D] in
/-- Every permutation of a finite dart type admits a complete ordered face list. -/
public theorem exists_faces [Finite D] (p : Equiv.Perm D) :
    ∃ fs, FaceList fs ∧ facePerm fs = p := by
  classical
  let finiteD := Fintype.ofFinite D
  let C := Quotient (SameCycle.setoid p)
  let repr (c : C) : D := c.out
  let orbit (d : D) := if p d = d then [d] else p.toList d
  have mem (x z : D) : z ∈ orbit x ↔ p.SameCycle x z := by
    by_cases h : p x = x
    · simp only [orbit, h, ite_true, List.mem_singleton]
      exact ⟨fun e ↦ e ▸ SameCycle.refl p x, fun e ↦ (e.eq_of_left h).symm⟩
    · simp [orbit, h, mem_toList_iff]
  have nd (x : D) : (orbit x).Nodup := by
    by_cases hx : p x = x <;> simp [orbit, hx, nodup_toList]
  let cs := (Finset.univ : Finset C).toList
  let fs := cs.map (fun i ↦ orbit (repr i))
  have key (c : C) : Quotient.mk _ (repr c) = c := Quotient.out_eq _
  have cls (c : C) (d : D) : d ∈ orbit (repr c) ↔ c = Quotient.mk _ d := by
    rw [mem]
    exact ⟨fun h ↦ (key c).symm.trans (Quotient.sound h),
      fun h ↦ Quotient.exact ((key c).trans h)⟩
  have hf : FaceList fs := by
    refine ⟨List.nodup_flatten.mpr ⟨?_, ?_⟩, fun d ↦ ?_, fun f h ↦ ?_⟩
    · intro f h; obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; exact nd _
    · apply List.pairwise_map.mpr
      refine Finset.univ.nodup_toList.imp (fun {i j} hn ↦ List.disjoint_left.mpr ?_)
      intro d hi hj
      exact hn (((cls i d).mp hi).trans ((cls j d).mp hj).symm)
    · exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (by simp [cs] : Quotient.mk _ d ∈ cs),
        (cls _ d).mpr rfl⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact List.ne_nil_of_mem ((mem _ _).mpr (SameCycle.refl _ _))
  refine ⟨fs, hf, Equiv.ext fun d ↦ ?_⟩
  obtain ⟨f, hm, hd⟩ := List.mem_flatten.mp (hf.covers d)
  rw [facePerm_on hf.nodup hm hd]
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  by_cases h : p (repr i) = repr i
  · obtain rfl : repr i = d := ((mem _ _).mp hd).eq_of_left h
    simp [orbit, h]
  · simp only [orbit, h, ite_false] at hd ⊢
    rw [List.formPerm_apply_mem_eq_next (nodup_toList ..) _ hd, next_toList_eq_apply]

/-- Add all cyclic sign changes in a full face enumeration, counting each occurrence once. -/
public theorem sum_circuit_changes (fs : List (List D)) (hf : FaceList fs) (b : D → Bool) :
    (fs.map (fun f ↦ cyclicChanges (f.map b))).sum =
      (Finset.univ.filter (fun d ↦ b d ≠ b (facePerm fs d))).card := by
  let flag (d : D) := decide (b d ≠ b (facePerm fs d))
  have val (f : List D) (hm : f ∈ fs) : cyclicChanges (f.map b) = f.countP flag := by
    rw [cyclicChanges_formPerm _ ((List.nodup_flatten.mp hf.nodup).1 _ hm),
      List.countP_eq_length_filter]
    apply congrArg List.length
    exact List.filter_congr fun x hx ↦ by simp only [flag, facePerm_on hf.nodup hm hx]
  rw [List.map_congr_left val]
  have sum (gs : List (List D)) : (gs.map (List.countP flag)).sum = gs.flatten.countP flag := by
    induction gs with
    | nil => rfl
    | cons f gs ih =>
      rw [List.map_cons, List.sum_cons, List.flatten_cons, List.countP_append, ih]
  rw [sum, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hf.nodup.filter _)]
  apply congrArg Finset.card
  ext z
  simp only [List.mem_toFinset, List.mem_filter, flag, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ, true_and, hf.covers z]

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
