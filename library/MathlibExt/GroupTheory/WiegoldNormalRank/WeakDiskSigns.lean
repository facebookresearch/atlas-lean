/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.OrbitFaces
public import Mathlib.Algebra.Order.Group.End

/-!
# Sign changes on a circuit with extra neutral marks

The added rim mark can give an equality rather than a strict turn. Carry the heights around
one flat circuit. A weakly increasing closed chain cannot have a strict increase, and the dual
statement excludes a strict decrease. One genuine turn is enough to force both signs.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv.Perm

variable {D G X : Type*} [DecidableEq D] [Group G] [LinearOrder X]

omit [DecidableEq D] in
private theorem along_word (act : G →* X ≃o X) (lab : D → G) (h : D → X) (x : D)
    (l : List D) (asc : (x :: l).IsChain (fun a b ↦ h a ≤ act (lab b) (h b))) :
    h x ≤ act (wordValue lab l) (h (l.getLastD x)) := by
  induction l generalizing x with
  | nil => simp [wordValue, RelIso.one_apply]
  | cons y l ih =>
    obtain ⟨hle, htail⟩ := List.isChain_cons_cons.mp asc
    have hb := (act (lab y)).monotone (ih y htail)
    have e : (y :: l).getLastD x = l.getLastD y := by cases l <;> rfl
    simpa only [wordValue, List.map_cons, List.prod_cons, map_mul, RelIso.mul_apply, e] using
      hle.trans hb

private theorem no_one_way (act : G →* X ≃o X) (lab : D → G) (h : D → X)
    (f : List D) (hn : f.Nodup) (p : Equiv.Perm D) (next : ∀ d ∈ f, f.formPerm d = p d)
    (flat : wordValue lab f = 1) (asc : ∀ d ∈ f, h d ≤ act (lab (p d)) (h (p d))) :
    ∀ d ∈ f, h d = act (lab (p d)) (h (p d)) := by
  intro d hd
  by_contra ne
  have strict := (asc d hd).lt_of_ne ne
  obtain ⟨u, v, eq⟩ := List.append_of_mem hd
  let l := v ++ u ++ [d]
  have rot : f.IsRotated l := by
    rw [eq]
    exact (List.isRotated_append (l := u) (l' := d :: v)).trans (by
      simpa [l] using (List.IsRotated.cons_append_singleton (a := d) (l := v ++ u)))
  have perm := List.formPerm_eq_of_isRotated hn rot
  have same (z : D) (hz : z ∈ l) : l.formPerm z = p z :=
    (congrArg (fun π : Equiv.Perm D ↦ π z) perm.symm).trans (next z (rot.perm.mem_iff.mpr hz))
  have flat' : wordValue lab l = 1 := by
    have ori : wordValue lab u * lab d * wordValue lab v = 1 := by
      simpa [wordValue, eq, mul_assoc] using flat
    change wordValue lab ((v ++ u) ++ [d]) = 1
    simp only [wordValue, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    change wordValue lab v * wordValue lab u * lab d = 1
    rw [mul_assoc]; exact mul_eq_one_comm.mp ori
  obtain ⟨b, bs, eql⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by simp [l])
  have last : (b :: bs).getLast (by simp) = d := by
    have he : (b :: bs).getLast? = some d := by rw [← eql]; simp [l]
    exact Option.some.inj ((List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)).symm.trans he)
  have nd : (b :: bs).Nodup := eql ▸ rot.nodup_iff.mp hn
  have first : p d = b := by
    have hh := same d (by simp [l])
    rw [eql, ← last, List.formPerm_apply_getLast] at hh
    simpa only [last] using hh.symm
  have chain : (b :: bs).IsChain (fun x y ↦ h x ≤ act (lab y) (h y)) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    let w := b :: bs
    have hx : w[i] ∈ l := by rw [eql]; exact List.getElem_mem _
    have succ := same w[i] hx
    rw [eql, List.formPerm_apply_lt_getElem _ nd i hi] at succ
    simpa only [← succ] using asc _ (rot.perm.mem_iff.mpr hx)
  have walk := (act (lab b)).monotone (along_word act lab h b bs chain)
  have eqLast : bs.getLastD b = d := by cases bs <;> simpa [List.getLastD] using last
  have prod : lab b * wordValue lab bs = 1 := by simpa [wordValue, eql] using flat'
  rw [first] at strict
  apply strict.not_ge
  simpa only [eqLast, ← RelIso.mul_apply, ← map_mul, prod, map_one, RelIso.one_apply] using walk

/-- Signs on neutral marks may be chosen either way. On a flat nonempty circuit containing
one strict turn, any choice compatible with the weak comparisons changes at least twice. -/
public theorem weak_disk_changes (act : G →* X ≃o X) (lab : D → G) (h : D → X) (b : D → Bool)
    (p : Equiv.Perm D) (f : List D) (hn : f.Nodup) (next : ∀ d ∈ f, f.formPerm d = p d)
    (flat : wordValue lab f = 1) (strict : ∃ d ∈ f, h d ≠ act (lab (p d)) (h (p d)))
    (up : ∀ d ∈ f, b d = true → h d ≤ act (lab (p d)) (h (p d)))
    (down : ∀ d ∈ f, b d = false → act (lab (p d)) (h (p d)) ≤ h d) :
    2 ≤ cyclicChanges (f.map b) := by
  obtain ⟨d, hd, ne⟩ := strict
  apply two_le_cyclicChanges
  · by_contra hn'
    have all (z : D) (hz : z ∈ f) : b z = false := Bool.eq_false_iff.mpr
      (fun eq ↦ hn' (List.mem_map.mpr ⟨z, hz, eq⟩))
    let dual : G →* Xᵒᵈ ≃o Xᵒᵈ := { toFun := fun g ↦ (act g).dual
                                    map_one' := by ext; simp [RelIso.one_apply]
                                    map_mul' := fun g k ↦ by ext; simp [RelIso.mul_apply] }
    exact ne (no_one_way (X := Xᵒᵈ) dual lab h f hn p next flat
      (fun z hz ↦ down z hz (all z hz)) d hd)
  · by_contra hn'
    have all (z : D) (hz : z ∈ f) : b z = true := by
      cases e : b z with
      | false => exact (hn' (List.mem_map.mpr ⟨z, hz, e⟩)).elim
      | true => rfl
    exact ne (no_one_way act lab h f hn p next flat (fun z hz ↦ up z hz (all z hz)) d hd)

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
