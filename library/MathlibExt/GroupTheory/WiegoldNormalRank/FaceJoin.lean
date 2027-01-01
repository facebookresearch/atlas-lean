/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.BoundaryCircuits
import MathlibExt.GroupTheory.WiegoldNormalRank.SewnPerimeters

/-!
# Deleting an edge between two labelled circuits

The former edge darts are retained as neutral marks. This avoids changing dart types or losing
a singleton face. The merged circuit accounts for exactly one conjugate of each old circuit.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm

variable {D G : Type*} [DecidableEq D] [Group G]

/-- Ordered product of the labels around a circuit with a specified starting point. -/
@[expose] public def wordValue (lab : D → G) (f : List D) : G := (f.map lab).prod

/-- The two former edge marks no longer contribute letters to the circuit words. -/
@[expose] public def neutralize (e : Band D) (lab : D → G) (d : D) : G :=
  if d ∈ ends e then 1 else lab d

private theorem rebase (lab : D → G) {d : D} {f : List D} (hm : d ∈ f) (h : f.Nodup) :
    ∃ u, f.Perm (d :: u) ∧ f.formPerm = (d :: u).formPerm ∧
      IsConj (wordValue lab f) (lab d * wordValue lab u) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  refine ⟨b ++ a, ?_, ?_, ?_⟩
  · exact List.perm_append_comm
  · simpa only [List.rotate_append_length_eq, List.cons_append] using
      ((a ++ d :: b).formPerm_rotate h a.length).symm
  · refine isConj_iff.mpr ⟨(wordValue lab a)⁻¹, ?_⟩
    simp [wordValue, mul_assoc]

private theorem same_value (e : Band D) (lab : D → G) (l : List D) (h : ∀ z ∈ l, z ∉ ends e) :
    wordValue (neutralize e lab) l = wordValue lab l :=
  congrArg List.prod (List.map_congr_left fun z hz ↦ by simp [neutralize, h z hz])

private theorem two_values {a b t u v : G} (h₁ : IsConj a (t * u)) (h₂ : IsConj b (t⁻¹ * v)) :
    ConjProduct [a, b] (u * v) := by
  have j : IsConj a (t⁻¹ * (t * u) * t) := h₁.trans (isConj_iff.mpr ⟨t⁻¹, by simp⟩)
  simpa [mul_assoc] using ConjProduct.cons j (ConjProduct.cons h₂ ConjProduct.nil)

/-- Deleting an edge incident to two *different* face cycles preserves the exact multiset of
conjugate factors on substitution. No spherical assumption is needed for this local move. -/
public theorem join_labelled_faces {fs : List (List D)} (hf : FaceList fs) (lab : D → G)
    (e : Band D) (inv : lab e.1.1 * lab e.1.2 = 1) {f g : List D} {r : List (List D)}
    (hp : fs.Perm (f :: g :: r)) (hx : e.1.1 ∈ f) (hy : e.1.2 ∈ g) :
    ∃ gs, FaceList gs ∧ gs.length + 1 = fs.length ∧
      facePerm gs = swap e.1.1 e.1.2 * facePerm fs ∧
      ∀ z, ConjProduct (gs.map (wordValue (neutralize e lab))) z →
        ConjProduct (fs.map (wordValue lab)) z := by
  have norm := hf.perm hp
  have hnd := (List.nodup_flatten.mp norm.nodup).1
  obtain ⟨u, pu, eu, cu⟩ := rebase lab hx (hnd f List.mem_cons_self)
  obtain ⟨v, pv, ev, cv⟩ := rebase lab hy (hnd g (by simp))
  let x := e.val.1
  let y := e.val.2
  let m := (x :: u) ++ (y :: v)
  have perm : fs.flatten.Perm (m :: r).flatten := hp.flatten.trans
    (by simpa [m, x, y, List.append_assoc] using pu.append (pv.append (List.Perm.refl r.flatten)))
  have hrest : ∀ s ∈ r, s ≠ [] := fun s hs ↦ norm.nonempty _ (by simp [hs])
  have hnew : FaceList (m :: r) := ⟨perm.nodup hf.nodup, fun d ↦ perm.mem_iff.mp (hf.covers d),
    fun s hs ↦ (List.mem_cons.mp hs).elim (fun he ↦ he ▸ List.cons_ne_nil _ _) (hrest s)⟩
  have hn : (x :: (u ++ y :: (v ++ r.flatten))).Nodup := by
    simpa [m, List.append_assoc] using hnew.nodup
  have hparts := List.nodup_append.mp hn.of_cons
  have dis : ∀ z ∈ u, z ∉ ends e := by
    intro d hd
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false, not_or]
    change d ≠ x ∧ d ≠ y
    exact ⟨fun eq ↦ hn.notMem (List.mem_append_left _ (eq ▸ hd)),
      hparts.2.2 d hd y List.mem_cons_self⟩
  have dis' : ∀ z ∈ v ++ r.flatten, z ∉ ends e := by
    intro d hd
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false, not_or]
    change d ≠ x ∧ d ≠ y
    exact ⟨fun eq ↦ hn.notMem (List.mem_append_right _ (List.mem_cons_of_mem _ (eq ▸ hd))),
      fun eq ↦ hparts.2.1.notMem (eq ▸ hd)⟩
  have hlen := hp.length_eq
  refine ⟨m :: r, hnew, by simp at hlen ⊢; omega, ?_, ?_⟩
  · have hy' : y ∉ x :: u := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact e.property h.symm
      · exact dis y h (by simp [y, ends])
    rw [facePerm_perm hf.nodup hp]
    change m.formPerm * facePerm r = swap x y * (f.formPerm * (g.formPerm * facePerm r))
    rw [eu, ev, ← mul_assoc (x :: u).formPerm, ← mul_assoc, ← split_perimeter x y u v hy',
      ← mul_assoc, swap_mul_self, one_mul]
  · intro z hz
    have val : wordValue (neutralize e lab) m = wordValue lab u * wordValue lab v := by
      change ((List.map _ ((x :: u) ++ y :: v)).prod) = _
      simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      change neutralize e lab x * wordValue _ u * (neutralize e lab y * wordValue _ v) = _
      rw [same_value _ _ _ dis, same_value _ _ _ (fun z hz ↦ dis' z (List.mem_append_left _ hz))]
      simp [neutralize, ends, x, y]
    have rest : r.map (wordValue (neutralize e lab)) = r.map (wordValue lab) :=
      List.map_congr_left fun s hs ↦ same_value _ _ s (fun d hd ↦ dis' d (List.mem_append_right _
        (List.mem_flatten.mpr ⟨s, hs, hd⟩)))
    rw [List.map_cons, val, rest] at hz
    have inv' := eq_inv_of_mul_eq_one_right inv
    have hcv : IsConj (wordValue lab g) ((lab x)⁻¹ * wordValue lab v) := inv' ▸ cv
    exact (hz.substitute (two_values cu hcv)).perm (hp.map (wordValue lab)).symm

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
