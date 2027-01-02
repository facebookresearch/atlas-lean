/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.FiberEdges

/-!
# Adding the Euler estimates of the cut components

The component name is taken in the graph after the cuts. Local vertex cycles, edge occurrences
and face words all project into that same graph. The outside list includes the distinguished
boundary, which contributes no positive weight if its word is nontrivial.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv.Perm MetaMathlibExt

variable {D G : Type*} [Fintype D] [DecidableEq D] [Group G]

/-- Sum the local inequalities on a possibly disconnected diagram. Every component must meet
the exterior. Only exterior circuits with trivial word are required to contribute two. -/
public theorem summed_piece_bound (inside outside : List (List D)) (es : List (Band D))
    (lab : D → G)
    (hf : FaceList (inside ++ outside)) (hd : Separate es)
    (inv : ∀ e ∈ es, lab e.val.1 * lab e.val.2 = 1)
    (gap : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1)
    (touch : ∀ d, ∃ z ∈ outside.flatten, (sew (disks (facePerm (inside ++ outside))) es).cc d z)
    (hi : ∀ f ∈ inside, wordValue lab f = 1) (score : List D → ℕ)
    (disk : ∀ f ∈ outside, wordValue lab f = 1 → 2 ≤ score f) :
    2 * (cycleQuotientCount (pairing es * facePerm (inside ++ outside)) + inside.length) ≤
      2 * es.length + (outside.map score).sum := by
  classical
  let p := facePerm (inside ++ outside)
  let S := sew (disks p) es
  let C := Quotient S.cc
  let finC : Fintype C := Fintype.ofFinite C
  let name : D → C := Quotient.mk S.cc
  obtain ⟨face, edge⟩ := (sew_cc_le (S := disks p) (es := es)).mp le_rfl
  have hp (d : D) : name (p d) = name d := Quotient.sound (S.cc.symm'
    (face (SameCycle.refl p d).apply_right))
  have he (e : Band D) (hm : e ∈ es) : name e.val.1 = name e.val.2 := Quotient.sound (edge e hm)
  let v := pairing es * p
  have hv (d : D) : name (v d) = name d := by
    have h := S.within (SameCycle.refl S.next d).apply_right
    change (sew (disks p) es).cc d ((sew (disks p) es).next d) at h
    rw [sew_next] at h
    exact Quotient.sound (S.cc.symm' h)
  have mono := fun f (hm : f ∈ inside ++ outside) x (hx : x ∈ f) y (hy : y ∈ f) ↦
    hf.uniform name hp hm hx hy
  have mi := fun f (hm : f ∈ inside) ↦ mono f (List.mem_append_left _ hm)
  have mo := fun f (hm : f ∈ outside) ↦ mono f (List.mem_append_right _ hm)
  let I (c : C) := fiberFaces name c inside
  let O (c : C) := fiberFaces name c outside
  let E (c : C) := fiberEdges name c es
  let W (c : C) (g : List {d // name d = c}) := score (g.map Subtype.val)
  let vertex (c : C) := v.subtypePerm (p := (name · = c)) (fun d ↦ (hv d).congr_left)
  have per (c : C) : 2 * (cycleQuotientCount (vertex c) + (I c).length) ≤
      2 * (E c).length + ((O c).map (W c)).sum := by
    obtain ⟨d, hdc⟩ := Quotient.exists_rep c
    have nonempty : Nonempty {d // name d = c} := ⟨⟨d, hdc⟩⟩
    obtain ⟨z, hz, rel⟩ := touch d
    have zc : name z = c := (show name z = name d from Quotient.sound (S.cc.symm' rel)).trans hdc
    have hO := fiber_faces_ne_nil name c (⟨z, zc⟩ : {d // name d = c}) hz
    have hF : FaceList (I c ++ O c) := by
      rw [← fiberFaces_append]; exact fiber_partition name c hf
    have pEq : facePerm (I c ++ O c) = p.subtypePerm (fun d ↦ (hp d).congr_left (z := c)) := by
      apply Equiv.ext; intro t; apply Subtype.ext
      rw [← fiberFaces_append]; exact fiber_face_step name c hf hp t
    have vEq : pairing (E c) * facePerm (I c ++ O c) = vertex c := by
      apply Equiv.ext; intro t; apply Subtype.ext
      rw [Equiv.Perm.mul_apply, fiber_pairing name c hd he, pEq]; rfl
    obtain ⟨pinv, pgap⟩ := fiber_labels name c lab he inv gap
    have hc := fiber_connected name c p es hp he (fun _ _ eq ↦ Quotient.exact eq)
    have project (g : List {d // name d = c}) :
        wordValue (fun d ↦ lab d.val) g = wordValue lab (g.map Subtype.val) := by
      simp [wordValue]
    rw [← vEq]
    apply piece_sign_bound (I c) (O c) hO (E c) (fun t ↦ lab t.val) hF (fiber_separate name c hd)
      pinv pgap (pEq ▸ hc) (fun g hg ↦ (project g).trans (hi _ (fiber_face_projects name c mi hg)))
    intro g h hg
    have mem : g ∈ O c := h ▸ List.mem_cons_self
    exact disk _ (fiber_face_projects name c mo mem) ((project g).symm.trans hg)
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun c _ ↦ per c)
  have sumI := sum_fiber_faces name inside (fun _ ↦ 1)
    (fun f h ↦ hf.nonempty _ (List.mem_append_left _ h)) mi
  have sumO := sum_fiber_faces name outside score
    (fun f h ↦ hf.nonempty _ (List.mem_append_right _ h)) mo
  have sumE := sum_fiber_edges name es he
  have sumV : ∑ c : C, cycleQuotientCount (vertex c) = cycleQuotientCount v :=
    sum_fiber_cycles name v hv
  have count (c : C) : ((I c).map (fun _ ↦ (1 : ℕ))).sum = (I c).length := by simp
  change ∑ c : C, ((I c).map (fun _ ↦ 1)).sum = (inside.map (fun _ ↦ 1)).sum at sumI
  simp only [count] at sumI
  have unitCount : (inside.map (fun _ ↦ (1 : ℕ))).sum = inside.length := by simp
  rw [unitCount] at sumI
  change ∑ c : C, ((O c).map (W c)).sum = _ at sumO
  change ∑ c : C, (E c).length = _ at sumE
  change 2 * (cycleQuotientCount v + inside.length) ≤ _
  simpa only [← Finset.mul_sum, Finset.sum_add_distrib, sumV, sumI, sumO, sumE] using total

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
