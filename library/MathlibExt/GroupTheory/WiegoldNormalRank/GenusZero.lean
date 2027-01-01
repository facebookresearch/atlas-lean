/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.FaceJoin

/-!
# Boundary products on a connected genus-zero dart map

Delete edges between distinct faces until only one face remains. The Euler equality then says
the remaining edges form a tree, so its face product is trivial. Expanding the deleted faces
preserves *one conjugate per face*. Trivial interior face words may now be discarded.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm MetaMathlibExt

variable {D G : Type*} [Fintype D] [Nonempty D] [DecidableEq D] [Group G]

private theorem all_face_product (fs : List (List D)) (hf : FaceList fs) (es : List (Band D))
    (hd : Separate es) (lab : D → G) (hpair : ∀ e ∈ es, lab e.1.1 * lab e.1.2 = 1)
    (hgap : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1)
    (hc : (sew (disks (facePerm fs)) es).cc = ⊤)
    (he : cycleQuotientCount (pairing es * facePerm fs) + fs.length = es.length + 2) :
    ConjProduct (fs.map (wordValue lab)) 1 := by
  induction fs using (measure (List.length (α := List D))).wf.induction generalizing es lab with
  | h fs ih =>
    have smaller (gs : List (List D)) (hlen : gs.length < fs.length) := ih gs hlen
    by_cases many : 2 ≤ fs.length
    · obtain ⟨e, hem, f, g, r, pf, hx, hy⟩ := pick_face_join hf es hc many
      obtain ⟨gs, hg, hlen, hperm, hxfer⟩ := join_labelled_faces hf lab e (hpair e hem) pf hx hy
      let rest := es.erase e
      have ps : es.Perm (e :: rest) := List.perm_cons_erase hem
      have hdis := List.pairwise_cons.mp ((ps.pairwise_iff List.Disjoint.symm).mp hd)
      have plen := ps.length_eq
      change es.length = rest.length + 1 at plen
      have hvc : pairing rest * facePerm gs = pairing es * facePerm fs := by
        rw [pairing_perm ps hd, pairing_cons, hperm, mul_assoc]
      have hcc : (sew (disks (facePerm gs)) rest).cc = ⊤ := by
        apply top_unique
        have aux : (sew (disks (facePerm fs)) es).cc ≤ (sew (disks (facePerm gs)) rest).cc := by
          apply sew_cc_le.mpr
          have hxy : ¬ (facePerm fs).SameCycle e.1.1 e.1.2 := by
            rw [facePerm_perm hf.nodup pf]
            let t := Setoid.ker (fun d : D ↦ decide (d ∈ f))
            have ht : SameCycle.setoid (facePerm (f :: g :: r)) ≤ t :=
              sameCycle_setoid_le_iff.mpr fun d ↦ decide_eq_decide.mpr
                (head_iff_for_join (hf.perm pf) (z := d)).symm
            have hdart := (List.nodup_flatten.mp (hf.perm pf).nodup).2
            have hfg : f.Disjoint g := (List.pairwise_cons.mp hdart).1 g List.mem_cons_self
            have hne : e.1.2 ∉ f := fun hm ↦ List.disjoint_left.mp hfg hm hy
            intro h
            have hval : decide (e.1.1 ∈ f) = decide (e.1.2 ∈ f) := ht h
            simp [hx, hne] at hval
          have hs : SameCycle.setoid (facePerm gs) = SameCycle.setoid (facePerm fs) ⊔
              SameCycle.setoid (swap e.val.1 e.val.2) := by
            rw [hperm, sameCycle_setoid_swap_mul_of_not_sameCycle hxy]
          obtain ⟨hbase, hedges⟩ := (sew_cc_le (S := disks (facePerm gs)) (es := rest)).mp le_rfl
          change SameCycle.setoid (facePerm gs) ≤ _ at hbase
          rw [hs] at hbase
          obtain ⟨hbase, hexy⟩ := sup_sameCycle_setoid_swap_le_iff.mp hbase
          refine ⟨hbase, fun e' h' ↦ ?_⟩
          rcases List.mem_cons.mp (ps.mem_iff.mp h') with rfl | h''
          · exact hexy
          · exact hedges _ h''
        simpa only [hc] using aux
      have hinv (b : Band D) (hb : b ∈ rest) :
          neutralize e lab b.val.1 * neutralize e lab b.val.2 = 1 := by
        have hdisj := (hdis.1 b hb).symm
        have hx' : b.val.1 ∉ ends e := List.disjoint_left.mp hdisj (by simp [ends])
        have hy' : b.val.2 ∉ ends e := List.disjoint_left.mp hdisj (by simp [ends])
        simpa [neutralize, hx', hy'] using hpair b (ps.mem_iff.mpr (List.mem_cons_of_mem _ hb))
      have hneu (d : D) (h : ∀ e' ∈ rest, d ∉ ends e') : neutralize e lab d = 1 := by
        by_cases hm : d ∈ ends e
        · simp [neutralize, hm]
        · apply (ite_eq_right hm).trans
          apply hgap
          intro e' h'
          rcases List.mem_cons.mp (ps.mem_iff.mp h') with rfl | hr
          · exact hm
          · exact h _ hr
      apply hxfer
      apply smaller gs (by omega) hg rest hdis.2 _ hinv hneu hcc
      rw [hvc]; omega
    · cases fs with
      | nil => simpa using (hf.covers (Classical.arbitrary D))
      | cons f fs =>
        change ¬ 2 ≤ fs.length + 1 at many
        obtain rfl : fs = [] := List.length_eq_zero_iff.mp (by omega)
        have hs : facePerm [f] = f.formPerm := by simp [facePerm]
        have hev : cycleQuotientCount (pairing es * f.formPerm) = es.length + 1 := by
          rw [hs] at he
          simp only [List.length_cons, List.length_nil] at he
          omega
        have hval := one_face_word hf es hd lab hpair hgap hev
        have hclass : IsConj (wordValue lab f) 1 := hval ▸ IsConj.refl _
        exact (one_mul (1 : G)) ▸ ConjProduct.cons hclass ConjProduct.nil

/-- In a connected genus-zero labelled ribbon graph, the inverse of one distinguished boundary
word is a product of exactly one conjugate of each other boundary word. The enumeration puts
the interior faces first; any starting darts and any orders within the two lists are allowed.
`he` is `V - E + F = 2` without subtraction, with `V` the cycles of the edge pairing composed
with the face successor. An unpaired mark must have identity label; ordinary maps pair all darts. -/
public theorem genus_zero_boundary_product (inside : List (List D)) (outer : List D)
    (holes : List (List D)) (es : List (Band D)) (lab : D → G)
    (hf : FaceList (inside ++ outer :: holes)) (hd : Separate es)
    (hpair : ∀ e ∈ es, lab e.1.1 * lab e.1.2 = 1)
    (hgap : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1)
    (hc : (sew (disks (facePerm (inside ++ outer :: holes))) es).cc = ⊤)
    (he : cycleQuotientCount (pairing es * facePerm (inside ++ outer :: holes)) +
      (inside ++ outer :: holes).length = es.length + 2)
    (hi : ∀ f ∈ inside, wordValue lab f = 1) :
    ConjProduct (holes.map (wordValue lab)) (wordValue lab outer)⁻¹ := by
  have h := all_face_product _ hf _ hd lab hpair hgap hc he
  rw [List.map_append] at h
  apply ConjProduct.isolate
  exact h.drop_units (fun t ht ↦ by
    obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp ht
    exact hi f hmem)

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
