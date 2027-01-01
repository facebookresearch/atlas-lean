/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.ForestGauge

/-!
# Contracting identity-labelled paths

Contract a non-loop edge of label one by retaining its two darts as neutral marks on the same
faces. The edge disappears from the pairing, its endpoint vertices merge, and the face words
stay literally unchanged. Repeating this puts the endpoints of every neutral path in a single
vertex cycle, without inventing a new chord label.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm MetaMathlibExt

variable {D G : Type*} [Fintype D] [DecidableEq D] [Group G]

/-- A combinatorial path through vertices and actual identity-labelled edges of the dart map.
Moving around a vertex is free; crossing any other edge is not permitted by this relation. -/
public inductive NeutralPath (p : Perm D) (es : List (Band D)) (lab : D → G) : D → D → Prop
  | vertex {a b} (h : (pairing es * p).SameCycle a b) : NeutralPath p es lab a b
  | edge (e : Band D) (h : e ∈ es) (hl : lab e.val.1 = 1) : NeutralPath p es lab e.val.1 e.val.2
  | symm {a b} : NeutralPath p es lab a b → NeutralPath p es lab b a
  | trans {a b c} : NeutralPath p es lab a b → NeutralPath p es lab b c → NeutralPath p es lab a c

private theorem neutral_step (p : Perm D) (es : List (Band D)) (hd : Separate es) (e : Band D)
    (hm : e ∈ es) (hn : ¬(pairing es * p).SameCycle e.val.1 e.val.2) :
    let r := es.erase e
    (sew (disks p) r).cc = (sew (disks p) es).cc ∧
      cycleQuotientCount (pairing r * p) + 1 = cycleQuotientCount (pairing es * p) ∧
      SameCycle.setoid (pairing r * p) = SameCycle.setoid (pairing es * p) ⊔
        SameCycle.setoid (swap e.val.1 e.val.2) := by
  let r := es.erase e
  have hlast : es.Perm (r ++ [e]) := (List.perm_cons_erase hm).trans
    (List.perm_append_comm (l₁ := [e]) (l₂ := r))
  have hv : pairing es * p = swap e.val.1 e.val.2 * (pairing r * p) := by
    rw [pairing_perm hlast hd]
    simp [pairing, mul_assoc]
  have hv' : pairing r * p = swap e.val.1 e.val.2 * (pairing es * p) := by
    rw [hv, ← mul_assoc, swap_mul_self, one_mul]
  let T := sew (disks p) r
  have hc : T.cc e.val.1 e.val.2 := by
    by_contra h
    have h₁ : ¬(pairing r * p).SameCycle e.val.1 e.val.2 := fun he ↦ h (T.within (by
      change (sew (disks p) r).next.SameCycle _ _; rwa [sew_next]))
    exact hn (hv ▸ (sameCycle_swap_mul_iff e.property).mpr h₁)
  refine ⟨?_, ?_, ?_⟩
  · rw [sew_cc_perm hlast]
    simp only [sew, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact le_antisymm le_sup_left (sup_sameCycle_setoid_swap_le_iff.mpr ⟨le_rfl, hc⟩)
  · change cycleQuotientCount (pairing r * p) + 1 = _
    rw [hv', cycleQuotientCount_swap_mul_of_not_sameCycle hn]
  · change SameCycle.setoid (pairing r * p) = _
    rw [hv', sameCycle_setoid_swap_mul_of_not_sameCycle hn]

/-- Contract all non-loop edges of label one. Face circuits and labels are left unchanged:
only the pairing list changes. Every original neutral path now lies in a single vertex cycle.
The component partition and `V - E` are preserved. -/
public theorem contract_neutral (p : Perm D) (es : List (Band D)) (hd : Separate es) (lab : D → G)
    (hp : ∀ e ∈ es, lab e.val.1 * lab e.val.2 = 1)
    (hg : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1) :
    ∃ r : List (Band D), Separate r ∧ (∀ e ∈ r, lab e.val.1 * lab e.val.2 = 1) ∧
      (∀ d, (∀ e ∈ r, d ∉ ends e) → lab d = 1) ∧ (sew (disks p) r).cc = (sew (disks p) es).cc ∧
      (cycleQuotientCount (pairing r * p) + es.length =
        cycleQuotientCount (pairing es * p) + r.length) ∧
      ∀ x y, NeutralPath p es lab x y → (pairing r * p).SameCycle x y := by
  classical
  induction es using (measure (List.length (α := Band D))).wf.induction with
  | h es ih =>
    by_cases hx : ∃ e ∈ es, lab e.val.1 = 1 ∧ ¬(pairing es * p).SameCycle e.val.1 e.val.2
    · obtain ⟨e, hm, hx, hn⟩ := hx
      let rest := es.erase e
      have ps : es.Perm (e :: rest) := List.perm_cons_erase hm
      have hlen := ps.length_eq
      change es.length = rest.length + 1 at hlen
      obtain ⟨hcc, hcnt, hset⟩ := neutral_step p es hd e hm hn
      have hrest : Separate rest :=
        (List.pairwise_cons.mp ((ps.pairwise_iff List.Disjoint.symm).mp hd)).2
      have hpr (a : Band D) (ha : a ∈ rest) := hp a (ps.mem_iff.mpr (List.mem_cons_of_mem _ ha))
      have hgr (d : D) (ho : ∀ a ∈ rest, d ∉ ends a) : lab d = 1 := by
        by_cases here : d ∈ ends e
        · simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at here
          rcases here with rfl | rfl
          · exact hx
          · simpa only [hx, one_mul] using hp e hm
        · apply hg
          intro a ha
          rcases List.mem_cons.mp (ps.mem_iff.mp ha) with rfl | ha'
          · exact here
          · exact ho a ha'
      obtain ⟨r, hdr, hpl, hgl, hc, hE, hpath⟩ := ih rest (show rest.length < es.length by omega)
        hrest hpr hgr
      refine ⟨r, hdr, hpl, hgl, hc.trans hcc, ?_, fun x y t ↦ hpath x y ?_⟩
      · change cycleQuotientCount (pairing rest * p) + 1 = _ at hcnt
        omega
      · have incl : SameCycle.setoid (pairing es * p) ≤ SameCycle.setoid (pairing rest * p) :=
          hset ▸ le_sup_left
        induction t with
        | vertex h => exact .vertex (incl h)
        | edge a h₁ h₂ =>
          rcases List.mem_cons.mp (ps.mem_iff.mp h₁) with rfl | ha
          · apply NeutralPath.vertex
            change (SameCycle.setoid (pairing rest * p)) _ _
            rw [hset]
            exact sup_sameCycle_setoid_swap_iff.mpr
              (Or.inr (Or.inl ⟨SameCycle.refl _ _, SameCycle.refl _ _⟩))
          · exact .edge _ ha h₂
        | symm _ h => exact h.symm
        | trans _ _ h₁ h₂ => exact h₁.trans h₂
    · refine ⟨es, hd, hp, hg, rfl, rfl, fun x y t ↦ ?_⟩
      induction t with
      | vertex h => exact h
      | edge a he h => exact not_not.mp (fun hn ↦ hx ⟨a, he, h, hn⟩)
      | symm _ h => exact h.symm
      | trans _ _ h₁ h₂ => exact h₁.trans h₂

omit [Fintype D] in
private theorem sewn_cc_congr (S T : Perimeters D) (l : List (Band D)) (h : S.cc = T.cc) :
    (sew S l).cc = (sew T l).cc := by
  apply le_antisymm <;> apply sew_cc_le.mpr
  · exact (sew_cc_le (S := T) (es := l)).mp le_rfl |>.imp_left (fun hh ↦ h ▸ hh)
  · exact (sew_cc_le (S := S) (es := l)).mp le_rfl |>.imp_left (fun hh ↦ h.symm ▸ hh)

/-- Contract only the named edges. The new vertex relation is *exactly* the equivalence
relation generated by the old vertex cycles and these chosen pairs. Unchosen equal labels do
not cause identifications. Every removed dart carries label one. -/
public theorem contract_chosen (p : Perm D) (lab : D → G) (es cs : List (Band D))
    (hd : Separate es) (hn : cs.Nodup) (hc : cs ⊆ es)
    (hl : ∀ e ∈ cs, lab e.val.1 = 1 ∧ lab e.val.2 = 1) :
    ∃ r : List (Band D), r.Sublist es ∧
      (∀ e ∈ es, e ∉ r → lab e.val.1 = 1 ∧ lab e.val.2 = 1) ∧
      (sew (disks p) r).cc = (sew (disks p) es).cc ∧
      cycleQuotientCount (pairing r * p) + es.length =
        cycleQuotientCount (pairing es * p) + r.length ∧
      SameCycle.setoid (pairing r * p) = (sew (disks (pairing es * p)) cs).cc := by
  induction cs generalizing es with
  | nil => exact ⟨es, List.Sublist.refl _, fun _ h h' ↦ (h' h).elim, rfl, rfl, rfl⟩
  | cons e cs ih =>
    have he := hc List.mem_cons_self
    have hsub : cs ⊆ es := fun _ h ↦ hc (List.mem_cons_of_mem _ h)
    have htail := fun a (h : a ∈ cs) ↦ hl a (List.mem_cons_of_mem _ h)
    let v := pairing es * p
    by_cases atOne : v.SameCycle e.val.1 e.val.2
    · obtain ⟨r, hi, hh, hcc, hcnt, hr⟩ := ih es hd hn.of_cons hsub htail
      refine ⟨r, hi, hh, hcc, hcnt, hr.trans (sewn_cc_congr _ _ _ ?_)⟩
      change SameCycle.setoid v = SameCycle.setoid v ⊔ SameCycle.setoid (swap e.val.1 e.val.2)
      exact le_antisymm le_sup_left (sup_sameCycle_setoid_swap_le_iff.mpr ⟨le_rfl, atOne⟩)
    · obtain ⟨hcc, hv, hr⟩ := neutral_step p es hd e he atOne
      let rest := es.erase e
      have hss : rest.Sublist es := List.erase_sublist
      have hrest : cs ⊆ rest := fun a ha ↦
        (List.mem_erase_of_ne (show a ≠ e from fun eq ↦ hn.notMem (eq ▸ ha))).mpr (hsub ha)
      obtain ⟨r, hi, hh, hcc', hv', hc'⟩ := ih rest (hd.sublist hss) hn.of_cons hrest htail
      have len := (List.perm_cons_erase he).length_eq
      change es.length = rest.length + 1 at len
      change cycleQuotientCount (pairing rest * p) + 1 = cycleQuotientCount v at hv
      refine ⟨r, hi.trans hss, fun a ha hnr ↦ ?_, hcc'.trans hcc, ?_,
        hc'.trans (sewn_cc_congr _ _ _ hr)⟩
      · by_cases eq : a = e
        · exact eq ▸ hl e List.mem_cons_self
        · exact hh a ((List.mem_erase_of_ne eq).mpr ha) hnr
      · dsimp only [v] at hv; omega

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
