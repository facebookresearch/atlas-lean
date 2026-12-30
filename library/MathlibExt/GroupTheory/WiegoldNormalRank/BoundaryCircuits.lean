/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.ChordLabels
public import MathlibExt.GroupTheory.WiegoldNormalRank.ConjugateProducts
public import MathlibExt.GroupTheory.WiegoldNormalRank.DiskMap
public import MathlibExt.GroupTheory.WiegoldNormalRank.ForestGauge
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Face enumerations in a finite dart map

Dart occurrences are distinct; a circuit's starting dart and the order of the face list are
auxiliary choices. A potential along an entire circuit forces its word product to be one.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm MetaMathlibExt

variable {D G : Type*} [DecidableEq D] [Group G]

/-- A face enumeration lists every dart exactly once and has no empty face. -/
public structure FaceList (fs : List (List D)) : Prop where
  /-- Distinct occurrences always use distinct dart names. -/
  nodup : fs.flatten.Nodup
  /-- Each dart occurs on a face. -/
  covers (d : D) : d ∈ fs.flatten
  /-- Every listed face has a starting dart. -/
  nonempty (f : List D) : f ∈ fs → f ≠ []

omit [DecidableEq D] in
/-- Reordering the face list does not alter the enumeration properties. -/
public theorem FaceList.perm {fs gs : List (List D)} (hf : FaceList fs) (h : fs.Perm gs) :
    FaceList gs := ⟨h.flatten.nodup hf.nodup, fun d ↦ h.flatten.mem_iff.mp (hf.covers d),
      fun f hm ↦ hf.nonempty f (h.mem_iff.mpr hm)⟩

/-- The cycles of distinct faces have disjoint supports, so their order does not matter. -/
public theorem facePerm_perm {fs gs : List (List D)} (hf : fs.flatten.Nodup) (h : fs.Perm gs) :
    facePerm fs = facePerm gs := by
  apply (h.map _).prod_eq'
  apply List.pairwise_map.mpr
  refine (List.nodup_flatten.mp hf).2.imp ?_
  intro a b hab
  apply Disjoint.commute
  intro z
  by_cases hz : z ∈ a
  · exact Or.inr (List.formPerm_apply_of_notMem (List.disjoint_left.mp hab hz))
  · exact Or.inl (List.formPerm_apply_of_notMem hz)

/-- On an occurrence in a listed circuit, the full face successor agrees with the successor
of that circuit even when the circuit is a singleton. -/
public theorem facePerm_on {fs : List (List D)} (hn : fs.flatten.Nodup) {f : List D} (hf : f ∈ fs)
    {d : D} (hd : d ∈ f) : facePerm fs d = f.formPerm d := by
  have perm := List.perm_cons_erase hf
  have sep := (List.nodup_append.mp (show (f ++ (fs.erase f).flatten).Nodup from
    perm.flatten.nodup hn)).2.2
  rw [facePerm_perm hn perm]
  change f.formPerm (facePerm (fs.erase f) d) = _
  rw [facePerm_outside _ (fun h ↦ sep d hd d h rfl)]

/-- The full successor permutation preserves membership in each circuit, in particular the
first circuit of a face enumeration. -/
public theorem head_iff_for_join {f : List D} {r : List (List D)} (h : FaceList (f :: r)) {z : D} :
    facePerm (f :: r) z ∈ f ↔ z ∈ f := by
  change f.formPerm (facePerm r z) ∈ f ↔ _
  rw [List.formPerm_mem_iff_mem]
  have hd := (List.nodup_append.mp (show (f ++ r.flatten).Nodup from h.nodup)).2.2
  constructor
  · intro hz
    by_contra hn
    have hf : facePerm r z ∉ r.flatten := fun hr ↦ hd _ hz _ hr rfl
    exact hn ((facePerm r).injective (facePerm_outside r hf) ▸ hz)
  · intro hz
    rwa [facePerm_outside r (fun hr ↦ hd _ hz _ hr rfl)]

/-- An injective renaming preserves the order on each individual circuit. -/
public theorem map_cycle {E : Type*} [DecidableEq E] (f : D → E) (inj : Function.Injective f)
    (l : List D) (hn : l.Nodup) (d : D) (hm : d ∈ l) :
    (l.map f).formPerm (f d) = f (l.formPerm d) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have hi' : i < (l.map f).length := by simpa using hi
  have h := List.formPerm_apply_getElem (l.map f) (hn.map inj) i hi'
  simpa only [List.length_map, List.getElem_map, List.formPerm_apply_getElem l hn i hi] using h

/-- Invariant names on the face successor are constant on all occurrences of a listed face. -/
public theorem FaceList.uniform {fs : List (List D)} (hf : FaceList fs) {C : Type*} (name : D → C)
    (h : ∀ d, name (facePerm fs d) = name d) {f : List D} (hm : f ∈ fs) {a b : D}
    (ha : a ∈ f) (hb : b ∈ f) : name a = name b := by
  have le : SameCycle.setoid f.formPerm ≤ Setoid.ker name := sameCycle_setoid_le_iff.mpr (by
    intro z
    by_cases hz : z ∈ f
    · exact ((congrArg name (facePerm_on hf.nodup hm hz).symm).trans (h z)).symm
    · change name z = name (f.formPerm z); rw [List.formPerm_apply_of_notMem hz])
  obtain ⟨x, u, rfl⟩ := List.exists_cons_of_ne_nil (hf.nonempty f hm)
  have nd := (List.nodup_flatten.mp hf.nodup).1 _ hm
  have all (z : D) (hz : z ∈ x :: u) : (x :: u).formPerm.SameCycle x z := by
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hz
    exact ⟨i, by simpa only [zpow_natCast, List.formPerm_pow_apply_head _ _ nd, Nat.mod_eq_of_lt hi]
      using eq⟩
  exact le ((all _ ha).symm.trans (all _ hb))

/-- Number each face, with the number constant under its successor. Face indices are distinct
even when the products of labels on two different faces agree. -/
public theorem FaceList.identifiers {fs : List (List D)} (fl : FaceList fs) :
    ∃ f : D → Fin fs.length, Function.Surjective f ∧ ∀ d, f (facePerm fs d) = f d := by
  classical
  have mem (d : D) : ∃ i : Fin fs.length, d ∈ fs.get i := by
    obtain ⟨g, hg, hd⟩ := List.mem_flatten.mp (fl.covers d)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    exact ⟨i, hd⟩
  choose f hf using mem
  have hd := (List.nodup_flatten.mp fl.nodup).2
  have unique (d : D) (i : Fin fs.length) (hi : d ∈ fs.get i) : f d = i := by
    by_contra neq
    rcases lt_or_gt_of_ne neq with h | h
    · exact List.disjoint_left.mp (hd.rel_get_of_lt h) (hf d) hi
    · exact List.disjoint_left.mp (hd.rel_get_of_lt h) hi (hf d)
  refine ⟨f, fun i ↦ ?_, fun d ↦ unique _ _ ?_⟩
  · obtain ⟨d, h⟩ := List.exists_mem_of_ne_nil _ (fl.nonempty (fs.get i) (fs.get_mem i))
    exact ⟨d, unique d i h⟩
  · rw [facePerm_on fl.nodup (fs.get_mem (f d)) (hf d)]
    exact List.formPerm_mem_iff_mem.mpr (hf d)

/-- If the map is connected and the face list has at least two entries, at least one edge
has its two darts in different faces. The chosen two faces can be put first. -/
public theorem pick_face_join {fs : List (List D)} (hf : FaceList fs) (es : List (Band D))
    (hc : (sew (disks (facePerm fs)) es).cc = ⊤) (hlen : 2 ≤ fs.length) :
    ∃ e ∈ es, ∃ f g r, fs.Perm (f :: g :: r) ∧ e.1.1 ∈ f ∧ e.1.2 ∈ g := by
  classical
  obtain ⟨f, fs, rfl⟩ := List.exists_cons_of_ne_nil (show fs ≠ [] by rintro rfl; simp at hlen)
  obtain ⟨z, hz⟩ : ∃ z, z ∈ f := List.exists_mem_of_ne_nil _ (hf.nonempty f List.mem_cons_self)
  obtain ⟨q, qs, hqs⟩ := List.exists_cons_of_ne_nil (show fs ≠ [] by rintro rfl; simp at hlen)
  have hq : q ∈ fs := hqs ▸ List.mem_cons_self
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hf.nonempty q (List.mem_cons_of_mem _ hq))
  have hsep := (List.nodup_append.mp (show (f ++ fs.flatten).Nodup from hf.nodup)).2.2
  have hv' : v ∉ f := fun e ↦ hsep v e v (List.mem_flatten.mpr ⟨q, hq, hv⟩) rfl
  have cross : ∃ e ∈ es, ¬ (e.1.1 ∈ f ↔ e.1.2 ∈ f) := by
    by_contra! hn
    let t := Setoid.ker (fun d : D ↦ decide (d ∈ f))
    have hall : (sew (disks (facePerm (f :: fs))) es).cc ≤ t := by
      apply sew_cc_le.mpr
      constructor
      · apply sameCycle_setoid_le_iff.mpr
        intro d
        exact decide_eq_decide.mpr (head_iff_for_join hf (z := d)).symm
      · intro e he
        exact decide_eq_decide.mpr (hn _ he)
    have eq : decide (z ∈ f) = decide (v ∈ f) := hall (hc ▸ trivial)
    simp [hz, hv'] at eq
  obtain ⟨e, he, hn⟩ := cross
  have other (x : D) (hx : x ∉ f) : ∃ g r, fs.Perm (g :: r) ∧ x ∈ g := by
    have hmem := hf.covers x
    rw [List.flatten_cons, List.mem_append] at hmem
    obtain ⟨g, hgf, hxg⟩ := List.mem_flatten.mp (hmem.resolve_left hx)
    exact ⟨g, _, List.perm_cons_erase hgf, hxg⟩
  by_cases h : e.1.1 ∈ f
  · obtain ⟨g, r, hp, hg⟩ := other e.1.2 (fun h' ↦ hn ⟨fun _ ↦ h', fun _ ↦ h⟩)
    exact ⟨e, he, f, g, r, hp.cons f, h, hg⟩
  · obtain ⟨g, r, hp, hg⟩ := other e.1.1 h
    have h' : e.1.2 ∈ f := by tauto
    exact ⟨e, he, g, f, r, (hp.cons f).trans (List.Perm.swap ..), hg, h'⟩

omit [DecidableEq D] in
private theorem telescope {p : Perm D} (u : D → G) (lab : D → G) (step : ∀ d, u (p d) = u d * lab d)
    (x : D) (k : ℕ) :
    u ((p ^ k) x) = u x * ((List.range k).map fun i : ℕ ↦ lab ((p ^ i) x)).prod := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, step, ih, List.prod_range_succ, mul_assoc]

/-- The single boundary word of a tree reduces to one, including when neutral marks have been
left in the face in place of previously deleted edges. -/
public theorem one_face_word [Fintype D] {f : List D} (hf : FaceList [f])
    (es : List (Band D)) (hd : Separate es) (lab : D → G)
    (hpair : ∀ e ∈ es, lab e.1.1 * lab e.1.2 = 1)
    (hgap : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1)
    (he : cycleQuotientCount (pairing es * f.formPerm) = es.length + 1) : (f.map lab).prod = 1 := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (hf.nonempty _ List.mem_cons_self)
  let f := x :: xs
  have neD : Nonempty D := ⟨x⟩
  have hn : f.Nodup := by simpa [f] using hf.nodup
  have reach (y : D) : f.formPerm.SameCycle x y := by
    have hmem : y ∈ f := by simpa [f] using hf.covers y
    obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, by simpa only [zpow_natCast, f, List.formPerm_pow_apply_head _ _ hn,
      Nat.mod_eq_of_lt hi] using hiy⟩
  obtain ⟨u, hu⟩ := one_face_potential f.formPerm (fun a b ↦ (reach a).symm.trans (reach b))
    es hd lab hpair hgap he
  have hw := telescope u lab hu x f.length
  have eq : ((List.range f.length).map fun i : ℕ ↦ (f.formPerm ^ i) x) = f := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp only [List.getElem_map, List.getElem_range, f, List.formPerm_pow_apply_head _ _ hn,
      Nat.mod_eq_of_lt hi]
  have heq := congrArg (List.map lab) eq
  rw [List.map_map] at heq
  change _ = u x * ((List.range f.length).map (lab ∘ fun i : ℕ ↦ (f.formPerm ^ i) x)).prod at hw
  rw [heq] at hw
  simpa [f, List.formPerm_pow_apply_head _ _ hn] using hw.symm

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
