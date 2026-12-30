/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
public import MathlibExt.GroupTheory.WiegoldNormalRank.SewnVertices

/-!
# The capped Euler equality on the actual colored dart map

Vertex names give a lower bound on the vertex cycles; the polygon and exterior names give a
lower bound on the face cycles. These lower bounds already add up to the number of edges plus
two. Connectivity and the band Euler inequality force equality, with the very permutations
that govern the neutral turns.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Ribbon Equiv.Perm Monoid.Coprod
variable {n : ℕ} (s r : Fin n → ℕ)

private theorem named_face_bound {A : Type*} [Group A] (lab : CutDart s r → Syllable A)
    (arcs : List (Band (CutDart s r))) (fs : List (List (CutDart s r)))
    (h : EarLayout lab (cutDarts s r) arcs fs) (hn : 0 < n) (hr : ∀ i, 0 < r i) :
    fs.length + (1 + n) ≤ patchFaceCount (stemBands s r) arcs (cutDarts s r).formPerm
      (borderOrder s r) := by
  let f : RimNames r → Unit ⊕ Fin n := Sum.elim (fun _ ↦ Sum.inl ()) (fun j ↦ Sum.inr j.1)
  let outer (o : Border (stemBands s r)) := f (borderNames s r o)
  have onto : Function.Surjective outer := by
    rintro (⟨⟩ | i)
    · exact ⟨(borderNames s r).symm (.inl ⟨0, hn⟩), by simp [outer, f]⟩
    · exact ⟨(borderNames s r).symm (.inr ⟨i, ⟨0, hr i⟩⟩), by simp [outer, f]⟩
  have same (o : Border (stemBands s r)) : outer (borderOrder s r o) = outer o := by
    obtain ⟨p, rfl⟩ := (borderNames s r).symm.surjective o
    rw [borderOrder_step]
    cases p <;> simp [outer, f]
  obtain ⟨inner, hin, hi⟩ := h.face_identifiers (cutDarts_nodup s r) (mem_cutDarts s r)
  have H := patch_face_bound _ arcs (cutDarts s r).formPerm (borderOrder s r)
    inner outer hin onto hi same
  change Nat.card (Fin fs.length ⊕ (Unit ⊕ Fin n)) ≤ _ at H
  simpa [Nat.card_eq_fintype_card] using H

private theorem stem_count : (stemBands s r).length = ∑ i, s i := by
  simp [stemBands, List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]

private theorem full_cycle {D : Type*} [DecidableEq D] [Nonempty D] {l : List D} (hn : l.Nodup)
    (hm : ∀ d : D, d ∈ l) (x y : D) : l.formPerm.SameCycle x y := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by
    intro e; simpa [e] using hm (Classical.arbitrary D))
  have reach (z : D) : (a :: as).formPerm.SameCycle a z := by
    obtain ⟨i, hi, hh⟩ := List.getElem_of_mem (hm z)
    exact ⟨i, by simpa only [zpow_natCast, List.formPerm_pow_apply_head _ _ hn, Nat.mod_eq_of_lt hi]
      using hh⟩
  exact (reach x).symm.trans (reach y)

/-- The actual named patch is connected, not just of the correct Euler characteristic. -/
public theorem named_connected {A : Type*} [Group A] {lab : CutDart s r → Syllable A}
    {arcs : List (Band (CutDart s r))} {fs : List (List (CutDart s r))}
    (h : EarLayout lab (cutDarts s r) arcs fs) (hn : 0 < n) :
    let ss := stemBands s r
    let _dec : DecidableEq (PatchDart ss) := patchDecEq ss
    let p := patchSuccessor ss arcs (cutDarts s r).formPerm (borderOrder s r)
    (sew (disks p) (patchEdges ss arcs (borderList s r))).cc = ⊤ := by
  have ne : Nonempty (CutDart s r) := ⟨⟨⟨0, hn⟩, .inl ()⟩⟩
  exact patch_connected (h.separate (cutDarts_nodup ..)) (borderList_full s r)
    (fun d ↦ List.mem_flatMap.mp (h.cover.mem_iff.mpr (mem_cutDarts _ _ d)))
    (full_cycle (cutDarts_nodup ..) (mem_cutDarts s r)) _

/-- The capped assembled map is connected and spherical in the Euler-count sense. In particular
the raw polygon count gives the correct vertex and face counts *for this same sewn map*. -/
public theorem named_euler {A : Type*} [Group A] (lab : CutDart s r → Syllable A)
    (arcs : List (Band (CutDart s r))) (fs : List (List (CutDart s r)))
    (h : EarLayout lab (cutDarts s r) arcs fs) (hn : 0 < n)
    (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) :
    let ss := stemBands s r
    let bs := borderList s r
    let b := (cutDarts s r).formPerm
    let out := borderOrder s r
    let V := patchVertexCount ss arcs bs b out
    let F := patchFaceCount ss arcs b out
    V = (∑ i, s i) + (∑ i, r i) ∧ F = fs.length + (1 + n) ∧
      V + F = (patchEdges ss arcs bs).length + 2 := by
  intro ss bs b out V F
  have ne : Nonempty (CutDart s r) := ⟨⟨⟨0, hn⟩, .inl ()⟩⟩
  have sep := h.separate (cutDarts_nodup ..)
  have cov (d : CutDart s r) : ∃ e ∈ arcs, d ∈ ends e :=
    List.mem_flatMap.mp (h.cover.mem_iff.mpr (mem_cutDarts _ _ d))
  have cc := named_connected s r h hn
  have hχ := patch_euler_le ss arcs bs b out cc
  have v := named_vertex_bound hn hs hr arcs sep cov
  have f := named_face_bound s r lab arcs fs h hn hr
  have ed : (patchEdges ss arcs bs).length = (∑ i, s i) + arcs.length + (n + ∑ i, r i) := by
    rw [patchEdges_length, stem_count, borderList_length]
  have poly := h.count
  change V + F ≤ _ at hχ
  change _ ≤ V at v
  change _ ≤ F at f
  omega

/-- The minimum normal-closure expression, neutral turn paths, and uncapped Euler count are
realized simultaneously. Removing the outer cap and one cap per relator gives `χ = 1 - k`,
written without subtraction as `V + F_int + k = E + 1`. -/
public theorem minimal_colored_surface {A : Type*} [Group A] (w : List (Syllable A))
    (hw : Phase false w false) (a : A) (hne : a ≠ 1)
    (ha : Monoid.Coprod.inl a ∈ Subgroup.normalClosure {spellingValue w}) :
    ∃ (cs : List (ConjugateFactor (A ∗ A))) (path : A ∗ A → List (Syllable A)),
      (∀ g, spellingValue (path g) = g) ∧ (cs.map (factorValue (spellingValue w))).prod = inl a ∧
      cs.length ≤ (cs.map fun c ↦ c.2.val.natAbs).sum ∧
      (∀ ds : List (ConjugateFactor (A ∗ A)),
        (ds.map (factorValue (spellingValue w))).prod = inl a → cs.length ≤ ds.length) ∧
      let st (i : Fin cs.length) := paddedStem (path (cs.get i).1)
      let ri (i : Fin cs.length) := paddedRim w (cs.get i).2.val
      let s (i : Fin cs.length) := (st i).length
      let r (i : Fin cs.length) := (ri i).length
      let lab := cutLabel (fun i ↦ if i.val = 0 then a⁻¹ else 1) st ri
      let ss := stemBands s r
      let bs := borderList s r
      let b := (cutDarts s r).formPerm
      let outside := borderOrder s r
      ∃ arcs fs, EarLayout lab (cutDarts s r) arcs fs ∧
        InteriorTurnsNeutral ss arcs bs lab b outside ∧
        patchVertexCount ss arcs bs b outside + fs.length + cs.length =
          (patchEdges ss arcs bs).length + 1 := by
  obtain ⟨cs, path, hp, he, hd, hm, arcs, fs, layout, hturn⟩ :=
    minimal_neutral_turn_diagram w hw a hne ha
  refine ⟨cs, path, hp, he, hd, hm, arcs, fs, layout, hturn, ?_⟩
  have hn : 0 < cs.length := List.length_pos_iff.mpr (by
    intro eq
    rw [eq, List.map_nil, List.prod_nil] at he
    exact hne (Monoid.Coprod.inl_injective (he.symm.trans (map_one _).symm)))
  have hr (i : Fin cs.length) : 0 < (paddedRim w (cs.get i).2.val).length := by
    unfold paddedRim
    split <;> simp
  obtain ⟨_, hf, hχ⟩ := named_euler _ _ _ arcs fs layout hn (fun i ↦ Nat.zero_lt_succ _) hr
  omega

end MathlibExt.GroupTheory.WiegoldNormalRank
