/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.FanForest
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Lanes
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Replacement
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Triangle
import Mathlib.Tactic.Linarith

/-!
# Drawing the subdivided fan graph

Each used port points toward the corresponding neighbor in the source drawing. Fill in unused
ports by distinct directions on the unit circle, then place the fan in the triangle of these
three directions. The same radius works for all disks. Finally, separate the parallel copies.
-/

open Set Sum
open NormedSpace renaming normalize → dir

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan

variable {V E : Type} {w : Wiring V E} {p : V → ℂ} {R : V → V → Prop}

/-- Distinct edges have distinct unordered pairs of end disks. -/
@[expose] public def Simple (w : Wiring V E) : Prop := ∀ e f,
  ((w e).1.1 = (w f).1.1 ∧ (w e).2.1 = (w f).2.1) ∨
  ((w e).1.1 = (w f).2.1 ∧ (w e).2.1 = (w f).1.1) → e = f

private def outgoing (w : Wiring V E) (v : V) (i : Fin 3) (u : V) : Prop :=
  ∃ e, ((w e).1 = (v, i) ∧ (w e).2.1 = u) ∨ ((w e).2 = (v, i) ∧ (w e).1.1 = u)

private theorem unit_points : {z : ℂ | ‖z‖ = 1}.Infinite := by
  let f (x : ℝ) := dir (⟨1, x⟩ : ℂ)
  have hn (x : ℝ) : (⟨1, x⟩ : ℂ) ≠ 0 := by simp [Complex.ext_iff]
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨r, _, hr⟩ := ((NormedSpace.sameRay_iff_normalize_eq_of_ne (hn x) (hn y)).mpr
      he).exists_pos_left (hn x) (hn y)
    have h1 := congrArg Complex.re hr
    simp at h1
    simpa [h1] using congrArg Complex.im hr
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨x, rfl⟩
  exact NormedSpace.norm_normalize (hn x)

private theorem directions (hp : Clear R p) {v a b : V} (ha : Stroke R v a)
    (hb : Stroke R v b) (hva : v ≠ a) (hvb : v ≠ b)
    (he : dir (p a - p v) = dir (p b - p v)) : a = b := by
  have h₁ := sub_ne_zero.mpr (hp.inj.ne hva.symm)
  have h₂ := sub_ne_zero.mpr (hp.inj.ne hvb.symm)
  obtain ⟨r, hr, eq⟩ := ((NormedSpace.sameRay_iff_normalize_eq_of_ne h₁ h₂).mpr
    he).exists_pos_left h₁ h₂
  rcases le_total r 1 with h | h
  · have hx : p b ∈ segment ℝ (p v) (p a) := by
      rw [segment_eq_image']
      exact ⟨r, ⟨hr.le, h⟩, by simp [eq]⟩
    exact ((hp.vertex ha hx).resolve_left hvb.symm).symm
  · have hx : p a ∈ segment ℝ (p v) (p b) := by
      rw [segment_eq_image']
      refine ⟨r⁻¹, ⟨inv_nonneg.mpr hr.le, inv_le_one_of_one_le₀ h⟩, ?_⟩
      change p v + r⁻¹ • (p b - p v) = p a
      rw [← eq, inv_smul_smul₀ hr.ne', add_sub_cancel]
    exact (hp.vertex hb hx).resolve_left hva.symm

/-- For a vertex in a clear drawing, the directions to distinct neighbors assigned to
distinct slots of `Fin 3` extend to three distinct unit vectors. -/
public theorem extend_rays (hp : Clear R p) (v : V) (r : Fin 3 → V → Prop)
    (st : ∀ i b, r i b → Stroke R v b ∧ v ≠ b)
    (left : ∀ i j b, r i b → r j b → i = j) (right : ∀ i a b, r i a → r i b → a = b) :
    ∃ u : Fin 3 → ℂ, (∀ i, ‖u i‖ = 1) ∧ Function.Injective u ∧
      ∀ i b, r i b → u i = dir (p b - p v) := by
  classical
  let A := {i : Fin 3 // ∃ b, r i b}
  let other (i : A) := i.property.choose
  have ho (i : A) : r i (other i) := i.property.choose_spec
  have ok (i : A) := st i (other i) (ho i)
  let g (i : A) := dir (p (other i) - p v)
  have gi : Function.Injective g := by
    intro i j hij
    have hv := directions hp (ok i).1 (ok j).1 (ok i).2 (ok j).2 hij
    exact Subtype.ext (left i j (other j) (hv ▸ ho i) (ho j))
  let T := {z : ℂ | ‖z‖ = 1} \ range g
  let _ : Infinite T := (unit_points.sdiff (finite_range g)).to_subtype
  let fill (i : Fin 3) := (Infinite.natEmbedding T i.val).val
  have fi : Function.Injective fill := Subtype.val_injective.comp
    ((Infinite.natEmbedding T).injective.comp Fin.val_injective)
  have dis : Disjoint (range g) (range fill) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨i, rfl⟩
    exact (Infinite.natEmbedding T i.val).property.2 hx
  let inc : A → Fin 3 := Subtype.val
  have ii : Function.Injective inc := Subtype.val_injective
  refine ⟨Function.extend inc g fill, ?_, ii.extend_of_disjoint gi fi dis, ?_⟩
  · intro i
    rw [Function.extend_def]
    split
    · exact NormedSpace.norm_normalize (sub_ne_zero.mpr (hp.inj.ne (ok _).2.symm))
    · exact (Infinite.natEmbedding T i.val).property.1
  · intro i b hi
    let j : A := ⟨i, b, hi⟩
    change Function.extend inc g fill (inc j) = _
    rw [ii.extend_apply]
    simp [g, right i _ b (ho j) hi]

private theorem ports (hp : Clear R p) (hw : Exclusive w) (hs : Simple w)
    (hd : ∀ e, (w e).1.1 ≠ (w e).2.1) (he : ∀ e, Stroke R (w e).1.1 (w e).2.1) (v : V) :
    ∃ u : Fin 3 → ℂ, (∀ i, ‖u i‖ = 1) ∧ Function.Injective u ∧
      ∀ i b, outgoing w v i b → u i = dir (p b - p v) := by
  apply extend_rays hp v (outgoing w v)
  · rintro i b ⟨e, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · rw [← h', ← show (w e).1.1 = v from congrArg Prod.fst h]
      exact ⟨he e, hd e⟩
    · rw [← h', ← show (w e).2.1 = v from congrArg Prod.fst h]
      exact ⟨(he e).symm, (hd e).symm⟩
  · rintro i j b ⟨e, he'⟩ ⟨e', he''⟩
    have heq : e = e' := by
      apply hs
      rcases he' with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases he'' with ⟨k, k'⟩ | ⟨k, k'⟩ <;>
        simp [h, h', k, k']
    subst e'
    have := hd e
    rcases he' with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases he'' with ⟨k, _⟩ | ⟨k, _⟩
    · exact (Prod.mk.inj (h.symm.trans k)).2
    · simp [h, k] at this
    · simp [h, k] at this
    · exact (Prod.mk.inj (h.symm.trans k)).2
  · rintro i a b ⟨e, h⟩ ⟨f, k⟩
    have h' := hw (v, i) e f (h.imp (fun h => h.1.symm) (fun h => h.1.symm))
      (k.imp (fun k => k.1.symm) (fun k => k.1.symm))
    subst f
    have := hd e
    rcases h with ⟨h, he⟩ | ⟨h, he⟩ <;> rcases k with ⟨k, ke⟩ | ⟨k, ke⟩
    · exact he.symm.trans ke
    · simp [h, k] at this
    · simp [h, k] at this
    · exact he.symm.trans ke

private theorem classify {a b : Site V} (h : Stroke (Link w) a b) :
    (a.1 = b.1 ∧ Stroke SpokeOrRim a.2 b.2) ∨
      ∃ e, (a = ((w e).1.1, port (w e).1.2) ∧ b = ((w e).2.1, port (w e).2.2)) ∨
        (a = ((w e).2.1, port (w e).2.2) ∧ b = ((w e).1.1, port (w e).1.2)) := by
  rcases h with rfl | ⟨⟨v, k⟩ | ⟨e, b⟩, h⟩ | ⟨⟨v, k⟩ | ⟨e, b⟩, h⟩
  · exact .inl ⟨rfl, .inl rfl⟩
  all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · exact .inl ⟨rfl, .inr (.inl ⟨k, rfl⟩)⟩
  · exact .inr ⟨e, .inl ⟨rfl, rfl⟩⟩
  · exact .inl ⟨rfl, .inr (.inr ⟨k, rfl⟩)⟩
  · exact .inr ⟨e, .inr ⟨rfl, rfl⟩⟩

private theorem layout (hp : Clear R p) (hw : Exclusive w) (hs : Simple w)
    (hd : ∀ e, (w e).1.1 ≠ (w e).2.1) (he : ∀ e, Stroke R (w e).1.1 (w e).2.1) :
    ∃ q : Site V → ℂ, Replacement R p (Link w) Prod.fst q := by
  choose u hu hi ho using ports hp hw hs hd he
  choose q hq hb hr using fun v => triangle (hu v) (hi v)
  refine ⟨fun a => q a.1 a.2, ?_, fun a => hb _ _, ?_, ?_⟩
  · intro a b h
    rcases classify h with ⟨h', _⟩ | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .inl h'
    · exact he e
    · exact (he e).symm
  · have aux {a b : Site V} (h : Stroke (Link w) a b) (heq : a.1 = b.1) :
        Stroke SpokeOrRim a.2 b.2 := by
      rcases classify h with h | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h.2
      · exact (hd e heq).elim
      · exact (hd e heq.symm).elim
    rintro ⟨v, i⟩ ⟨w', j⟩ ⟨x, k⟩ ⟨y, l⟩ h h' rfl rfl rfl h₁ h₂ h₃ h₄
    exact hq v (aux h rfl) (aux h' rfl) (fun e => h₁ (Prod.ext rfl e))
      (fun e => h₂ (Prod.ext rfl e)) (fun e => h₃ (Prod.ext rfl e)) (fun e => h₄ (Prod.ext rfl e))
  · intro a b h hn
    rcases classify h with h | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hn h.1).elim
    · exact (hr _ _).trans (ho _ _ _ ⟨e, .inl ⟨rfl, rfl⟩⟩)
    · exact (hr _ _).trans (ho _ _ _ ⟨e, .inr ⟨rfl, rfl⟩⟩)

/-- Replacing vertices of a finite clear drawing by fans preserves planarity after full
subdivision, provided the source edges join different vertices, have no parallel copies,
follow strokes of the drawing and use each port at most once. -/
public theorem planar [Finite V] [Finite E] (hp : Clear R p) (hw : Exclusive w) (hs : Simple w)
    (hd : ∀ e, (w e).1.1 ≠ (w e).2.1) (he : ∀ e, Stroke R (w e).1.1 (w e).2.1) :
    (graph w).IsPlanar := by
  obtain ⟨q, hq⟩ := layout hp hw hs hd he
  obtain ⟨_, _, h⟩ := Replacement.exists_clear hp hq
  exact planar_of_links h hd

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan
