/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Refinement
import Mathlib.Tactic.FinCases

/-!
# Counting the incidences changed by a cut

Cut one face and subdivide the opposite side on its neighbor.
The three affected old steps are replaced by seven. The extra four
incidences account for the subdivision and the chord. The old
quadrants are preserved as a multiset, the new vertex contributes
precisely four, and the number of right turns decreases by one.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
open StatMech.Onsager
open scoped Fin.CommRing

namespace Slit

variable (s : Slit) (a : Step) (t : List Step) (F : Multiset (List Step)) (w : ℕ)

/-- Two affected faces, with the neighboring face started at the
side opposite the cut, and an arbitrary multiset of remaining faces. -/
def beforeCut : Multiset (List Step) :=
  s.original ::ₘ (a :: t) ::ₘ F

/-- The three resulting boundaries together with all unaffected faces. -/
def afterCut : Multiset (List Step) :=
  s.first w ::ₘ s.second w ::ₘ a.divide w t ::ₘ F

private def unchanged : Multiset Step :=
  ↑s.p + (↑s.q + (↑t + steps F))

private theorem before_steps :
    steps (s.beforeCut a t F) = s.a ::ₘ s.b ::ₘ a ::ₘ s.unchanged t F := by
  simp only [beforeCut, original, unchanged, steps, Multiset.cons_bind, ← Multiset.coe_add,
    ← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons, add_assoc]
  simp only [← Multiset.singleton_add]
  ac_rfl

private theorem after_steps :
    steps (s.afterCut a t F w) = (⟨s.a.arrive + 2, s.a.edge⟩ : Step) ::ₘ
      ⟨s.b.arrive, {s.b.edge with dst := w}⟩ ::ₘ ⟨s.b.edge.dir, (s.chord w).rev⟩ ::ₘ
      ⟨s.a.arrive, s.chord w⟩ ::ₘ ⟨s.a.arrive, {s.b.edge with src := w}⟩ ::ₘ
      ⟨a.arrive, {a.edge with dst := w}⟩ ::ₘ ⟨a.edge.dir, {a.edge with src := w}⟩ ::ₘ
      s.unchanged t F := by
  simp only [afterCut, first, second, Step.divide, unchanged, steps, Multiset.cons_bind,
    ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add,
    Multiset.add_cons, add_zero]
  simp only [← Multiset.singleton_add]
  ac_rfl

/-- For opposite sides, the edge multisets before and after have a
common remainder after accounting for the split edge and the chord. -/
theorem edge_change (he : a.edge = s.b.edge.rev) :
    ∃ R, darts (s.beforeCut a t F) = pairOf s.b.edge + R ∧
      darts (s.afterCut a t F w) = cutDarts s.b.edge w s.a.edge.src s.a.arrive + R := by
  refine ⟨s.a.edge ::ₘ (s.unchanged t F).map Step.edge, ?_, ?_⟩
  · rw [darts, before_steps]
    simp only [Multiset.map_add, Multiset.map_singleton, he, pairOf, ← Multiset.singleton_add]
    ac_rfl
  rw [darts, after_steps]
  simp only [Multiset.map_add, Multiset.map_singleton, he, cutDarts, pairOf, chord, Dart.rev,
    ← Multiset.singleton_add]
  ac_rfl

private theorem local_turns (he : a.edge = s.b.edge.rev) :
    (⟨s.a.arrive + 2, s.a.edge⟩ : Step).turn = 1 ∧
    (⟨s.b.edge.dir, (s.chord w).rev⟩ : Step).turn = 1 ∧
    (⟨s.a.arrive, s.chord w⟩ : Step).turn = 0 ∧
    (⟨s.a.arrive, {s.b.edge with src := w}⟩ : Step).turn = 1 ∧
    (⟨a.edge.dir, {a.edge with src := w}⟩ : Step).turn = 0 := by
  simp only [Step.turn, chord, he, Dart.rev, s.perpendicular, (s.a.right s.right).2]
  exact (by decide : ∀ i : Fin 4, ons_turnPow (i + 2) (i - 1) = 1 ∧
    ons_turnPow (i + 1) (i + 2) = 1 ∧ ons_turnPow i i = 0 ∧
    ons_turnPow i (i + 1) = 1 ∧ ons_turnPow (i + 1 + 2) (i + 1 + 2) = 0) _

/-- Cutting a reflex corner and subdividing its opposite incidence
removes exactly one right turn across the full boundary lists. -/
theorem reflex_change (he : a.edge = s.b.edge.rev) :
    reflexCount (s.afterCut a t F w) + 1 = reflexCount (s.beforeCut a t F) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := s.local_turns a w he
  have h₆ : (⟨s.b.arrive, {s.b.edge with dst := w}⟩ : Step).turn = s.b.turn := rfl
  have h₇ : (⟨a.arrive, {a.edge with dst := w}⟩ : Step).turn = a.turn := rfl
  simp only [reflexCount, before_steps, after_steps, Multiset.map_cons, Multiset.sum_cons,
    Step.reflex, s.right, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    ↓reduceIte, not_lt.mpr (show (0 : ℤ) ≤ 1 by decide), lt_self_iff_false]
  omega

private theorem corner_sectors (s : Slit) (w : ℕ) :
    (⟨s.a.arrive + 2, s.a.edge⟩ : Step).sectors +
      (⟨s.a.arrive, s.chord w⟩ : Step).sectors = s.a.sectors := by
  have h₁ : (⟨s.a.arrive + 2, s.a.edge⟩ : Step).turn = 1 :=
    (s.local_turns ⟨0, s.b.edge.rev⟩ w rfl).1
  have h₂ : (⟨s.a.arrive, s.chord w⟩ : Step).turn = 0 :=
    (s.local_turns ⟨0, s.b.edge.rev⟩ w rfl).2.2.1
  have h₃ : s.a.edge.dir + 1 = s.a.arrive := by rw [(s.a.right s.right).2, sub_add_cancel]
  have h₄ : s.a.edge.dir + 2 = s.a.arrive + 1 := by
    rw [(s.a.right s.right).2]
    exact (by decide : ∀ i : Fin 4, i - 1 + 2 = i + 1) _
  simp only [Step.sectors, h₁, h₂, (s.a.right s.right).1, h₃, h₄,
    show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 0 by decide, zero_ne_one,
    ↓reduceIte, Multiset.cons_add, zero_add]
  rfl

private theorem new_sectors (he : a.edge = s.b.edge.rev) :
    (⟨s.b.edge.dir, (s.chord w).rev⟩ : Step).sectors +
      (⟨s.a.arrive, {s.b.edge with src := w}⟩ : Step).sectors +
      (⟨a.edge.dir, {a.edge with src := w}⟩ : Step).sectors = quadrants w := by
  obtain ⟨-, h₂, -, h₄, h₅⟩ := s.local_turns a w he
  have hd : a.edge.dir = s.a.arrive + 3 := by
    rw [he]
    change s.b.edge.dir + 2 = _
    rw [s.perpendicular]
    exact (by decide : ∀ i : Fin 4, i + 1 + 2 = i + 3) _
  have hz : a.edge.dir + 1 = s.a.arrive := by
    rw [hd]
    exact (by decide : ∀ i : Fin 4, i + 3 + 1 = i) _
  rw [← quadrants_split w s.a.arrive]
  simp only [Step.sectors, h₂, h₄, h₅, ↓reduceIte, zero_ne_one, Multiset.cons_add,
    Multiset.zero_add]
  simp only [chord, Dart.rev, hz]
  simp only [hd, s.perpendicular, ← Multiset.singleton_add,
    Multiset.insert_eq_cons, add_zero]
  ac_rfl

/-- The multiset of occupied quadrants gains just the four at the
subdivision point when the neighboring side is the reverse incidence. -/
theorem sector_change (he : a.edge = s.b.edge.rev) :
    (steps (s.afterCut a t F w)).bind Step.sectors =
      quadrants w + (steps (s.beforeCut a t F)).bind Step.sectors := by
  have hb : (⟨s.b.arrive, {s.b.edge with dst := w}⟩ : Step).sectors = s.b.sectors := rfl
  have ha : (⟨a.arrive, {a.edge with dst := w}⟩ : Step).sectors = a.sectors := rfl
  simp only [after_steps, before_steps, Multiset.cons_bind, ha, hb]
  rw [← s.corner_sectors w, ← s.new_sectors a w he]
  ac_rfl

/-- Cutting the bounded face and subdividing its neighbor along the
opposite side preserves the disk conditions when the new label is
fresh. The new edge set is obtained by an `EdgeCut`. -/
theorem disk {V : Finset ℕ} (h : Disk V (s.beforeCut a t F)) (he : a.edge = s.b.edge.rev)
    (hw : w ∉ V) :
    Disk (insert w V) (s.afterCut a t F w) ∧
      EdgeCut (V, darts (s.beforeCut a t F)) (insert w V, darts (s.afterCut a t F w)) := by
  have hl : s.original ∈ s.beforeCut a t F := by simp [beforeCut]
  have hr : a :: t ∈ s.beforeCut a t F := by simp [beforeCut]
  have hv : s.a.edge.src ∈ V := h.bases hl (by simp [original, bases])
  obtain ⟨hf, hg⟩ := s.faces (fun e => hw (h.bases hl e))
  have ht := Step.face_divide (h.face _ hr) (w := w) (fun e => hw (h.bases hr e))
  obtain ⟨R, h₁, h₂⟩ := s.edge_change a t F w he
  constructor
  · constructor
    · intro l h'
      simp only [afterCut, Multiset.mem_cons] at h'
      rcases h' with rfl | rfl | rfl | h'
      · exact hf
      · exact hg
      · exact ht
      · exact h.face _ (by simp [beforeCut, h'])
    · have hb : rotation s.original = 4 := by
        have h₀ := (s.a.right s.right).1
        have h₃ := s.prefix_turn
        have h₄ := s.suffix_turn
        simp only [original, rotation, List.map_cons, List.map_append, List.sum_cons,
          List.sum_append] at h₃ h₄ ⊢
        omega
      have ho := h.exterior
      obtain ⟨ha, hc⟩ := s.turns w
      simpa [beforeCut, afterCut, exteriorMark, hb, ha, hc, Step.rotation_divide] using ho
    · have hp := h.paired
      rw [h₁] at hp
      rw [h₂]
      exact paired_cut hp
    · rw [sector_change s a t F w he, h.cover, Finset.insert_val_of_notMem hw,
        Multiset.cons_bind]
    · have hc := h.connected
      rw [h₁] at hc
      rw [h₂]
      exact hc.cut hv
    · have hu := h.euler
      rw [h₁] at hu
      rw [h₂]
      have heq : (s.afterCut a t F w).card = (s.beforeCut a t F).card + 1 := by
        simp [beforeCut, afterCut]
      rw [heq]
      exact euler_cut hw hu
  rw [h₁, h₂]
  exact .cut hw hv

end Slit

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
