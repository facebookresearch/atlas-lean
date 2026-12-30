/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.CutIncidence
import Mathlib.Data.Set.Finite.Basic

/-!
# Rectangularization by successive cuts

When a bounded boundary has a negative turn, we change its starting
point, choose the opposite incidence at the side to split and introduce
a fresh vertex. Both the bounded faces and the exterior can be neighbors
of the chosen face. The number of negative turns over all faces decreases
strictly, while the exterior keeps its rectangular turn pattern.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
variable {V : Finset ℕ} {F : Multiset (List Step)} {l r : List Step}

/-- The angle condition for a rectangularized disk. On each face
of turn four, all turns are nonnegative. -/
def Rectangular (F : Multiset (List Step)) : Prop :=
  ∀ l ∈ F, rotation l = 4 → ∀ a ∈ l, 0 ≤ a.turn

namespace Disk

private theorem exchange (h : Disk V (l ::ₘ F)) (hr : Face r)
    (he : (r : Multiset Step) = ↑l) : Disk V (r ::ₘ F) := by
  have hs : steps (r ::ₘ F) = steps (l ::ₘ F) := by simp only [steps, Multiset.cons_bind, he]
  have hd : darts (r ::ₘ F) = darts (l ::ₘ F) := by rw [darts, hs]; rfl
  refine ⟨?_, ?_, hd.symm ▸ h.paired, hs.symm ▸ h.cover, hd.symm ▸ h.connected, ?_⟩
  · intro p hp
    rcases Multiset.mem_cons.mp hp with rfl | hp
    · exact hr
    · exact h.face _ (Multiset.mem_cons_of_mem hp)
  · have hrot : rotation r = rotation l := ((Multiset.coe_eq_coe.mp he).map Step.turn).sum_eq
    simpa only [Multiset.map_cons, Multiset.sum_cons, exteriorMark, hrot] using h.exterior
  · rw [hd, Multiset.card_cons]
    simpa only [Multiset.card_cons] using h.euler

private theorem present (h : Disk V F) (hn : ¬Rectangular F) :
    ∃ (s : Slit) (a : Step) (t : List Step) (G : Multiset (List Step)),
      a.edge = s.b.edge.rev ∧ Disk V (s.beforeCut a t G) ∧
      steps (s.beforeCut a t G) = steps F := by
  unfold Rectangular at hn
  push Not at hn
  obtain ⟨l, hl, hrot, hr⟩ := hn
  obtain ⟨s, hs⟩ := Slit.exists_of_reflex (h.face l hl) hrot hr
  have hm : s.b ∈ l := by
    rw [← Multiset.mem_coe, ← hs]
    simp [Slit.original]
  obtain ⟨r, hr, a, ha, he⟩ := h.mate hl hm
  obtain ⟨p, t, rfl⟩ := List.mem_iff_append.mp ha
  let G := (F.erase l).erase (p ++ a :: t)
  have hf : F = l ::ₘ (p ++ a :: t) ::ₘ G := by
    rw [show (p ++ a :: t) ::ₘ G = F.erase l from Multiset.cons_erase hr, Multiset.cons_erase hl]
  have ha' : Face (a :: (t ++ p)) :=
    (h.face _ (Multiset.mem_of_mem_erase hr)).rotate
  have hs' : (↑(a :: (t ++ p)) : Multiset Step) = ↑(p ++ a :: t) :=
    Multiset.coe_eq_coe.mpr (show ((a :: t) ++ p).Perm _ from List.perm_append_comm)
  refine ⟨s, a, t ++ p, G, he, ?_, ?_⟩
  · have hd : Disk V (l ::ₘ (p ++ a :: t) ::ₘ G) := hf ▸ h
    have hd' := hd.exchange (show Face s.original from s.face) hs
    rw [Multiset.cons_swap] at hd'
    have hw := hd'.exchange ha' hs'
    rw [Multiset.cons_swap] at hw
    exact hw
  · conv => rhs; rw [hf]
    simp only [Slit.beforeCut, steps, Multiset.cons_bind, hs, hs']

/-- A nonrectangular disk admits a single cut preserving all disk
conditions, with one fewer negative turn and with the change to
its edges witnessed by `EdgeCut`. -/
theorem cut (h : Disk V F) (hn : ¬Rectangular F) :
    ∃ W G, Disk W G ∧ reflexCount G + 1 = reflexCount F ∧ EdgeCut (V, darts F) (W, darts G) := by
  obtain ⟨s, a, t, G, he, hd, hs⟩ := h.present hn
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset V
  obtain ⟨hg, hc⟩ := s.disk a t G w hd he hw
  refine ⟨_, _, hg, ?_, ?_⟩
  · rw [s.reflex_change a t G w he, reflexCount, hs]
    rfl
  · have hd' : darts (s.beforeCut a t G) = darts F := by rw [darts, hs]; rfl
    rwa [hd'] at hc

/-- Every disk admits a finite sequence of edge subdivisions and
chord insertions ending at a disk with no reflex corners on any
bounded face. -/
theorem rectangularize {V : Finset ℕ} {F : Multiset (List Step)} (h : Disk V F) :
    ∃ W G, Disk W G ∧ Rectangular G ∧
      Relation.ReflTransGen EdgeCut (V, darts F) (W, darts G) := by
  by_cases hr : Rectangular F
  · exact ⟨V, F, h, hr, .refl⟩
  obtain ⟨W, G, hg, he, hc⟩ := h.cut hr
  obtain ⟨X, H, hd, hr, ht⟩ := hg.rectangularize
  exact ⟨X, H, hd, hr, .head hc ht⟩
termination_by reflexCount F
decreasing_by omega

end Disk

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
