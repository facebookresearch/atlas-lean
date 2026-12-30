/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.FaceIncidence
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Split
import Mathlib.Tactic.FinCases

/-!
# Refining the edge incidences of a disk

An edge subdivision replaces both orientations by the corresponding
two-step paths. A chord joins an old vertex to the subdivision vertex.
Recording these changes separately from the new faces allows the cut
to be undone by removing the chord and suppressing the straight vertex.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
open scoped Fin.CommRing

/-- Both orientations of an edge. -/
def pairOf (e : Dart) : Multiset Dart := e ::ₘ {e.rev}

/-- Replace an edge by two collinear pieces ending and starting at
`w` and add a chord from `v` with heading `i`, in both orientations. -/
def cutDarts (e : Dart) (w v : ℕ) (i : Fin 4) : Multiset Dart :=
  pairOf {e with dst := w} + pairOf {e with src := w} + pairOf ⟨v, i, w⟩

/-- A subdivision and chord insertion with fresh vertex, recorded
only on vertex sets and multiset edge incidences. -/
inductive EdgeCut : Finset ℕ × Multiset Dart → Finset ℕ × Multiset Dart → Prop
  | cut {V : Finset ℕ} {R : Multiset Dart} {e : Dart} {w v : ℕ} {i : Fin 4}
      (hw : w ∉ V) (hv : v ∈ V) :
      EdgeCut (V, pairOf e + R) (insert w V, cutDarts e w v i + R)

variable {V : Finset ℕ} {R : Multiset Dart} {e : Dart} {w v : ℕ} {i : Fin 4}

private theorem pair_map (e : Dart) : (pairOf e).map Dart.rev = pairOf e := by
  simp only [pairOf, Multiset.map_cons, Multiset.map_singleton, Dart.rev_rev]
  exact Multiset.cons_swap _ _ _

/-- Reversal symmetry is preserved by subdivision and adding both
orientations of the chord. -/
theorem paired_cut (hp : (pairOf e + R).map Dart.rev = pairOf e + R) :
    (cutDarts e w v i + R).map Dart.rev = cutDarts e w v i + R := by
  rw [Multiset.map_add, pair_map, add_right_inj] at hp
  simp only [cutDarts, Multiset.map_add, pair_map, hp]

/-- Subdivision with a chord from an old vertex preserves vertex
connectivity in the coloring formulation. -/
theorem VertexConnected.cut (hc : VertexConnected V (pairOf e + R)) (hv : v ∈ V) :
    VertexConnected (insert w V) (cutDarts e w v i + R) := by
  intro c h
  have he : c e.src = c e.dst := by
    calc
      c e.src = c w := h {e with dst := w} (by simp [cutDarts, pairOf])
      _ = c e.dst := h {e with src := w} (by simp [cutDarts, pairOf])
  obtain ⟨b, hb⟩ := hc c (by
    intro a ha
    simp only [pairOf, Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with (rfl | rfl) | h'
    · exact he
    · exact he.symm
    · exact h _ (Multiset.mem_add.mpr (Or.inr h')))
  refine ⟨b, fun u hu => ?_⟩
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact (h ⟨v, i, u⟩ (by simp [cutDarts, pairOf])).symm.trans (hb v hv)
  exact hb u hu

/-- Given the Euler identity, inserting a fresh subdivision vertex with a chord
preserves it with four more directed incidences and one more face in the count. -/
theorem euler_cut {m : ℕ} (hw : w ∉ V)
    (h : 2 * V.card + 2 * m = (pairOf e + R).card + 4) :
    2 * (insert w V).card + 2 * (m + 1) = (cutDarts e w v i + R).card + 4 := by
  simp only [Finset.card_insert_of_notMem hw, cutDarts, pairOf, Multiset.card_add,
    Multiset.card_cons, Multiset.card_singleton] at h ⊢
  omega

namespace Step

/-- Split the initial step of a list of sides at a new vertex, keeping
the original heading for the continuation. -/
def divide (a : Step) (w : ℕ) (t : List Step) : List Step :=
  ⟨a.arrive, {a.edge with dst := w}⟩ :: ⟨a.edge.dir, {a.edge with src := w}⟩ :: t

/-- Subdividing a side without bending it leaves the rotation unchanged. -/
theorem rotation_divide (a : Step) (w : ℕ) (t : List Step) :
    rotation (a.divide w t) = rotation (a :: t) := by
  simp [divide, rotation, turn, StatMech.Onsager.ons_turnPow]

/-- A simple face remains a face when its first side is subdivided
at a fresh vertex. This also holds for the exterior. -/
theorem face_divide {a : Step} {t : List Step} (hf : Face (a :: t))
    (hw : w ∉ bases (a :: t)) : Face (a.divide w t) := by
  obtain ⟨x, hx⟩ := hf.cycle
  rw [Trace] at hx
  refine ⟨⟨x, hx.1, hx.2.1, rfl, ?_, hx.2.2⟩, ?_, ?_⟩
  · exact (by decide : ∀ i : Fin 4, i ≠ i + 2) _
  · have h := hf.simple
    simp only [divide, bases, List.map_cons, List.nodup_cons, List.mem_cons] at h hw ⊢
    grind
  · rw [rotation_divide]
    refine hf.angle.imp_right fun ⟨h, he⟩ => ⟨h, fun b hb => ?_⟩
    simp only [divide, List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact he a (by simp)
    · simp [turn, StatMech.Onsager.ons_turnPow]
    exact he _ (List.mem_cons_of_mem _ hb)

end Step

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
