/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.VertexTransitiveEdgeConnectivity

namespace TransitiveEdgeConnectivityTest
open SimpleGraph TransitiveEdgeConnectivity Finset
open MathlibExt.Combinatorics.Optimization.ConstrainedForest (cutEdges)

-- Two triangles with corresponding vertices joined by three rungs.
private abbrev P := Fin 3 × Bool
private def prism : SimpleGraph P where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.2 = y.2 ∧ x.1 ≠ y.1)
  symm := ⟨fun _ _ h => h.elim (fun a => Or.inl ⟨a.1.symm, a.2.symm⟩)
    (fun b => Or.inr ⟨b.1.symm, b.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun a => a.2 rfl) (fun b => b.2 rfl)⟩
private instance : DecidableRel prism.Adj := fun x y => inferInstanceAs
  (Decidable ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.2 = y.2 ∧ x.1 ≠ y.1)))
private theorem prism_vt : prism.IsVertexTransitive := by
  intro x y; let a := Equiv.swap x.1 y.1; let b := Equiv.swap x.2 y.2
  let f : prism ≃g prism :=
    { toEquiv := a.prodCongr b
      map_rel_iff' := by
        intro u v; change (_ ∧ _ ∨ _ ∧ _) ↔ (_ ∧ _ ∨ _ ∧ _)
        simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, ne_eq,
          Equiv.apply_eq_iff_eq] }
  exact ⟨f, by apply Prod.ext <;> simp [f, a, b]⟩
private theorem prism_connected : prism.Connected := by
  constructor; intro x y
  let w : P := (x.1, y.2)
  have first : prism.Reachable x w := by
    by_cases e : x.2 = y.2
    · exact (show x = w from Prod.ext rfl e) ▸ Reachable.refl _
    · exact (show prism.Adj x w from Or.inl ⟨rfl, e⟩).reachable
  by_cases e : x.1 = y.1
  · exact (show w = y from Prod.ext e rfl) ▸ first
  · exact first.trans (show prism.Adj w y from Or.inr ⟨rfl, e⟩).reachable
private abbrev p : P := (0, false)
private theorem prism_degree : prism.degree p = 3 := by decide +kernel
example (k : ℕ) : prism.IsEdgeConnected k ↔ k ≤ 3 := by
  rw [mader prism prism_connected prism_vt p, prism_degree]
private def lower : Finset P := univ.filter fun x => x.2 = false
private def rungs : Finset (Sym2 P) := univ.image fun i : Fin 3 => s((i, false), (i, true))
example : cutEdges prism lower = rungs ∧ lower.card = 3 ∧ lowerᶜ.card = 3 := by
  rw [← boundary_eq]; decide +kernel
example : ¬(prism.deleteEdges (rungs : Set (Sym2 P))).Preconnected := by
  apply ((mem_minimumFailures prism prism_connected prism_vt p rungs).mp ?_).2
  rw [prism_degree]; decide +kernel
example : (minimumFailures prism 3).card = 7 ∧ ∀ x : P, cutEdges prism {x} ≠ rungs := by
  simp only [← boundary_eq]; decide +kernel
example (D : Set (Sym2 P)) (small : D.encard < 3) : (prism.deleteEdges D).Preconnected := by
  apply isEdgeConnected_iff.mp ((mader prism prism_connected prism_vt p 3).mpr prism_degree.ge)
  simpa using small

-- Regularity alone does not suffice. Subdivide the edge 0--1 in each of two
-- copies of K₄ with a new vertex 4, then join the two subdivision vertices.
private abbrev W := Fin 5 × Bool
private def linked (a b : Fin 5) : Prop :=
  (a < 4 ∧ b < 4 ∧ ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) ∨
  (a = 4 ∧ b < 2) ∨ (a < 2 ∧ b = 4)
private instance : DecidableRel linked := fun a b => by unfold linked; infer_instance
private def double := SimpleGraph.fromRel (fun x y : W =>
  (x.2 = y.2 ∧ linked x.1 y.1) ∨ (x.1 = 4 ∧ y.1 = 4))
private instance : DecidableRel double.Adj := fun x y => by
  unfold double; change Decidable (_ ≠ _ ∧ (_ ∨ _)); infer_instance
private def half : Finset W := univ.filter fun x => x.2 = false
private theorem cubic : ∀ x, double.degree x = 3 := by decide +kernel
private theorem double_connected : double.Connected := by
  have routes : ∀ x : W, x.1 = 4 ∨ double.Adj x (4, x.2) ∨
      (double.Adj x (0, x.2) ∧ double.Adj (0, x.2) (4, x.2)) := by decide +kernel
  have toHub (x : W) : double.Reachable x (4, x.2) := by
    rcases routes x with e | h | ⟨h, g⟩
    · exact (show x = (4, x.2) from Prod.ext e rfl) ▸ Reachable.refl _
    · exact h.reachable
    · exact h.reachable.trans g.reachable
  have road : ∀ b c : Bool, b = c ∨ double.Adj (4, b) (4, c) := by decide +kernel
  constructor; intro x y
  rcases road x.2 y.2 with e | h
  · apply (toHub x).trans; rw [e]; exact (toHub y).symm
  · exact (toHub x).trans (h.reachable.trans (toHub y).symm)
private theorem single_bridge : cutEdges double half = {s((4, false), (4, true))} := by
  rw [← boundary_eq]; decide +kernel
private theorem not_two : ¬double.IsEdgeConnected 2 := by
  intro h; have lower := (edgeConnected_iff_cuts double 2).mp h half
    (show Shore half by unfold Shore; decide +kernel)
  rw [single_bridge, card_singleton] at lower; omega
example : double.Connected ∧ (∀ x, double.degree x = 3) ∧ ¬double.IsVertexTransitive := by
  refine ⟨double_connected, cubic, fun vt => not_two ?_⟩
  apply (mader double double_connected vt ((0, false) : W) 2).mpr; rw [cubic]; decide

-- On one vertex there is never a separated pair, whatever threshold is requested.
example (G : SimpleGraph (Fin 1)) (k : ℕ) : G.IsEdgeConnected k := by
  intro u v; exact Subsingleton.elim u v ▸ IsEdgeReachable.refl _

end TransitiveEdgeConnectivityTest
