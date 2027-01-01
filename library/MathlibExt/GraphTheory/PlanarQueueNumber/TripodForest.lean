/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.TriangleRegionSplit

/-! # A monochromatic forest joined by two sides of a rainbow triangle -/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph

private theorem label_eq_of_reachable {V D : Type*} {T : SimpleGraph V} {g : V → D}
    (h : ∀ u v, T.Adj u v → g u = g v) {x y : V} (hr : T.Reachable x y) : g x = g y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

private theorem acyclic_two_links {V D : Type*} {T : SimpleGraph V} {g : V → D}
    (ht : T.IsAcyclic) (h : ∀ u v, T.Adj u v → g u = g v) {a b c : V}
    (hab : g a ≠ g b) (hac : g a ≠ g c) (hbc : g b ≠ g c) :
    ((T ⊔ edge a b) ⊔ edge b c).IsAcyclic := by
  have hfirst := ht.sup_edge_of_not_reachable (fun hr => hab (label_eq_of_reachable h hr))
  apply hfirst.sup_edge_of_not_reachable
  intro hr
  have preserve (x y : V) (hxy : (T ⊔ edge a b).Adj x y) : (g x = g c) = (g y = g c) := by
    change T.Adj x y ∨ (edge a b).Adj x y at hxy
    rcases hxy with e | e
    · rw [h x y e]
    · rcases (edge_adj .. |>.mp e).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hac,hbc]
  have eqv := label_eq_of_reachable preserve hr
  exact hbc (eqv.mpr rfl)

/-- **Adding two sides to a colored forest.** In a forest with monochromatic edges, adding any two
different sides of a triangle with one corner of each of the three colors preserves acyclicity. -/
public theorem acyclic_rainbow_sides {V : Type*} {T : SimpleGraph V} (ht : T.IsAcyclic)
    (color : V → Fin 3) (hmono : ∀ u v, T.Adj u v → color u = color v)
    (q : Fin 3 → V) (hr : ∀ i, color (q i) = i) {i j : Fin 3} (hij : i ≠ j) :
    ((T ⊔ edge (q i) (q (i+1))) ⊔ edge (q j) (q (j+1))).IsAcyclic := by
  have consecutive (k : Fin 3) :
      ((T ⊔ edge (q k) (q (k+1))) ⊔ edge (q (k+1)) (q (k+1+1))).IsAcyclic := by
    apply acyclic_two_links ht hmono <;> simp only [hr] <;> fin_cases k <;> decide
  have alt : ∀ k l : Fin 3, k ≠ l → k+1 = l ∨ l+1 = k := by decide
  rcases alt _ _ hij with h | h
  · subst j; exact consecutive i
  · subst i; rw [sup_right_comm]; exact consecutive j

end PlanarQueueNumber.Geometry.Faces
