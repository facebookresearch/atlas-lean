/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.Enclosure
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Preorder.Finite

/-! # Maximal crossing-free augmentation inside an outer triangle -/

namespace PlanarQueueNumber.Geometry

open SimpleGraph Filter

private theorem separated_sum {V : Type*} {G : SimpleGraph V} {f : V → ℝ × ℝ} {c : Fin 3 → ℝ × ℝ}
    (hs : Separated G f) (hc : ∀ v, Inside c (f v)) :
    Separated (G ⊕g (⊤ : SimpleGraph (Fin 3))) (Sum.elim f c) := by
  have collide (u v : V) (i j : Fin 3) (hij : i ≠ j) {p : ℝ × ℝ}
      (h₁ : p ∈ Segment (f u) (f v)) (h₂ : p ∈ Segment (c i) (c j)) : False :=
    (inside_segment (hc u) (hc v) h₁).not_on_side hij h₂
  have pigeon (i j k l : Fin 3) : ¬ (i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) := by
    revert i j k l
    decide
  intro u v x y huv hxy hux huy hvx hvy
  rcases u with u | i <;> rcases v with v | j <;> rcases x with x | k <;> rcases y with y | l <;>
    simp_all only [sum_adj, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true,
      top_adj, Sum.elim_inl, Sum.elim_inr]
  · exact hs u v x y huv hxy hux huy hvx hvy
  · exact fun ⟨_, h₁, h₂⟩ => collide u v k l hxy h₁ h₂
  · exact fun ⟨_, h₁, h₂⟩ => collide x y i j huv h₂ h₁
  · exact (pigeon i j k l ⟨huv, hxy, hux, huy, hvx, hvy⟩).elim

/-- **Enclosing maximal drawing.** A finite planar graph embeds in a maximal crossing-free
straight-line graph on the original vertices and three new ones. The new vertices bound a
counterclockwise triangle strictly enclosing the original vertices, and no three vertices of the
augmented drawing are collinear. Maximality is among graphs drawn on these same points. -/
public theorem exists_enclosed_maximal {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPlanar) :
    ∃ (f : V ⊕ Fin 3 → ℝ × ℝ) (H : SimpleGraph (V ⊕ Fin 3)),
      G ⊕g (⊤ : SimpleGraph (Fin 3)) ≤ H ∧ Maximal (fun K => CrossingFree K f) H ∧
      Function.Injective f ∧ (∀ u v w, u ≠ v → u ≠ w → v ≠ w → orient (f u) (f v) (f w) ≠ 0) ∧
      0 < orient (f (.inr 0)) (f (.inr 1)) (f (.inr 2)) ∧ ∀ v, Inside (f ∘ Sum.inr) (f (.inl v)) :=
        by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨f, hi, hf, _⟩ := generic_drawing hG
  obtain ⟨c, ho, hc⟩ := exists_enclosing f
  have he := enclosing_near (f := Sum.elim f c) ho hc
  obtain ⟨g, henc, hgi, hgf, htr⟩ := generic_drawing_near
    (separated_sum (separated_of_free hi hf) hc) he
  obtain ⟨H, hle, hmax⟩ := Finite.exists_le_maximal (p := fun K => CrossingFree K g) hgf
  exact ⟨g, H, hle, hmax, hgi, htr, henc⟩

end PlanarQueueNumber.Geometry
