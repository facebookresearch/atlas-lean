/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.MulticolorTriangleRamseyProduct
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace SimpleGraph

open TopEdgeLabeling

-- Distinct first coordinates use the first palette, equal ones the second.
example (C : TopEdgeLabeling (Fin 2) (Fin 3)) (D : TopEdgeLabeling (Fin 2) (Fin 4)) :
    (C.lexProduct D).get (0, 0) (1, 0) (by decide) = .inl (C.get 0 1 (by decide)) ∧
      (C.lexProduct D).get (0, 0) (1, 1) (by decide) = .inl (C.get 0 1 (by decide)) ∧
      (C.lexProduct D).get (1, 0) (1, 1) (by decide) = .inr (D.get 0 1 (by decide)) :=
  ⟨rfl, rfl, rfl⟩

private theorem pentagon_cliqueFree (i : Fin 2) :
    ((cycleGraph 5).toTopEdgeLabeling.labelGraph i).CliqueFree 3 := by
  intro S hS
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hS
  clear hS
  revert i x y z
  decide

private theorem one_lt : 1 < multicolorTriangleRamseyNumber 0 :=
  lt_multicolorTriangleRamseyNumber_iff.mpr
    ⟨.mk (fun x y h ↦ (h (Subsingleton.elim x y)).elim)
      fun x y h ↦ (h (Subsingleton.elim x y)).elim, fun i ↦ i.elim0⟩

private theorem two_lt : 2 < multicolorTriangleRamseyNumber 1 :=
  lt_multicolorTriangleRamseyNumber_iff.mpr ⟨fun _ ↦ 0, fun _ ↦ cliqueFree_of_card_lt (by simp)⟩

private theorem five_lt : 5 < multicolorTriangleRamseyNumber 2 :=
  lt_multicolorTriangleRamseyNumber_iff.mpr ⟨_, pentagon_cliqueFree⟩

-- A pentagon of pentagons has 25 vertices and four colors.
example : 25 < multicolorTriangleRamseyNumber 4 := by
  simpa using card_lt_multicolorTriangleRamseyNumber
    (cliqueFree_labelGraph_lexProduct pentagon_cliqueFree pentagon_cliqueFree)

-- Start from the empty palette and add equal blocks of `b` colors.
private theorem pow_lt {N b : ℕ} (h : N < multicolorTriangleRamseyNumber b) (m : ℕ) :
    N ^ m < multicolorTriangleRamseyNumber (b * m) := by
  have hm := multicolorTriangleRamseyNumber_recursivePalette_lower (p := fun j ↦ b * j)
    (s := fun _ ↦ b) (fun j ↦ Nat.mul_succ b j) m
  rw [Finset.prod_const, Finset.card_range] at hm
  calc
    N ^ m ≤ (multicolorTriangleRamseyNumber b - 1) ^ m :=
      Nat.pow_le_pow_left (Nat.le_sub_one_of_lt h) m
    _ ≤ (multicolorTriangleRamseyNumber (b * 0) - 1) *
        (multicolorTriangleRamseyNumber b - 1) ^ m :=
      Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt one_lt)
    _ < multicolorTriangleRamseyNumber (b * m) := hm

-- One color at a time gives powers of two, two colors at a time powers of five.
example (k : ℕ) : 2 ^ k < multicolorTriangleRamseyNumber k := by simpa using pow_lt two_lt k

example (m : ℕ) : 5 ^ m < multicolorTriangleRamseyNumber (2 * m) := pow_lt five_lt m

-- Blocks of different sizes: one color, then two more, then one more.
private def block : ℕ → ℕ
  | 0 => 2
  | _ + 1 => 1

private def palette : ℕ → ℕ
  | 0 => 1
  | j + 1 => palette j + block j

example : 20 < multicolorTriangleRamseyNumber 4 := by
  have h := multicolorTriangleRamseyNumber_recursivePalette_lower (p := palette) (s := block)
    (fun _ ↦ rfl) 2
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h
  have h₁ := Nat.le_sub_one_of_lt two_lt
  exact (Nat.mul_le_mul h₁ (Nat.mul_le_mul (Nat.le_sub_one_of_lt five_lt) h₁)).trans_lt h

end SimpleGraph
