/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Combinatorics.SimpleGraph.HomCountIsomorphism
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic.IntervalCases

open SimpleGraph Finset

private abbrev census {X V : Type*} [Fintype X] [Fintype V] [DecidableEq X]
    (F : SimpleGraph X) (G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj] :=
  (univ.filter (fun f : X → V => ∀ x y, F.Adj x y → G.Adj (f x) (f y))).card

private lemma count {X V : Type*} [Fintype X] [Fintype V] [DecidableEq X]
    (F : SimpleGraph X) (G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj] :
    Nat.card (F →g G) = census F G := by
  let P (f : X → V) := ∀ x y, F.Adj x y → G.Adj (f x) (f y)
  let e : (F →g G) ≃ {f // P f} := {
    toFun := fun h => ⟨h, fun _ _ a => h.map_adj a⟩
    invFun := fun h => ⟨h.val, fun {x y} a => h.property x y a⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

-- Two connected, cubic six-vertex graphs. The prism contains triangles but K₃,₃ does
-- not. Neither the vertex and edge counts nor the counts from a three-vertex path tell
-- them apart. The connected three-vertex clique is the first possible separator.
private abbrev prism := fromRel (fun i j : Fin 6 => i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)
private abbrev bip := fromRel (fun i j : Fin 6 => i < 3 ∧ 3 ≤ j)
private abbrev path := fromRel (fun i j : Fin 3 => i.val + 1 = j.val)
private abbrev tri := (⊤ : SimpleGraph (Fin 3))

example : Nat.card (path →g prism) = 54 ∧ Nat.card (path →g bip) = 54 ∧
    Nat.card (tri →g prism) = 12 ∧ Nat.card (tri →g bip) = 0 := by
  simp only [count]; decide +kernel

private lemma noIso : ¬Nonempty (prism ≃g bip) := by
  intro iso
  have eq := (iso_iff_connected_hom_counts_min prism bip).mp iso 3 (by simp) tri connected_top
  rw [count, count] at eq; exact (by decide +kernel : census tri prism ≠ census tri bip) eq

private lemma two_tests (k : ℕ) (small : k ≤ 2) (F : SimpleGraph (Fin k)) :
    Nat.card (F →g prism) = Nat.card (F →g bip) := by
  classical
  have choices : F = ⊥ ∨ F = ⊤ := by
    by_cases edge : ∃ x y, F.Adj x y
    · obtain ⟨x, y, xy⟩ := edge; right; ext a b
      refine ⟨fun h => h.ne, fun h => ?_⟩
      have ne : a ≠ b := h
      have distinct := xy.ne
      have pair : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
        by_cases ax : a = x <;> by_cases bx : b = x <;> by_cases ay : a = y <;>
          by_cases by' : b = y <;>
          simp_all [Fin.ext_iff] <;> omega
      exact pair.elim (fun ⟨h, e⟩ => h ▸ e ▸ xy) (fun ⟨h, e⟩ => h ▸ e ▸ xy.symm)
    · left; apply eq_bot_iff_forall_not_adj.mpr; exact fun a b ab => edge ⟨a, b, ab⟩
  rcases choices with rfl | rfl <;> interval_cases k <;> rw [count, count] <;> decide +kernel

example : (∀ k ≤ 2, ∀ T : SimpleGraph (Fin k), Nat.card (T →g prism) = Nat.card (T →g bip)) ∧
    (∃ T : SimpleGraph (Fin 3), T.Connected ∧ Nat.card (T →g prism) ≠ Nat.card (T →g bip)) ∧
    ¬Nonempty (prism ≃g bip) := by
  refine ⟨two_tests, ⟨tri, connected_top, ?_⟩, noIso⟩
  rw [count, count]; decide +kernel

-- All twelve homomorphisms from P₃ to K₃: six injective ones and six folding the
-- nonadjacent endpoints together. Identifying the ends of an *edge* is impossible.
example : Nat.card (path →g tri) = 12 ∧
    (univ.filter (fun f : Fin 3 → Fin 3 => Function.Injective f ∧
      ∀ x y, path.Adj x y → tri.Adj (f x) (f y))).card = 6 ∧
    (univ.filter (fun f : Fin 3 → Fin 3 => f 0 = f 2 ∧
      ∀ x y, path.Adj x y → tri.Adj (f x) (f y))).card = 6 ∧
    ∀ h : path →g tri, h 0 ≠ h 1 := by
  rw [count]; refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  exact (h.map_adj (show path.Adj 0 1 by decide)).ne

-- The fixed-order distinction is concrete: append three isolates to the triangle.
example : Nat.card ((tri ⊕g (⊥ : SimpleGraph (Fin 3))) →g prism) = 2592 ∧
    Nat.card ((tri ⊕g (⊥ : SimpleGraph (Fin 3))) →g bip) = 0 := by
  rw [pad_count, pad_count, Nat.card_fin, count, count]
  decide +kernel

-- Both test targets are connected and cubic. The fixed-order result guarantees a
-- separator with exactly six vertices as well as the explicit connected triangle above.
private lemma radiusTwo {G : SimpleGraph (Fin 6)} (paths : ∀ v : Fin 6,
    0 = v ∨ G.Adj 0 v ∨ ∃ w, G.Adj 0 w ∧ G.Adj w v) : G.Connected := by
  apply G.connected_iff_exists_forall_reachable.mpr; refine ⟨0, fun v => ?_⟩
  obtain rfl | e | ⟨w, a, b⟩ := paths v
  · exact .rfl
  · exact e.reachable
  · exact a.reachable.trans b.reachable

example : prism.Connected ∧ bip.Connected ∧ (∀ v, prism.degree v = 3 ∧ bip.degree v = 3) ∧
    ∃ T : SimpleGraph (Fin 6), Nat.card (T →g prism) ≠ Nat.card (T →g bip) := by
  refine ⟨radiusTwo (by decide +kernel), radiusTwo (by decide +kernel), by decide +kernel, ?_⟩
  by_contra! all
  exact noIso ((iso_iff_hom_counts_at_order prism bip
    (Nat.card_fin 6) (Nat.card_fin 6)).mpr all)

-- The empty source contributes one to every profile, including the empty target.
-- The singleton source sees the difference between zero vertices and one isolate.
example : Nat.card ((⊥ : SimpleGraph (Fin 0)) →g (⊥ : SimpleGraph (Fin 0))) = 1 ∧
    Nat.card ((⊥ : SimpleGraph (Fin 0)) →g (⊥ : SimpleGraph (Fin 1))) = 1 ∧
    Nat.card ((⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 0))) = 0 ∧
    Nat.card ((⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 1))) = 1 := by
  simp only [count]; decide +kernel

-- Connected tests of order ≤ 0 cannot see the difference between an empty target and a singleton.
example : (∀ k ≤ 0, ∀ T : SimpleGraph (Fin k), T.Connected →
    Nat.card (T →g (⊥ : SimpleGraph (Fin 0))) = Nat.card (T →g (⊥ : SimpleGraph (Fin 1)))) ∧
    ¬Nonempty ((⊥ : SimpleGraph (Fin 0)) ≃g (⊥ : SimpleGraph (Fin 1))) := by
  constructor
  · intro k hk; have : k = 0 := Nat.eq_zero_of_le_zero hk; subst k
    intro T hc; exact (not_nonempty_iff.mpr (inferInstance : IsEmpty (Fin 0)) hc.nonempty).elim
  · rintro ⟨e⟩; exact (e.symm 0).elim0
