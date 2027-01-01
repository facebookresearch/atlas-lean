/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.CellDoubling
import MathlibExt.GraphTheory.RegularDiracCyclic.BalancedCut

/-!
# Lifting a sampled rectangle

Lifting each side by its cell profile and padding to an ambient half-set transfers an edge lower
bound to *all* rectangles in a single good sample.
-/

open Finset
namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Transfer a rectangle of two `t`-sets in a sample to two ambient `n`-sets. Doubling their
cell profiles costs at most four times the sampled edge count, five approximation errors, and
one padding error for each side. -/
public theorem exists_half_rectangle_of_sample (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) {w : Finset V → Finset V → ℝ} (hw : ∀ C D, 0 ≤ w C D)
    {E : ℝ} (hmodel : ∀ X Y, |((G.interedges X Y).card : ℝ) - P.blockRect w X Y| ≤ E)
    {n t h : ℕ} (hn : n ≤ Fintype.card V) (ht : 2 * t ≤ n) {S A B : Finset V}
    (hS : ∀ C ∈ P.parts, 2 * (S ∩ C).card ≤ C.card + h) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hA : A.card = t) (hB : B.card = t) : ∃ X Y : Finset V, X.card = n ∧ Y.card = n ∧
      ((G.interedges X Y).card : ℝ) ≤ 4 * (G.interedges A B).card + 5 * E +
        2 * n * ((n - 2 * t + P.parts.card * h : ℕ) : ℝ) := by
  obtain ⟨U, hul, hug, hup⟩ := P.exists_doubled_profile hAS hS
  obtain ⟨W, hwl, hwg, hwp⟩ := P.exists_doubled_profile hBS hS
  rw [hA] at hul hug
  rw [hB] at hwl hwg
  obtain ⟨X, hux, _, hX⟩ := exists_subsuperset_card_eq (subset_univ U) (hul.trans ht)
    (by simpa only [card_univ] using hn)
  obtain ⟨Y, hwy, _, hY⟩ := exists_subsuperset_card_eq (subset_univ W) (hwl.trans ht)
    (by simpa only [card_univ] using hn)
  refine ⟨X, Y, hX, hY, ?_⟩
  let err := n - 2 * t + P.parts.card * h
  have hpad := G.card_interedges_le_of_enlargement hux hwy
  rw [hX, hY] at hpad
  have hpu := Nat.mul_le_mul_left n (show n - U.card ≤ err by dsimp [err]; omega)
  have hpw := Nat.mul_le_mul (hul.trans ht) (show n - W.card ≤ err by dsimp [err]; omega)
  have hp : (G.interedges X Y).card ≤ (G.interedges U W).card + 2 * (n * err) := by omega
  have hpr : ((G.interedges X Y).card : ℝ) ≤ (G.interedges U W).card + 2 * (n * (err : ℝ)) := by
    exact_mod_cast hp
  have hmass := P.blockRect_le_four_mul hw hup hwp
  have hu := (abs_le.mp (hmodel U W)).2
  have ha := (abs_le.mp (hmodel A B)).1
  change _ ≤ _ + _ + 2 * n * (err : ℝ)
  linarith only [hpr, hmass, hu, ha]

end SimpleGraph
