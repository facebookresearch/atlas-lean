/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.History
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localizing a modular move in a column history

Factors away from the changed positions are shared between the neighboring cuts and between
a history and its transposition. This separates the scalar Maya identities from the rest of
the product.
-/

namespace StanleyStembridge.History

variable {n : ℕ}

/-- Single entry's factor in a history weight. -/
@[expose] public def step (e : Hessenberg n) (w : Fin n → ℕ) (i : Fin n) : ℚ :=
  Maya.weight (segment w (e.cut i) i) (w i)

/-- Product of the history factors outside a finite set of positions. -/
@[expose] public def outside (S : Finset (Fin n)) (e : Hessenberg n) (w : Fin n → ℕ) : ℚ :=
  ∏ i ∈ Finset.univ \ S, step e w i

/-- Factoring out the entries at two distinct positions leaves `outside`. -/
public theorem weight_two (e : Hessenberg n) (w : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) :
    weight e w = outside {a, b} e w * (step e w a * step e w b) := by
  change ∏ i, step e w i = _
  rw [← Finset.prod_sdiff (f := step e w) (Finset.subset_univ {a, b})]
  simp [outside, hab]

/-- Factoring out the entries at three distinct positions leaves `outside`. -/
public theorem weight_three (e : Hessenberg n) (w : Fin n → ℕ) {a b i : Fin n}
    (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    weight e w = outside {a, b, i} e w * (step e w a * step e w b * step e w i) := by
  change ∏ i, step e w i = _
  rw [← Finset.prod_sdiff (f := step e w) (Finset.subset_univ {a, b, i})]
  simp [outside, hab, hai, hbi, mul_assoc]

/-- Altering cuts only at positions in `S` does not change the factors outside `S`. -/
public theorem outside_congr (S : Finset (Fin n)) (e f : Hessenberg n) (w : Fin n → ℕ)
    (h : ∀ k ∉ S, e.cut k = f.cut k) : outside S e w = outside S f w := by
  exact Finset.prod_congr rfl fun k hk => by rw [step, step, h k (Finset.mem_sdiff.mp hk).2]

/-- Swapping consecutive positions in `S` preserves the remaining factors when no remaining
cut splits the swapped pair. -/
public theorem outside_swap {S : Finset (Fin n)} (e : Hessenberg n) (w : Fin n → ℕ)
    {a b : Fin n} (hb : b.val = a.val + 1) (haS : a ∈ S) (hbS : b ∈ S)
    (hn : ∀ k ∉ S, e.cut k ≠ b.val) : outside S e (w ∘ Equiv.swap a b) = outside S e w := by
  apply Finset.prod_congr rfl
  intro k hk
  have ho := (Finset.mem_sdiff.mp hk).2
  have hka : k ≠ a := fun h => ho (h ▸ haS)
  have hkb : k ≠ b := fun h => ho (h ▸ hbS)
  simp only [step, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hka hkb,
    segment_swap w hb (hn k ho) (Fin.val_ne_of_ne hkb)]

/-- The two orders of distinct time positions cancel the mixed second difference when the
upper threshold either deactivates column `b` or leaves it active because it recurs. -/
public theorem mixed_pair (A : Finset ℕ) (hA : 0 ∈ A) {b : ℕ} (hb : b ≠ 0) (c d : ℕ) :
    let B := insert b A
    2 * (Maya.weight B c * Maya.weight (insert c A) d +
        Maya.weight B d * Maya.weight (insert d A) c) =
      (Maya.weight B c * Maya.weight (insert c B) d +
        Maya.weight B d * Maya.weight (insert d B) c) +
      (Maya.weight A c * Maya.weight (insert c A) d +
        Maya.weight A d * Maya.weight (insert d A) c) := by
  dsimp only
  by_cases h : b ∈ A
  · rw [Finset.insert_eq_of_mem h]
    ring
  · have he := Maya.mixedWeight_add_swap (Finset.mem_insert_of_mem hA)
        (Finset.mem_insert_self b A) hb c d
    simp only [Maya.mixedWeight, Finset.erase_insert h] at he
    linarith

end StanleyStembridge.History
