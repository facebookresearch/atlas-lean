/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.QuadrantTiling
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.UpperLower.Basic

/-!
# Square tilings with a prescribed part of the bottom row

The system is given by `k`, `H` and `V`. The tile numbered `a + 1` is represented by
`a : Fin k`; grid coordinates, unlike tile numbers, start at zero.
-/

@[expose] public section

namespace Cslib.QuadrantTilingWanted

/-- **Tilings with an initial condition.** For $k$ tiles, let $H$ and $V$ specify the ordered
pairs allowed on rightward and upward steps. On the square of a downward-closed set
$S \subseteq \mathbb N$ containing $n$, take all maps to the tiles respecting every such step
inside the square and prescribing the $n$ entries of $t$ at $(1,0),\ldots,(n,0)$ in order.
The origin is not prescribed, even when $n=0$; if $k=0$ there is no map.

For $S = \mathbb N$ these are exactly the quadrant witnesses satisfying the prescriptions.
In particular, a nonempty set of such tilings gives a positive quadrant instance.

Source: [L. Gómez Álvarez and S. Rudolph, *Putting Perspective into OWL [sic]: Complexity-Neutral
Standpoint Reasoning for Ontology Languages via Monodic S5 over Counting Two-Variable First-Order
Logic* (Section 5, p. 373)][gomezalvarez2025putting]. The identification with quadrant witnesses
is proved here. -/
def tilingsWithInitialCondition {k n : ℕ} (H V : Set (Fin k × Fin k)) {S : Set ℕ}
    (hS : IsLowerSet S) (hn : n ∈ S) (t : Fin n → Fin k) :
    { tilings : Set (S × S → Fin k) // S = Set.univ →
      (∀ τ : ℕ × ℕ → Fin k, (fun p : S × S => τ (p.1, p.2)) ∈ tilings ↔
        (∀ i : Fin n, τ (i.val + 1, 0) = t i) ∧
        ∀ i j : ℕ, (τ (i, j), τ (i + 1, j)) ∈ H ∧ (τ (i, j), τ (i, j + 1)) ∈ V) ∧
      (tilings.Nonempty → (quadrant_tiling_problem_wanted (Fin k) H V).1) } := by
  refine ⟨{tile | (∀ i : Fin n,
    tile (⟨i.val + 1, hS i.isLt hn⟩, ⟨0, hS (Nat.zero_le n) hn⟩) = t i) ∧
    ∀ (i j : S) (hi : i.val + 1 ∈ S),
      (tile (i, j), tile (⟨i.val + 1, hi⟩, j)) ∈ H ∧
      (tile (j, i), tile (j, ⟨i.val + 1, hi⟩)) ∈ V}, ?_⟩
  rintro rfl
  constructor
  · intro τ
    constructor
    · rintro ⟨pins, steps⟩
      exact ⟨pins, fun i j => ⟨(steps ⟨i, trivial⟩ ⟨j, trivial⟩ trivial).1,
        (steps ⟨j, trivial⟩ ⟨i, trivial⟩ trivial).2⟩⟩
    · rintro ⟨pins, steps⟩
      exact ⟨pins, fun i j _ => ⟨(steps i j).1, (steps j i).2⟩⟩
  · rintro ⟨tile, _, steps⟩
    exact (quadrant_tiling_problem_wanted (Fin k) H V).2.mpr
      ⟨fun p => tile (⟨p.1, trivial⟩, ⟨p.2, trivial⟩), fun i j =>
        ⟨(steps ⟨i, trivial⟩ ⟨j, trivial⟩ trivial).1, (steps ⟨j, trivial⟩ ⟨i, trivial⟩ trivial).2⟩⟩

end Cslib.QuadrantTilingWanted
