/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleTreeLocalRamsey.LocalRamsey

/-!
# Tests for local triangle Ramsey graphs
-/

open Finset MathlibExt.Combinatorics.TriangleTreeLocalRamsey
open MathlibExt.Combinatorics.TriangleTreeLocalRamseyWanted

-- A hexagon tests the shortcut crossing the end of the array.
example : finRotate 6 (oddSlot (2 : Fin 3)) = evenSlot (0 : Fin 3) := by
  simpa only [show finRotate 3 2 = 0 by decide] using rotate_odd (2 : Fin 3)

example : ∃ E, Triangulates (boundary (id : Fin 6 → Fin 6)) E := by
  exact triangulate 1 ⟨by decide, id, Function.injective_id, rfl⟩

-- A two-edge path uses one more vertex than it has edges.
example : 2 < (ends ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 6)))).card := by
  let S : Finset (Sym2 (Fin 6)) := {s(0, 1), s(1, 2)}
  have ring : IsRing 6 (boundary (id : Fin 6 → Fin 6)) :=
    ⟨by decide, id, Function.injective_id, rfl⟩
  have h : S ⊂ boundary (id : Fin 6 → Fin 6) := by decide
  exact (show S.card = 2 by decide) ▸ ring.expands (S := S) (by decide) h

-- Two disjoint seeds can be joined without introducing a fifth vertex.
example : ∃ E : Finset (Sym2 (Fin 4)), Seeded univ E ∧ s(0, 1) ∈ E ∧ s(2, 3) ∈ E := by
  have a : Seeded ({0, 1} : Finset (Fin 4)) {s(0, 1)} := ⟨0, 1, by decide, .seed⟩
  have b : Seeded ({2, 3} : Finset (Fin 4)) {s(2, 3)} := ⟨2, 3, by decide, .seed⟩
  obtain ⟨E, h, he⟩ := a.glue b (.inl (by decide))
  rw [show ({2, 3} : Finset (Fin 4)) ∪ {0, 1} = univ by decide] at h
  exact ⟨E, h, he (by simp), he (by simp)⟩

-- Two 24-cycles sharing only an edge survive the score threshold. An additional shared
-- vertex, with no additional shared edge, puts the union below it.
example : 2208 + 97 ≤ score 2208 97 46 47 ∧ score 2208 97 45 47 < 2208 + 97 := by decide

-- Even at size zero the local witness must be an actual tree on the ambient vertices.
example : ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V), Ramseys2Triangle G ∧
    IsTriangleTree H := by
  obtain ⟨V, _, fin, G, _, ramsey, localTree⟩ := conjecture_holds 0
  obtain ⟨H, tree, _⟩ := localTree ∅ rfl
  exact ⟨V, fin, G, H, ramsey, tree⟩

example : ∀ ℓ : ℕ, ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (G : SimpleGraph V),
    ℓ ≤ Fintype.card V ∧ Ramseys2Triangle G ∧
      ∀ S : Finset V, S.card = ℓ → ∃ H : SimpleGraph V, IsTriangleTree H ∧
        ∀ x y : V, x ∈ S → y ∈ S → G.Adj x y → H.Adj x y := conjecture_holds
