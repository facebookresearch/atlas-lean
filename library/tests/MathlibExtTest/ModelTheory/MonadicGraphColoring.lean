/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.MonadicGraphColoring

/-! # Tests for finite palettes and graph expansions -/

namespace MathlibExtTest.MonadicGraphColoring

open FirstOrder FirstOrder.MonadicColoring

private abbrev Admits {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ C : Fin k → Set V, @Language.Sentence.Realize _ V (expansion G.Adj C) (sentence k)

example : Admits (⊤ : SimpleGraph (Fin 3)) 3 := by
  rw [Admits, exists_expansion_iff_colorable, ← SimpleGraph.chromaticNumber_le_iff_colorable]
  simp

example : ¬ Admits (⊤ : SimpleGraph (Fin 4)) 3 := by
  rw [Admits, exists_expansion_iff_colorable, ← SimpleGraph.chromaticNumber_le_iff_colorable]
  simp
  decide

example : Admits (⊥ : SimpleGraph Empty) 0 := by
  rw [Admits, exists_expansion_iff_colorable]
  exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩

example : ¬ Admits (⊥ : SimpleGraph Unit) 0 := by
  rw [Admits, exists_expansion_iff_colorable, SimpleGraph.colorable_zero_iff]
  exact not_isEmpty_of_nonempty _

-- Giving both labels to the one vertex is not a certificate, even for an edgeless graph.
example : ¬ @Language.Sentence.Realize _ Unit
    (expansion (⊥ : SimpleGraph Unit).Adj (fun _ : Fin 2 => Set.univ)) (sentence 2) := by
  rw [realize_iff_unique_coloring]
  rintro ⟨c, h, _⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (((h () 0).mp trivial).symm.trans ((h () 1).mp trivial))

-- A loop and an asymmetric edge relation each fail before a choice of colors can help.
example : ¬ ∃ C : Fin 3 → Set Unit,
    @Language.Sentence.Realize _ Unit (expansion (fun _ _ => True) C) (sentence 3) := by
  rw [exists_expansion_iff_graph]
  rintro ⟨G, hE, _⟩
  exact G.loopless.irrefl () (by rw [hE]; trivial)

example : ¬ ∃ C : Fin 3 → Set (Fin 2),
    @Language.Sentence.Realize _ (Fin 2) (expansion (· < ·) C) (sentence 3) := by
  rw [exists_expansion_iff_graph]
  rintro ⟨G, hE, _⟩
  have h : G.Adj 0 1 := by rw [hE]; decide
  have back := h.symm
  rw [hE] at back
  exact (by decide : ¬ (1 : Fin 2) < 0) back

end MathlibExtTest.MonadicGraphColoring
