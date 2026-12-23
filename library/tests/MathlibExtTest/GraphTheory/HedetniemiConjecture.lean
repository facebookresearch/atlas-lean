/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.HedetniemiConjecture

namespace MathlibExtTest.GraphTheory.HedetniemiConjecture

open MathlibExt.GraphTheory.HedetniemiTensorProductOpenGardenProblem806Wanted

private abbrev product : SimpleGraph (Fin 2 × Fin 3) :=
  tensorProd (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3))

-- Adjacency in the product requires an edge in both coordinates.
example : product.Adj (0, 1) (1, 2) := ⟨by decide, by decide⟩

example : ¬ product.Adj (0, 1) (0, 2) := fun h => h.1 rfl

example : ¬ product.Adj (0, 1) (1, 1) := fun h => h.2 rfl

-- Each projection pulls colorings back to the product.
private theorem chromaticNumber_tensorProd_le {V W : Type} (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (tensorProd G H).chromaticNumber ≤ min G.chromaticNumber H.chromaticNumber :=
  le_min (SimpleGraph.chromaticNumber_mono_of_hom ⟨Prod.fst, fun h => h.1⟩)
    (SimpleGraph.chromaticNumber_mono_of_hom ⟨Prod.snd, fun h => h.2⟩)

-- The conjectured equality holds for `K₂ × K₃`, which is a six-cycle.
example : product.chromaticNumber = min (⊤ : SimpleGraph (Fin 2)).chromaticNumber
    (⊤ : SimpleGraph (Fin 3)).chromaticNumber := by
  refine (chromaticNumber_tensorProd_le _ _).antisymm ((min_le_left _ _).trans ?_)
  rw [SimpleGraph.chromaticNumber_top]
  exact SimpleGraph.two_le_chromaticNumber_of_adj
    (show product.Adj (0, 0) (1, 1) from ⟨by decide, by decide⟩)

-- Together with the general upper bound, the refutation gives a strict inequality.
example : ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
    (tensorProd G H).chromaticNumber < min G.chromaticNumber H.chromaticNumber := by
  by_contra! h
  exact hedetniemiConjecture_refuted fun V W _ _ G H =>
    (chromaticNumber_tensorProd_le G H).antisymm (h V W inferInstance inferInstance G H)

end MathlibExtTest.GraphTheory.HedetniemiConjecture
