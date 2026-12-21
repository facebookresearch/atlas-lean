/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PentagonBlowup
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace PentagonBlowupTest
open SimpleGraph SimpleGraph.PentagonBlowup

-- Choose different twins as representatives. Both lists recover the very same labels.
private abbrev ten := model 2
private def representatives₀ (i : Fin 5) : Fin 5 × Fin 2 := (i, 0)
private def representatives₁ (i : Fin 5) : Fin 5 × Fin 2 := (i, 1)
example : check ten 2 (decode ten representatives₀) = true := by decide +kernel
example : ∀ x, decode ten representatives₀ x = decode ten representatives₁ x := by decide +kernel
example : check ten 1 Prod.fst = false := by decide +kernel
example : ten.CliqueFree 3 ∧ ¬ten.IsBipartite ∧
    5 * ten.minDegree = 2 * Fintype.card (Fin 5 × Fin 2) :=
  certificate_iff.mp ⟨2, representatives₁, by decide +kernel⟩
example : ten.edgeSet.ncard = 20 := edge_count ((check_iff (G := ten) 2 Prod.fst).mp (by decide))
example : ten.chromaticNumber = 3 := chromatic ((check_iff (G := ten) 2 Prod.fst).mp (by decide))

-- Removing one permitted edge preserves the homomorphism to C₅ but not extremality.
private def kept (x y : Fin 5 × Fin 2) :=
  ¬(x = (0, 0) ∧ y = (1, 0) ∨ x = (1, 0) ∧ y = (0, 0))
private def missing : SimpleGraph (Fin 5 × Fin 2) where
  Adj x y := ten.Adj x y ∧ kept x y
  symm := ⟨fun x y h => ⟨h.1.symm, by unfold kept at *; tauto⟩⟩
  loopless := ⟨fun _ h => ten.irrefl h.1⟩
private instance : DecidableRel missing.Adj := fun x y =>
  inferInstanceAs (Decidable (ten.Adj x y ∧
    ¬(x = (0, 0) ∧ y = (1, 0) ∨ x = (1, 0) ∧ y = (0, 0))))
example : check missing 2 Prod.fst = false := by decide +kernel
example : missing.degree (0, 0) = 3 := by decide +kernel

-- All permissible edges, but one class is too large: an extra twin of vertex zero.
private def label : Option (Fin 5) → Fin 5 := fun x => x.getD 0
private abbrev unequal := (cycleGraph 5).comap label
private instance : DecidableRel unequal.Adj := fun x y =>
  inferInstanceAs (Decidable ((cycleGraph 5).Adj (label x) (label y)))
example : ¬unequal.IsBipartite := by
  let hom : cycleGraph 5 →g unequal := ⟨some, fun h => h⟩
  intro h; have bad := chromaticNumber_le_iff_colorable.mpr (Colorable.of_hom hom h)
  rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)] at bad
  exact (by decide : ¬(3 : ℕ∞) ≤ 2) bad
example : unequal.minDegree = 2 ∧ check unequal 1 label = false := by decide +kernel

-- The base pentagon is accepted; nonbipartiteness cannot be dropped from the criterion.
example : check (cycleGraph 5) 1 id = true := by decide +kernel
private abbrev bip := completeBipartiteGraph (Fin 2) (Fin 3)
private instance : DecidableRel bip.Adj := fun x y =>
  inferInstanceAs (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft))
example : 5 * bip.minDegree = 2 * Fintype.card (Fin 2 ⊕ Fin 3) := by decide +kernel
example : ¬∃ t : ℕ, 0 < t ∧ Nonempty (bip ≃g model t) := by
  intro h
  exact (rigidity.mpr h).2.1 (IsBipartite.completeBipartiteGraph _ _)

-- A width-zero model has a self-isomorphism but no positive-width partition at zero.
example : Nonempty (model 0 ≃g model 0) ∧ ¬Partition (model 0) 0 Prod.fst :=
  ⟨⟨RelIso.refl _⟩, fun h => (Nat.lt_irrefl 0) h.1⟩

end PentagonBlowupTest
