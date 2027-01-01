/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafAlphaBetaActualBetaUnitIso
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Tests of the unit of the adjunction between beta and alpha on noncompact spaces -/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafAlphaBetaModels
open WantedExt.AlgebraicGeometry.IndSheafAlphaBetaWanted

-- On the infinite discrete space, `beta` gives a bijection on morphisms between any two sheaves.
example (A : AlphaSource ℚ (TopCat.of ℕ)) (B : BetaSource ℚ (TopCat.of ℕ) A)
    (F G : OrdinarySheaf ℚ (TopCat.of ℕ)) :
    Function.Bijective fun f : F ⟶ G ↦ (beta ℚ (TopCat.of ℕ) A B).map f := by
  have (E : OrdinarySheaf ℚ (TopCat.of ℕ)) := actual_beta_unit_iso ℚ (TopCat.of ℕ) A B E
  have := NatIso.isIso_of_isIso_app (betaAlphaAdjunction ℚ (TopCat.of ℕ) A B).unit
  exact (betaAlphaAdjunction ℚ (TopCat.of ℕ) A B).fullyFaithfulLOfIsIsoUnit.map_bijective F G

-- On the real line, `alpha` recovers every sheaf from its image under `beta`.
example (k : Type) [Field k] (A : AlphaSource k (TopCat.of ℝ)) (B : BetaSource k (TopCat.of ℝ) A)
    (F : OrdinarySheaf k (TopCat.of ℝ)) :
    Nonempty (F ≅ (alpha k (TopCat.of ℝ) A).obj ((beta k (TopCat.of ℝ) A B).obj F)) := by
  have := actual_beta_unit_iso k (TopCat.of ℝ) A B F
  exact ⟨asIso ((betaAlphaAdjunction k (TopCat.of ℝ) A B).unit.app F)⟩
