/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.JetArcScheme

/-!
For a finite-type scheme `X` over a field `k`, suppose a representing jet model is supplied for
every `n : ℕ`. Test the universal property on arbitrary test schemes, truncation to order zero,
and the identification of each represented jet with the chosen limit projection.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry.JetArcFunctors
open WantedExt.AlgebraicGeometry.JetArcRepresentability

universe u

variable {k : Type u} [Field k] (X : OverBase k) (hX : IsFiniteTypeOverBase k X)
    (jets : ∀ n : ℕ, JetModel k n X)

example (T : OverBase k) : (T ⟶ (arcScheme k X hX jets).scheme) ≃
    (jetTower k X ⋙ (evaluation _ _).obj (op T)).sections :=
  ((arcScheme k X hX jets).representation.app (op T)).toEquiv.trans
    (Types.isLimitEquivSections (isLimitOfPreserves ((evaluation _ _).obj (op T))
      (limit.isLimit (jetTower k X))))

example (n : ℕ) :
    (arcScheme k X hX jets).representation.hom ≫ arcProjection k X n ≫
      truncate k (Nat.zero_le n) X =
    (arcScheme k X hX jets).representation.hom ≫ arcProjection k X 0 := by
  exact congrArg ((arcScheme k X hX jets).representation.hom ≫ ·)
    (limit.w (jetTower k X) (homOfLE (Nat.zero_le n)).op)

example (n : ℕ) :
    letI _towerLimit := hasLimit_representedJetTower hX jets
    (arcScheme k X hX jets).representation.hom ≫ arcProjection k X n =
      yoneda.map (limit.π (representedJetTower jets) (op n)) ≫ (jets n).representation.hom := by
  simp only [arcScheme, arcProjection, arcFunctor, Iso.trans_hom, Category.assoc,
    HasLimit.isoOfNatIso_hom_π, preservesLimitIso_hom_π_assoc]
  rfl
