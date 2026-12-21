/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Basic
import MathlibExt.AlgebraicTopology.ProjectiveSpace.Complement

/-! # Tests for the projective complement comparison -/

open Projectivization Projectivization.CoordinateComplement CategoryTheory
open AlgebraicTopology HomologicalComplex
open scoped LinearAlgebra.Projectivization

-- In the punctured projective line the mixed point [1:1] moves: the endpoints are different.
-- The missing point [0:1] is not in the deformation's domain.
example :
    let p : outside ℂ ℂ ℂ :=
      ⟨mk ℂ ((1 : ℂ), (1 : ℂ)) (fun e => one_ne_zero (congrArg Prod.fst e)), one_ne_zero⟩
    homotopy ℂ ℂ ℂ (0, p) ≠ homotopy ℂ ℂ ℂ (1, p) ∧
      mk ℂ ((0 : ℂ), (1 : ℂ)) (fun e => one_ne_zero (congrArg Prod.snd e)) ∉ outside ℂ ℂ ℂ := by
  intro p
  refine ⟨?_, fun h => (mk_mem_outside_iff _ _).mp h rfl⟩
  intro he
  have h := congrArg Subtype.val he
  rw [show (homotopy ℂ ℂ ℂ (0, p)).val = _ from homotopy_apply_mk 0 (1 : ℂ) (1 : ℂ) one_ne_zero,
    show (homotopy ℂ ℂ ℂ (1, p)).val = _ from homotopy_apply_mk 1 (1 : ℂ) (1 : ℂ) one_ne_zero] at h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have h₁ := congrArg Prod.fst ha
  have h₂ := congrArg Prod.snd ha
  change a * 1 = 1 at h₁
  change a * (((1 : ℝ) : ℂ) * 1) = ((0 : ℝ) : ℂ) * 1 at h₂
  simp [show a = 1 by simpa using h₁] at h₂

-- The arrow needed in Hatcher's complex case: a degree-2i integral class relative to
-- CP^{i-1} lifts uniquely to a class relative to the complement of CP^j.
example (i j : ℕ) :
    let f := (relativeSingularChainFunctor.{0} AddCommGrpCat.{0} singularIntegralCoefficients).map
      (comparison ℂ (Fin i → ℂ) (Fin (j + 1) → ℂ))
    let h := homologyMap ((homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of ℤ)).map f.op)
      (2 * i)
    ∀ y, ∃! x, h x = y := by
  intro f h y
  have hIso : IsIso h := isIso_relativeCohomology_comparison ℂ (Fin i → ℂ)
    (Fin (j + 1) → ℂ) (AddCommGrpCat.of ℤ) (2 * i)
  exact (ConcreteCategory.bijective_of_isIso h).existsUnique y
