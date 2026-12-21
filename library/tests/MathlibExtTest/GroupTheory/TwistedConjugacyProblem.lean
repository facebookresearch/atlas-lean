/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.PUnit
import MathlibExt.GroupTheory.TwistedConjugacyProblem

/-! # Tests for the twisted conjugacy decision problem definitions -/

open MathlibExt.GroupTheory.TwistedConjugacy

/-- Inverting the witness gives the convention of Bogopolski, Martino and Ventura. -/
example {G : Type*} [Group G] (φ : MulAut G) (u v : G) :
    Quotient.mk (twistedConjugacySetoid φ) u = Quotient.mk (twistedConjugacySetoid φ) v ↔
      ∃ x : G, (φ x)⁻¹ * u * x = v := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x⁻¹, by simpa only [map_inv, inv_inv] using h⟩
  · rintro ⟨x, h⟩
    exact ⟨x⁻¹, by simpa only [map_inv, inv_inv] using h⟩

/-- The identity automorphism gives ordinary conjugacy. -/
example {G : Type*} [Group G] (u v : G) :
    Quotient.mk (twistedConjugacySetoid (1 : MulAut G)) u = Quotient.mk
        (twistedConjugacySetoid (1 : MulAut G)) v ↔ ∃ x : G, x * u * x⁻¹ = v := by
  simpa only [MulAut.one_apply] using mk_eq_mk_iff (1 : MulAut G) u v

/-- A constant procedure returns the correct answer on every valid code in the trivial group. -/
example : UniformProblemSolvable (1 : FreeGroup (Fin 1) →* PUnit.{1}) := by
  refine ⟨?_, fun _ ↦ Part.some true, Partrec.const' (Part.some true), ?_⟩
  · intro y
    exact ⟨1, Subsingleton.elim _ _⟩
  · intro φ images _ _ uv
    refine ⟨true, Part.mem_some _, fun _ ↦ ?_, fun _ ↦ rfl⟩
    exact congrArg (Quotient.mk (twistedConjugacySetoid φ)) (Subsingleton.elim _ _)

/-- Fixed-automorphism solvability uses the same signed-word representation. -/
example : FixedProblemSolvable (1 : FreeGroup (Fin 1) →* PUnit.{1}) (1 : MulAut PUnit.{1}) := by
  refine ⟨?_, ?_⟩
  · intro y
    exact ⟨1, Subsingleton.elim _ _⟩
  · unfold ComputablePred
    refine ⟨fun _ ↦ isTrue (congrArg (Quotient.mk (twistedConjugacySetoid (1 : MulAut PUnit.{1})))
      (Subsingleton.elim _ _)), ?_⟩
    exact Computable.const true
