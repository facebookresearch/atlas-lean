/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactorsTotalLocalDegree
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.FinCases

/-!
# Total local degree tests

The dual numbers over `ℚ` check separately that a nonreduced local algebra can have dimension
and composition length two even though its residue field has rank one. A client of
`totalLocalDegree` checks the normalization for a factorization of `ℚ ⊗[ℚ] ℚ`.
-/

set_option autoImplicit false

namespace MathlibExtTest.AlgebraicGeometry.FiniteAdelicTensorFactorsTotalLocalDegree

open MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactors
open WantedExt.AlgebraicGeometry.FiniteAdelicTensorFactors
open scoped DualNumber

-- The two coefficients give independent coordinates over `ℚ`.
example : Module.finrank ℚ ℚ[ε] = 2 := by
  let e : ℚ[ε] ≃ₗ[ℚ] ℚ × ℚ :=
    { toEquiv := Equiv.refl (ℚ × ℚ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

-- The ideal lattice of the dual numbers is the three-element chain `0 < (ε) < 1`.
example : Module.length ℚ[ε] ℚ[ε] = 2 := by
  let m : Ideal ℚ[ε] := Ideal.span {ε}
  have hmax : IsCoatom m := Ideal.isMaximal_def.mp DualNumber.isMaximal_span_singleton_eps
  have hne : m ≠ ⊥ := by
    intro h
    have he : (ε : ℚ[ε]) ∈ m := Ideal.subset_span (Set.mem_singleton _)
    rw [h, Submodule.mem_bot] at he
    have := congrArg TrivSqZeroExt.snd he
    simp at this
  have hbot : ⊥ ⋖ m := by
    refine ⟨bot_lt_iff_ne_bot.mpr hne, ?_⟩
    intro I hI hIm
    rcases DualNumber.ideal_trichotomy I with h | h | h
    · exact hI.ne h.symm
    · exact hIm.ne h
    · exact not_top_lt (h ▸ hIm)
  have htop : m ⋖ ⊤ := hmax.covBy_top
  let s : CompositionSeries (Submodule ℚ[ε] ℚ[ε]) :=
    { length := 2
      toFun := ![⊥, m, ⊤]
      step := fun i ↦ by
        fin_cases i
        · exact hbot
        · exact htop }
  rw [← Module.length_compositionSeries s rfl rfl]
  rfl

-- The constant coefficient projection is surjective onto `ℚ`, with maximal kernel.
example : Module.finrank ℚ (IsLocalRing.ResidueField ℚ[ε]) = 1 := by
  let π : ℚ[ε] →ₐ[ℚ] ℚ := TrivSqZeroExt.fstHom ℚ ℚ ℚ
  have hsurj : Function.Surjective π := fun x ↦ ⟨TrivSqZeroExt.inl x, by simp [π]⟩
  let I : Ideal ℚ[ε] := RingHom.ker π.toRingHom
  have hmax : I.IsMaximal := RingHom.ker_isMaximal_of_surjective π.toRingHom hsurj
  have hk : I = IsLocalRing.maximalIdeal ℚ[ε] := IsLocalRing.eq_maximalIdeal hmax
  let e₁ : IsLocalRing.ResidueField ℚ[ε] ≃ₐ[ℚ] (ℚ[ε] ⧸ I) :=
    Ideal.quotientEquivAlgOfEq ℚ hk.symm
  let e₂ : (ℚ[ε] ⧸ I) ≃ₐ[ℚ] ℚ := Ideal.quotientKerAlgEquivOfSurjective (f := π) hsurj
  exact (e₁.trans e₂).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

example (D : Factorization ℚ ℚ ℚ) : totalWeight D = 1 := by
  simpa only [Module.finrank_self] using totalLocalDegree ℚ ℚ ℚ D

end MathlibExtTest.AlgebraicGeometry.FiniteAdelicTensorFactorsTotalLocalDegree
