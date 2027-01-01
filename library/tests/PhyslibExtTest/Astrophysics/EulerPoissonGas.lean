/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Astrophysics.EulerPoissonGas
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tests for the Euler–Poisson gas -/

open Set Real GravityGas
open PhyslibExt.Electromagnetism.SeparableVacuumMaxwell
open MathlibExt.Probability.FokkerPlanck (pderiv)

namespace GravityGasTest

-- A uniform gas at rest in zero background potential satisfies the Cowling model, but
-- its strictly positive density rules out the same potential for self-gravity.
example : cowling univ 0 1 1 0 0 ∧ ¬solution univ 1 1 1 0 0 := by
  have iso := (laws isOpen_univ ordConnected_univ isOpen_univ 1 1 1 0 0 0).2.2.1 1
    zero_lt_one (fun _ _ ↦ zero_lt_one)
  have law : thermal univ 1 1 0 := by
    refine Or.inr (Or.inr ⟨fun a ↦ 1 ^ 2 * a, ?_⟩)
    change barotropic univ 1 (fun _ ↦ 1) (fun a ↦ 1 ^ 2 * a)
    simpa using iso
  constructor
  · refine ⟨⟨contDiffOn_const, contDiffOn_const, fun _ ↦ contDiffOn_const,
      contDiffOn_const, ?_, fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩⟩, ?_, ?_, law, fun _ _ ↦ rfl⟩
    · intro i j
      have eq : dxx i j 0 = fun _ ↦ 0 := by
        funext x
        simp [dxx, MetaMathlibExt.partialDeriv, dx, pderiv]
      rw [eq]
      exact ⟨continuousOn_const, fun x _ ↦ by simp [dx, pderiv, hasDerivAt_const]⟩
    · simp [mass, GravityGas.divergence, spaceDivergence]
    · simp [momentum, adv, dx, pderiv]
  · intro h
    have bad := h.2.2.2.2.1 0 (mem_univ _)
    simp [lap, dxx, MetaMathlibExt.partialDeriv, dx, pderiv, Real.pi_ne_zero] at bad

-- The field x₀ − t travels with unit velocity in the first direction. The state law
-- depends on both density and this transported entropy.
example (ρ : F) : thermal univ ρ (fun x ↦ ρ x * exp (x.2 0 - x.1))
    (fun i _ ↦ if i = 0 then 1 else 0) := by
  refine Or.inr (Or.inl ⟨fun x ↦ x.2 0 - x.1, fun z ↦ z.1 * exp z.2, by fun_prop,
    ⟨univ, isOpen_univ, by fun_prop, fun _ _ ↦ mem_univ _⟩, ?_⟩)
  intro x _
  refine ⟨?_, rfl⟩
  simp [adv, dx, pderiv, fderiv_sub_const, (hasFDerivAt_apply (𝕜 := ℝ) 0 x.2).fderiv]

-- A polytrope admits a single pressure law for the whole range of positive densities.
example (ρ : F) (hρ : ∀ x, 0 < ρ x) :
    barotropic univ ρ (fun x ↦ 3 * ρ x ^ (5 / 3 : ℝ)) (fun a ↦ 3 * a ^ (5 / 3 : ℝ)) := by
  simpa using (laws isOpen_univ ordConnected_univ isOpen_univ 1 ρ 1 0 0 0).2.2.2
    3 (5 / 3) (by norm_num) (by norm_num) (fun x _ ↦ hρ x)

/-- A quadratic potential in the first coordinate. -/
private noncomputable def potential (x : S) : ℝ := x.2 0 ^ 2

private lemma first (j : Fin 3) (x : S) :
    dx j potential x = 2 * x.2 0 * (Pi.single j 1 : X) 0 := by
  simp only [dx, potential, pderiv, ((hasFDerivAt_apply (𝕜 := ℝ) 0 x.2).pow 2).fderiv]
  norm_num [two_smul, two_mul, add_mul]

private lemma second (i j : Fin 3) (x : S) :
    HasDerivAt (fun a : ℝ ↦ dx j potential (x.1, x.2 + a • (Pi.single i 1 : X)))
      (2 * (Pi.single i 1 : X) 0 * (Pi.single j 1 : X) 0) 0 := by
  simp only [first, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single i 1 : X) 0)).const_add (x.2 0)
  simpa only [one_mul] using (h.const_mul 2).mul_const ((Pi.single j 1 : X) 0)

-- Hydrostatic balance in the open slab x₀² < 1: the pressure is 1 − x₀² and ΔΦ = 2.
example : solution (univ ×ˢ {y : X | y 0 ^ 2 < 1}) (2 / (4 * π)) 1
    (fun x ↦ 1 - potential x) potential 0 := by
  have ho : IsOpen {y : X | y 0 ^ 2 < 1} := isOpen_lt (by fun_prop) continuous_const
  have hφ : ContDiff ℝ 1 potential := by unfold potential; fun_prop
  apply (laws isOpen_univ ordConnected_univ ho _ _ _ _ _ 0).1.mpr
  refine ⟨by positivity, ⟨contDiffOn_const, (contDiff_const.sub hφ).contDiffOn,
    fun _ ↦ contDiffOn_const, hφ.contDiffOn, ?_, fun _ hx ↦ ⟨zero_lt_one, sub_pos.mpr hx.2⟩⟩,
    ?_, ?_, ?_, Or.inl ⟨2, by norm_num, ?_⟩⟩
  · intro i j
    refine ⟨?_, fun x _ ↦ (second i j x).congr_deriv (second i j x).deriv.symm⟩
    exact continuousOn_const.congr (fun x _ ↦ (second i j x).deriv)
  · simp [adv, GravityGas.divergence, spaceDivergence]
  · simp [momentum, adv, dx, pderiv, fderiv_const_sub]
  · intro x _
    have eq (i : Fin 3) : dxx i i potential x =
        2 * (Pi.single i 1 : X) 0 * (Pi.single i 1 : X) 0 := (second i i x).deriv
    norm_num [lap, Fin.sum_univ_three, eq, Pi.single_apply]
    field_simp
  · simp [adv, GravityGas.divergence, spaceDivergence, potential]

end GravityGasTest
