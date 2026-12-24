/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.ComplexVelocityPotential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for the complex velocity potential

The stagnation-point flow `u = x`, `v = -y` on the whole plane is incompressible and irrotational,
with complex velocity `W z = z`. For it, `WantedExt.Physics.complex_velocity_potential` gives the
velocity identities of the potential `z ^ 2 / 2`, and its form without connectedness,
`FluidDynamics.PlanarPotentialFlow.complex_velocity_potential`, gives zero circulation and zero
flux round every `C¹` loop, the plane being simply connected.
-/

open Set Complex

namespace PhyslibExtTest.FluidDynamics.ComplexVelocityPotential

private lemma hasFDerivAt_re (z : ℂ) : HasFDerivAt (fun z : ℂ => z.re) reCLM z :=
  reCLM.hasFDerivAt

private lemma hasFDerivAt_neg_im (z : ℂ) : HasFDerivAt (fun z : ℂ => -z.im) (-imCLM) z :=
  imCLM.hasFDerivAt.neg

private lemma contDiffOn_re : ContDiffOn ℝ 1 (fun z : ℂ => z.re) univ :=
  reCLM.contDiff.contDiffOn

private lemma contDiffOn_neg_im : ContDiffOn ℝ 1 (fun z : ℂ => -z.im) univ :=
  imCLM.contDiff.neg.contDiffOn

/-- The stagnation-point flow is incompressible. -/
private lemma incompressible : ∀ z ∈ (univ : Set ℂ),
    fderiv ℝ (fun z : ℂ => z.re) z 1 + fderiv ℝ (fun z : ℂ => -z.im) z I = 0 := fun z _ => by
  simp [(hasFDerivAt_re z).fderiv, (hasFDerivAt_neg_im z).fderiv]

/-- The stagnation-point flow is irrotational. -/
private lemma irrotational : ∀ z ∈ (univ : Set ℂ),
    fderiv ℝ (fun z : ℂ => -z.im) z 1 - fderiv ℝ (fun z : ℂ => z.re) z I = 0 := fun z _ => by
  simp [(hasFDerivAt_re z).fderiv, (hasFDerivAt_neg_im z).fderiv]

/-- `z ^ 2 / 2` is a complex potential of the stagnation-point flow. -/
private lemma hasDerivAt_potential (z : ℂ) :
    HasDerivAt (fun x : ℂ => x ^ 2 / 2) ((z.re : ℂ) - I * ((-z.im : ℝ) : ℂ)) z := by
  convert (hasDerivAt_pow 2 z).div_const 2 using 1
  apply Complex.ext <;> simp

/-- The velocity potential `Re (z ^ 2 / 2)` has `x`-derivative `u = x` and `y`-derivative
`v = -y`, and the stream function `Im (z ^ 2 / 2)` has `x`-derivative `-v = y`. -/
example (z : ℂ) :
    fderiv ℝ (fun x : ℂ => (x ^ 2 / 2).re) z 1 = z.re ∧
      fderiv ℝ (fun x : ℂ => (x ^ 2 / 2).re) z I = -z.im ∧
      fderiv ℝ (fun x : ℂ => (x ^ 2 / 2).im) z 1 = z.im := by
  obtain ⟨-, -, -, -, hS, -⟩ := WantedExt.Physics.complex_velocity_potential univ isOpen_univ
    isConnected_univ _ _ contDiffOn_re contDiffOn_neg_im incompressible irrotational
  obtain ⟨-, -, hpot⟩ := hS univ isOpen_univ isConnected_univ subset_rfl
  obtain ⟨-, -, -, hid, -, -⟩ := hpot (fun x => x ^ 2 / 2) fun x _ => hasDerivAt_potential x
  obtain ⟨h1, -, h2, h3, -, -⟩ := hid z (mem_univ z)
  exact ⟨h1, h2, by simpa using h3⟩

/-- The plane is simply connected. -/
private lemma isSimplyConnected_univ : IsSimplyConnected (univ : Set ℂ) :=
  (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance

/-- Round every `C¹` loop the stagnation-point flow has zero circulation and zero flux. -/
example (γ : ℝ → ℂ) (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (h01 : γ 0 = γ 1) :
    (∫ t in (0 : ℝ)..1, (γ t).re * (derivWithin γ (Icc 0 1) t).re +
        -(γ t).im * (derivWithin γ (Icc 0 1) t).im) = 0 ∧
      (∫ t in (0 : ℝ)..1, (γ t).re * (derivWithin γ (Icc 0 1) t).im -
        -(γ t).im * (derivWithin γ (Icc 0 1) t).re) = 0 := by
  obtain ⟨-, -, hsc, -, -, hloop⟩ := FluidDynamics.PlanarPotentialFlow.complex_velocity_potential
    univ isOpen_univ _ _ contDiffOn_re contDiffOn_neg_im incompressible irrotational
  obtain ⟨-, -, hP, hexact, -, -⟩ := hloop γ hγ (fun _ _ => mem_univ _) h01
  have h0 := hP.symm.trans (not_not.1 fun hne => hexact hne (hsc isSimplyConnected_univ))
  exact ⟨by simpa using congrArg Complex.re h0, by simpa using congrArg Complex.im h0⟩

end PhyslibExtTest.FluidDynamics.ComplexVelocityPotential
