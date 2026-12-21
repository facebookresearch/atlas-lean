/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CliffordAlgebra.DiracHestenes
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases

/-! Tests of the spin-plane sign and the time derivative in the Dirac–Hestenes equivalence. -/

noncomputable section
open Matrix CliffordAlgebra DiracHestenes

private abbrev V := Fin 4 → ℝ
private abbrev Q := QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : Fin 4 → ℝ)
private abbrev b (i : Fin 4) : V := Pi.single i 1
private abbrev g (i : Fin 4) := ι Q (b i)
private abbrev u : Fin 4 → ℂ := Pi.single 0 1

-- The chosen order of the two spatial generators gives +i, not -i, on the reference column.
example : ∃ (Φ : even Q ≃ₗ[ℝ] (Fin 4 → ℂ)) (J : even Q),
    J.val = g 2 * g 1 ∧ Φ J = Complex.I • u ∧ Φ (J * J) = -u := by
  obtain ⟨M, Φ, J, -, hJ, -, hsq, -, hu, hΦ, -⟩ := dirac_hestenes_equivalence
  refine ⟨Φ, J, hJ, (hΦ J).trans hu, ?_⟩
  rw [← pow_two, hsq, map_neg, hΦ]; simp [u]
  funext i; fin_cases i <;> norm_num [Matrix.col, Matrix.one_apply, Pi.single_apply]

-- At the origin the field 1 - tJ solves the free equation with mass 1: its time derivative
-- is -J, so multiplying it on the right by J gives +1. Check the induced matrix equation.
example (c : (Fin 8 → ℝ) ≃ₗ[ℝ] even Q) :
    ∃ (M : CliffordAlgebra Q →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ)
      (Φ : even Q ≃ₗ[ℝ] (Fin 4 → ℂ)) (J : even Q), J.val = g 2 * g 1 ∧
      let Ψ := fun x : V => Φ (1 - x 0 • J)
      Complex.I • (∑ i, M (if i = 0 then g i else -g i) *ᵥ fderiv ℝ Ψ 0 (b i)) = Ψ 0 := by
  obtain ⟨M, Φ, J, -, hJ, -, hsq, -, -, -, -, -, hfield⟩ := dirac_hestenes_equivalence
  refine ⟨M, Φ, J, hJ, ?_⟩
  let L : V →L[ℝ] (Fin 8 → ℝ) := (ContinuousLinearMap.proj 0).smulRight (c.symm J)
  let p := fun x : V => c.symm 1 - L x
  have hp : ContDiffOn ℝ 1 p Set.univ := (contDiff_const.sub L.contDiff).contDiffOn
  have hd : fderiv ℝ p 0 = -L := (L.hasFDerivAt.const_sub (c.symm 1)).fderiv
  have hcomp (x : V) : c (p x) = 1 - x 0 • J := by simp [p, L]
  have h := hfield c Set.univ isOpen_univ p hp (fun _ => 0) continuousOn_const 1 0 0
    (Set.mem_univ _)
  have hj : (J.val * J.val : CliffordAlgebra Q) = -1 := by
    simpa only [pow_two, Subalgebra.coe_mul, Subalgebra.coe_neg, Subalgebra.coe_one] using
      congrArg Subtype.val hsq
  have hreal : (∑ i, (if i = 0 then g i else -g i) * (c (fderiv ℝ p 0 (b i)) : CliffordAlgebra Q)) *
      J - (0 : ℝ) • (ι Q 0 * c (p 0)) = (1 : ℝ) • ((c (p 0) : CliffordAlgebra Q) * g 0) := by
    simp [hd, L, b, Fin.sum_univ_four, Pi.single_apply, hcomp, mul_assoc, hj]
  simpa [hcomp, sub_eq_zero] using h.mp hreal
