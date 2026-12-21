/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.PlanarCompetitive
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Set.Pi
import Mathlib.Tactic.FinCases

/-! Tests for `MathlibExt.Analysis.ODE.PlanarCompetitive`, on the linear competitive system
`z' = A z` with `A = !![-2, -1; -1, -2]`, whose coordinates interact through the off-diagonal
entries `-1`: each coordinate of the solution `t ↦ (e^{-3t} + e^{-t}, e^{-3t} - e^{-t})` is
eventually monotone or antitone, the solution converges to the zero `0` of the field, and no
solution is periodic unless constant. -/

@[expose] public section

open Set Filter
open scoped Topology

namespace MathlibExtTest.Analysis.ODE.PlanarCompetitive

open MathlibExt.Analysis.ODE.PlanarCompetitive

/-- The matrix of the linear competitive system. -/
private noncomputable abbrev A : Matrix (Fin 2) (Fin 2) ℝ := !![-2, -1; -1, -2]

/-- The field `z ↦ A z`, as a continuous linear map. -/
private noncomputable abbrev L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

private theorem L_apply (z : Fin 2 → ℝ) : L z = ![-2 * z 0 - z 1, -z 0 - 2 * z 1] := by
  funext i
  fin_cases i <;> simp [L, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The field `z ↦ A z` is competitive everywhere: its off-diagonal partial derivatives are `-1`. -/
private theorem L_competitive :
    ∀ z ∈ (univ : Set (Fin 2 → ℝ)),
      fderiv ℝ L z (Pi.single 1 1) 0 ≤ 0 ∧ fderiv ℝ L z (Pi.single 0 1) 1 ≤ 0 := by
  intro z _
  rw [L.fderiv, L_apply, L_apply]
  norm_num

/-- The solution `t ↦ (e^{-3t} + e^{-t}, e^{-3t} - e^{-t})` of `z' = A z`. -/
private noncomputable def sol (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-(3 * t)) + Real.exp (-t), Real.exp (-(3 * t)) - Real.exp (-t)]

private theorem sol_hasDerivAt (t : ℝ) : HasDerivAt sol (L (sol t)) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  have h3 : HasDerivAt (fun s => Real.exp (-(3 * s))) (Real.exp (-(3 * t)) * (-3)) t := by
    simpa using ((hasDerivAt_id t).const_mul 3).neg.exp
  have h1 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t := by
    simpa using (hasDerivAt_neg t).exp
  change HasDerivAt (fun x => sol x i) (L (sol t) i) t
  rw [L_apply]
  fin_cases i
  · convert h3.fun_add h1 using 1 <;> simp [sol]; ring
  · convert h3.fun_sub h1 using 1 <;> simp [sol]; ring

private theorem sol_isIntegralCurveOn : IsIntegralCurveOn sol (fun _ => L) (Ici 0) :=
  fun t _ => (sol_hasDerivAt t).hasDerivWithinAt

private theorem sol_mem (t : ℝ) (ht : 0 ≤ t) : sol t ∈ Icc (fun _ => -1) (fun _ => 2) := by
  have e3 : Real.exp (-(3 * t)) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
  have e1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have p3 := Real.exp_pos (-(3 * t))
  have p1 := Real.exp_pos (-t)
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp [sol] <;> linarith

-- Each coordinate of a solution is eventually monotone or antitone.
example : ∃ t₀, 0 ≤ t₀ ∧ ∀ i : Fin 2,
    MonotoneOn (fun t => sol t i) (Ici t₀) ∨ AntitoneOn (fun t => sol t i) (Ici t₀) :=
  eventually_monotone_of_competitive isOpen_univ L.contDiff.contDiffOn L_competitive
    (fun t _ => sol_hasDerivAt t) (fun _ _ => mem_univ _)

-- Bounded orbits converge to a zero of the field: here the solution converges to `0`, the only
-- zero of `z ↦ A z` in the box.
example : ∃ p ∈ Icc (fun _ => (-1 : ℝ)) (fun _ => 2), L p = 0 ∧ Tendsto sol atTop (𝓝 p) :=
  exists_tendsto_of_competitive isOpen_univ L.contDiff.contDiffOn L_competitive isCompact_Icc
    (subset_univ _) sol_isIntegralCurveOn sol_mem

-- No solution of `z' = A z` is periodic unless constant.
example (γ : ℝ → Fin 2 → ℝ) (hγ : IsIntegralCurveOn γ (fun _ => L) (Ici 0)) {T : ℝ} (hT : 0 < T)
    (hper : ∀ t, 0 ≤ t → γ (t + T) = γ t) : ∀ t, 0 ≤ t → γ t = γ 0 :=
  eq_of_periodic_of_competitive isOpen_univ L.contDiff.contDiffOn L_competitive hγ
    (fun _ _ => mem_univ _) hT hper

end MathlibExtTest.Analysis.ODE.PlanarCompetitive
