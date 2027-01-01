/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.StrictSignBendixson
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.NormNum

/-!
# Testing the strict-sign Bendixson criterion

The damped oscillator has divergence $-1$, and its time reversal has divergence $1$.
Neither admits a nonconstant periodic orbit in the plane.
-/

namespace MathlibExtTest.Analysis.ODE.StrictSignBendixson

open Set MathlibExt.Analysis.ODE.PlanarFlowStability
open MathlibExt.Probability.FokkerPlanck (divergence pderiv)

/-- **Damped oscillator.** The system $x'=y$, $y'=-x-y$ has no nonconstant periodic orbit. -/
public theorem dampedOscillator (γ : ℝ → ℝ × ℝ) :
    ¬ IsPeriodicOrbit (fun p => (p.2, -p.1 - p.2)) univ γ := by
  have hsc : ContractibleSpace (univ : Set (ℝ × ℝ)) :=
    (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ))).contractibleSpace univ_nonempty
  apply not_isPeriodicOrbit_of_strictSign_divergence isOpen_univ contDiff_snd.contDiffOn
    (contDiff_fst.neg.sub contDiff_snd).contDiffOn _ γ
  right
  intro p _
  let A := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let B := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  change (∑ i : Fin 2, _) < 0
  rw [Fin.sum_univ_two]
  change fderiv ℝ B _ _ + fderiv ℝ (-⇑A - ⇑B) _ _ < 0
  rw [B.hasFDerivAt.fderiv, (A.hasFDerivAt.neg.sub B.hasFDerivAt).fderiv]
  norm_num [A, B]

/-- **Time-reversed oscillator.** The system $x'=-y$, $y'=x+y$ has no nonconstant periodic orbit. -/
public theorem reversedOscillator (γ : ℝ → ℝ × ℝ) :
    ¬ IsPeriodicOrbit (fun p => (-p.2, p.1 + p.2)) univ γ := by
  have hsc : ContractibleSpace (univ : Set (ℝ × ℝ)) :=
    (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ))).contractibleSpace univ_nonempty
  apply not_isPeriodicOrbit_of_strictSign_divergence isOpen_univ contDiff_snd.neg.contDiffOn
    (contDiff_fst.add contDiff_snd).contDiffOn _ γ
  left
  intro p _
  let A := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let B := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  change 0 < ∑ i : Fin 2, _
  rw [Fin.sum_univ_two]
  change 0 < fderiv ℝ (-⇑B) _ _ + fderiv ℝ (⇑A + ⇑B) _ _
  rw [B.hasFDerivAt.neg.fderiv, (A.hasFDerivAt.add B.hasFDerivAt).fderiv]
  norm_num [A, B]

end MathlibExtTest.Analysis.ODE.StrictSignBendixson
