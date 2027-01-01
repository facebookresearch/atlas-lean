/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.EquilibriumPropagation.Hopfield
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the equilibrium propagation gradient and the tied-weight update -/

noncomputable section

namespace DomainsTest.Biology.Neuroscience.EquilibriumPropagation

open Domains.Biology.Neuroscience.EquilibriumPropagation Filter
open scoped Topology

private def E (q : ℝ × ℝ) := q.2 ^ 2 / 2 - q.1 * q.2
private def C (q : ℝ × ℝ) := q.2 + 2 * q.1
private def state (z : ℝ × ℝ) := z.1 - z.2

private theorem scalarBranch (θ : ℝ) : IsBranch E C θ state := by
  refine ⟨by unfold state; fun_prop, Eventually.of_forall fun z => ?_⟩
  have hd (s : ℝ) : HasDerivAt (totalEnergy E C z) (s - z.1 + z.2) s := by
    have h := hasDerivAt_id' s
    exact ((((h.pow 2).div_const 2).sub (h.const_mul z.1)).add
      ((h.add_const (2 * z.1)).const_mul z.2)).congr_deriv (by ring)
  have hg : fderiv ℝ (totalEnergy E C z) = fun s =>
      (s - z.1 + z.2) • ContinuousLinearMap.id ℝ ℝ := by
    funext s
    apply ContinuousLinearMap.ext
    intro v
    rw [(hd s).hasFDerivAt.fderiv]
    simp [mul_comm]
  unfold IsEquilibrium
  rw [hg]
  refine ⟨by simp [state], ?_⟩
  intro v hv
  have h := (((hasDerivAt_id' (state z)).sub_const z.1).add_const z.2).smul_const
    (ContinuousLinearMap.id ℝ ℝ)
  rw [h.hasFDerivAt.fderiv]
  simpa using mul_self_pos.mpr hv

/-- The free objective is `3θ`. The direct derivative `2` leaves `1` for the energy contrast. -/
example (θ : ℝ) :
    let dE := fun β => fderiv ℝ (fun t => E (t, state (θ, β))) θ
    Tendsto (fun β : ℝ => β⁻¹ • (dE β - dE 0)) (𝓝[≠] 0) (𝓝 (ContinuousLinearMap.id ℝ ℝ)) := by
  have h := (gradient (by unfold E; fun_prop) (by unfold C; fun_prop) (scalarBranch θ)).2.2
  have hJ : HasDerivAt (fun t => C (t, state (t, 0))) 3 θ := by
    simpa [C, state] using ((hasDerivAt_id' θ).fun_add
      ((hasDerivAt_id' θ).const_mul 2)).congr_deriv
      (show (1 : ℝ) + 2 * 1 = 3 by norm_num)
  have hC := ((hasDerivAt_id' θ).const_mul 2).const_add (state (θ, 0))
  have heq : fderiv ℝ (fun t => C (t, state (t, 0))) θ -
      fderiv ℝ (fun t => C (t, state (θ, 0))) θ = ContinuousLinearMap.id ℝ ℝ := by
    unfold C at hJ ⊢
    rw [hJ.hasFDerivAt.fderiv, hC.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp
    ring
  rw [heq] at h
  exact h

/-- Both orientations of the same weight contribute to the derivative. -/
example : HasDerivAt (fun w => hopfieldEnergy id (tiedWeight (fun _ _ => 4) false true w)
    0 (fun k => if k then 3 else 2)) (-6) 4 := by
  exact (weight_derivative id (W := fun _ _ : Bool => 4) (fun _ _ => rfl)
    0 (fun k => if k then 3 else 2) (show false ≠ true by decide)).congr_deriv (by norm_num)

/-- The other unit contributes `4 · 3`, the bias `1` and the leak `-2`. -/
example : -(fderiv ℝ (hopfieldEnergy id (fun _ _ : Bool => 4) (fun _ => 1))
    (fun k => if k then 3 else 2) (Pi.single false 1)) = 11 := by
  rw [force differentiable_id (fun _ _ => rfl)]
  norm_num [show Finset.univ.erase false = {true} by decide]

/-- The critical point at `s = 0` has a local continuation in both variables. -/
example : ∃ u, IsBranch E C 0 u ∧ u (0, 0) = 0 := by
  have h := (scalarBranch 0).2.self_of_nhds
  rw [show state (0, 0) = 0 by simp [state]] at h
  exact exists_branch (by unfold E; fun_prop) (by unfold C; fun_prop) h

/-- A fixed input of one makes the product contrast a difference of output values. -/
example :
    let a := fun s : ℝ => fun k : Bool => if k then s else 1
    let W := fun _ _ : Bool => (4 : ℝ)
    let e := fun q : ℝ × ℝ => hopfieldEnergy id (tiedWeight W false true q.1) 0 (a q.2)
    let c := fun q : ℝ × ℝ => (q.2 - 1) ^ 2 / 2
    ∀ u, IsBranch e c 4 u → Tendsto (fun β : ℝ => (u (4, β) - u (4, 0)) / β) (𝓝[≠] 0)
      (𝓝 (-deriv (fun w => c (w, u (w, 0))) 4)) := by
  intro a W e c u hu
  have ha : ContDiff ℝ 2 a := by
    apply contDiff_pi.mpr
    intro k
    cases k <;> simp [a] <;> fun_prop
  have ht := contrastive_update (ρ := id) (W := W) (y := fun s : ℝ => fun _ : Unit => s)
    contDiff_id (fun _ _ => rfl) 0 (show false ≠ true by decide) ha (by fun_prop) (fun _ => 1)
  simpa [a, W, e, c] using ht u (by simpa [W, c, e] using hu)

end DomainsTest.Biology.Neuroscience.EquilibriumPropagation
