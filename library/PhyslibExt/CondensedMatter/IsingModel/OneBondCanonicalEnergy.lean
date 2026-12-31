/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import PhyslibExt.Chemistry.FiniteEnsembles
public import PhyslibExt.CondensedMatter.IsingModel.Gibbs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Canonical thermodynamics of a single Ising bond

Exact canonical partition function, mean energy, inverse-temperature derivative, temperature
limits, and real analyticity of the Helmholtz free energy for the zero-field Ising model on the
single edge `⊤ : SimpleGraph (Fin 2)`.

## i. Overview

On the complete graph on two vertices `Fin 2` at zero external field with coupling `J > 0` and
Boltzmann constant `kB > 0`, the configuration space `ConfigSpace (Fin 2)` has four elements.
Evaluating the finite sum gives `Z b = 4 * cosh (b * J)`, from which `U b = -J * tanh (b * J)`
follows by differentiating `log Z` with respect to the inverse temperature `b`. Taking
`β T = 1 / (kB * T)` yields the high- and low-temperature limits `U (β T) → 0` as `T → ∞`
and `U (β T) → -J` as `T → 0⁺`, together with the explicit formula
`F T = -kB * T * log (Z (β T))` and real analyticity of `F` on `(0, ∞)`.

## ii. Key results

- `StatMech.Ising.one_bond_canonical_energy` : exact canonical partition function, mean energy,
  logarithmic derivative, temperature limits, and real analyticity of the free energy for a
  single Ising bond.

## iii. Table of contents

- A. Helper lemmas for the single-edge configuration space
- B. Single-bond canonical thermodynamics

## iv. References

- [David Tong, *Statistical Physics* (§§1.3.1–1.3.2, (1.20)–(1.22) and (1.25);
  §1.3.4, (1.36); §5.2, (5.192)–(5.193); §5.2.3)][tong2021statistical]
-/

public section

open Chemistry.FiniteEnsembles Filter Topology

namespace StatMech.Ising

/-! ## A. Helper lemmas for the single-edge configuration space -/

private lemma edgeFinset_top_fin2 : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
  decide

private lemma sum_config_fin2 (f : ConfigSpace (Fin 2) → ℝ) :
    ∑ s, f s = f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  rw [← Equiv.sum_comp (piFinTwoEquiv (fun _ : Fin 2 => Bool)).symm f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, piFinTwoEquiv_symm_apply]
  rw [← add_assoc]
  rfl

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : ∀ x : ℝ,
      Real.tanh x = (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
    intro x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hneg : Real.exp (-x) = Real.exp (-(2 * x)) * Real.exp x := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hneg]
    field_simp
  have hfun : Real.tanh = fun x : ℝ =>
      (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := funext heq
  rw [hfun]
  have hexp : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id))
  have hnum : Tendsto (fun x : ℝ => 1 - Real.exp (-(2 * x))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-(2 * x))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp
  have hdiv : Tendsto (fun x : ℝ => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))))
      atTop (𝓝 ((1 - 0) / (1 + 0))) := hnum.div hden (by norm_num)
  simpa only [sub_zero, add_zero, div_one] using hdiv

/-! ## B. Single-bond canonical thermodynamics -/

/-- Take the complete simple graph on `Fin 2` at zero field, with coupling `J > 0` and
Boltzmann constant `kB > 0`. A configuration assigns a Boolean to each site (`true` for `+1`,
`false` for `-1`). There is just one edge, so scaling the unit Hamiltonian by `J` gives the
whole pair energy `-J * σ₀ * σ₁`.

At every inverse temperature `b > 0`, the canonical partition function `Z` equals the unit
coupling partition function at `b * J` and is `4 * cosh (b * J)`. The mean energy `U b` is
`-J * tanh (b * J)`, and `log Z` has derivative `-U b` with respect to `b`. With
`β T = 1 / (kB * T)`, the mean energy tends to zero as `T → ∞` and to `-J` as `T → 0⁺`.
The Helmholtz free energy is `-kB * T * log (Z (β T))` for `T > 0` and is real analytic there.

Source: [David Tong, *Statistical Physics* (§§1.3.1–1.3.2, (1.20)–(1.22) and (1.25);
§1.3.4, (1.36); §5.2, (5.192)–(5.193); §5.2.3)][tong2021statistical]. Tong gives the Ising
energy, the canonical identities and the finite-sum analyticity argument. The source does not
prove the single-bond formulas or their temperature limits explicitly. -/
theorem one_bond_canonical_energy (J kB : ℝ) (hJ : 0 < J) (hkB : 0 < kB) :
    let G : SimpleGraph (Fin 2) := ⊤
    let E := fun s : ConfigSpace (Fin 2) => J * hamiltonian G 0 s
    let Z := partitionFunction E
    let U := meanEnergy E
    let β := fun T : ℝ => 1 / (kB * T)
    let F := fun T => helmholtzFreeEnergy E (β T)
    (∀ b : ℝ, 0 < b →
      Z b = isingZ G (b * J) 0 ∧
      Z b = 4 * Real.cosh (b * J) ∧
      U b = -J * Real.tanh (b * J) ∧
      HasDerivAt (fun x => Real.log (Z x)) (-(U b)) b) ∧
    Tendsto (fun T => U (β T)) atTop (𝓝 0) ∧
    Tendsto (fun T => U (β T)) (𝓝[>] 0) (𝓝 (-J)) ∧
    (∀ T : ℝ, 0 < T → F T = -kB * T * Real.log (Z (β T))) ∧
    AnalyticOnNhd ℝ F (Set.Ioi 0) := by
  intro G E Z U β F
  have hZ_ising : ∀ b : ℝ, Z b = isingZ G (b * J) 0 := by
    intro b
    unfold Z partitionFunction isingZ isingWeight E
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    ring
  have hZ_cosh : ∀ b : ℝ, Z b = 4 * Real.cosh (b * J) := by
    intro b
    rw [hZ_ising, isingZ, sum_config_fin2]
    simp only [isingWeight, hamiltonian, G, edgeFinset_top_fin2, Finset.sum_singleton, bond_mk]
    simp [spin, Real.cosh_eq]
    ring
  have hderiv : ∀ b : ℝ, HasDerivAt (fun x => Real.log (Z x)) (-(U b)) b := fun b =>
    hasDerivAt_log_partitionFunction E b
  have hU_tanh : ∀ b : ℝ, U b = -J * Real.tanh (b * J) := by
    intro b
    have hZ_fun : Z = fun x : ℝ => 4 * Real.cosh (x * J) := funext hZ_cosh
    have hlin : HasDerivAt (fun x : ℝ => x * J) J b := by
      simpa using (hasDerivAt_id b).mul_const J
    have hcosh_pos : 0 < 4 * Real.cosh (b * J) := by
      have := Real.cosh_pos (b * J)
      linarith
    have hlog_deriv :
        HasDerivAt (fun x : ℝ => Real.log (4 * Real.cosh (x * J)))
          (J * Real.tanh (b * J)) b := by
      have h1 := ((Real.hasDerivAt_cosh (b * J)).comp b hlin).const_mul (4 : ℝ)
      refine (h1.log hcosh_pos.ne').congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]
      dsimp only [Function.comp_apply]
      have hcosh_ne : Real.cosh (b * J) ≠ 0 := (Real.cosh_pos (b * J)).ne'
      field_simp
    have heq_deriv : -(U b) = J * Real.tanh (b * J) := by
      have hd := hderiv b
      rw [hZ_fun] at hd
      exact hd.unique hlog_deriv
    linarith
  have hF_eq : ∀ T : ℝ, 0 < T → F T = -kB * T * Real.log (Z (β T)) := by
    intro T hT
    have hkB_ne : kB ≠ 0 := hkB.ne'
    have hT_ne : T ≠ 0 := hT.ne'
    unfold F helmholtzFreeEnergy β
    field_simp
    ring
  refine ⟨?_, ?_, ?_, hF_eq, ?_⟩
  · intro b _
    exact ⟨hZ_ising b, hZ_cosh b, hU_tanh b, hderiv b⟩
  · have hβ_zero : Tendsto β atTop (𝓝 0) := by
      have hprod : Tendsto (fun T : ℝ => kB * T) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hkB tendsto_id
      exact (tendsto_inv_atTop_zero.comp hprod).congr fun T => by simp [β]
    have harg : Tendsto (fun T : ℝ => β T * J) atTop (𝓝 0) := by
      simpa only [zero_mul] using hβ_zero.mul_const J
    have htanh : Tendsto (fun T : ℝ => -J * Real.tanh (β T * J)) atTop (𝓝 0) := by
      have hcont : ContinuousAt Real.tanh 0 := by
        have hfn : Real.tanh = fun x : ℝ => Real.sinh x / Real.cosh x :=
          funext Real.tanh_eq_sinh_div_cosh
        rw [hfn]
        exact (Real.continuous_sinh.div Real.continuous_cosh
          (fun x => (Real.cosh_pos x).ne')).continuousAt
      have ht : Tendsto (fun T : ℝ => Real.tanh (β T * J)) atTop (𝓝 (Real.tanh 0)) :=
        hcont.tendsto.comp harg
      rw [Real.tanh_zero] at ht
      simpa only [mul_zero] using ht.const_mul (-J)
    exact htanh.congr fun T => (hU_tanh (β T)).symm
  · have hkBT : Tendsto (fun T : ℝ => kB * T) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : ContinuousAt (fun T : ℝ => kB * T) 0 :=
          continuousAt_const.mul continuousAt_id
        simpa only [mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with T hT
        exact mul_pos hkB hT
    have hβ_atTop : Tendsto β (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hkBT).congr fun T => by simp [β]
    have harg_atTop : Tendsto (fun T : ℝ => β T * J) (𝓝[>] 0) atTop :=
      Filter.Tendsto.atTop_mul_const hJ hβ_atTop
    have htanh : Tendsto (fun T : ℝ => -J * Real.tanh (β T * J)) (𝓝[>] 0) (𝓝 (-J)) := by
      have ht : Tendsto (fun T : ℝ => Real.tanh (β T * J)) (𝓝[>] 0) (𝓝 1) :=
        (tendsto_tanh_atTop.comp harg_atTop).congr fun _ => rfl
      simpa only [mul_one] using ht.const_mul (-J)
    exact htanh.congr fun T => (hU_tanh (β T)).symm
  · intro T hT
    have hT_pos : 0 < T := hT
    have hβ_an : AnalyticAt ℝ β T := by
      unfold β
      exact analyticAt_const.div (analyticAt_const.mul analyticAt_id) (mul_pos hkB hT_pos).ne'
    have hZ_an : AnalyticAt ℝ Z (β T) := by
      unfold Z partitionFunction
      exact Finset.analyticAt_fun_sum Finset.univ fun s _ =>
        analyticAt_rexp.comp (analyticAt_id.neg.mul analyticAt_const)
    have hlog_an : AnalyticAt ℝ (fun t : ℝ => Real.log (Z (β t))) T :=
      ((analyticAt_log (partitionFunction_pos E (β T))).comp hZ_an).comp hβ_an
    have hG_an : AnalyticAt ℝ (fun t : ℝ => -kB * t * Real.log (Z (β t))) T :=
      (analyticAt_const.mul analyticAt_id).mul hlog_an
    refine hG_an.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hT] with t ht
    exact (hF_eq t ht).symm

end StatMech.Ising
