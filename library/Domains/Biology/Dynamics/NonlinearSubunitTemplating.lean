/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PrionStrainParams
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.Nagumo
import MathlibExt.Analysis.ODE.LocalExponentialStability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Local stability under nonlinear subunit templating

The model is defined by
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.TemplateParams`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.TemplateState`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.physicalStates`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.templateField`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.templateDiseaseFree`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.IsPhysicalSolutionOn`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.IsTemplateLyapunovStable`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.IsTemplateLocallyAsymptoticallyStable`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.IsTemplateUnstable`.
For positive parameters and a nonnegative `C¹` templating function on `[0, ∞)` with `f 0 = 0`,
the disease-free equilibrium is locally asymptotically stable below the strict threshold and
unstable above it. A zero right derivative implies Lyapunov stability.

The proof extends the templating function to negative arguments, changes coordinates to
`(V, S, U, P - x₀ U)`, and proves invariance of the nonnegative cone. Below threshold, the
upper triangular Jacobian is Hurwitz; exponential decay and uniqueness give forward existence,
finite-segment stability and attraction. Above threshold, the subunit coordinate grows
exponentially while a trajectory stays near the equilibrium; compact exit gives a finite
physical escaping segment.

## Main results

* `WantedExt.Biology.NonlinearSubunitTemplatingWanted.diseaseFree_local_stability`:
  the equilibrium, both strict threshold cases and the zero right derivative case.

The private proof declarations are
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.extension`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.extension_hasDerivAt`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.extension_contDiff`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.eqPoint`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.field`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.jacobian`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.field_contDiff`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.jacobian_hurwitz`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.field_hasFDerivAt`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.field_nonnegative`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.field_invariant`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.stateMap`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.coordsMap`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.stateMap_coordsMap`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.coordsMap_stateMap`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.stateMap_equilibrium`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.stateMap_physical`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.coordsMap_field`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.stateMap_field`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.coordsMap_solution`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.stateMap_solution`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.stable_of_below`,
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.unstable_of_above`.

Source: P. Lemarre, L. Pujo-Menjouet and S. S. Sindi, "Generalizing a mathematical model of
prion aggregation allows strain coexistence and co-stability by including a novel misfolded
species", Journal of Mathematical Biology 78 (2019), 465–495, Section 3, System (9),
Proposition 1. https://doi.org/10.1007/s00285-018-1280-4
-/

@[expose] public section

namespace WantedExt.Biology.NonlinearSubunitTemplatingWanted

open Set Filter
open scoped Topology

/-- Single-strain aggregation parameters, with templating, reversion and subunit degradation. -/
structure TemplateParams extends PrionCompetitiveExclusionWanted.Params 0 where
  rho : ℝ
  omega : ℝ
  delta : ℝ

/-- Normal monomers, misfolded subunits, aggregate number and aggregate mass: `(V, S, U, P)`. -/
abbrev TemplateState := ℝ × ℝ × ℝ × ℝ

/-- The physical state space `X = {V, S, U, P - x₀ U ≥ 0}`. -/
def physicalStates (p : TemplateParams) : Set TemplateState :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2.1 ∧
    0 ≤ z.2.2.2 - p.x 0 * z.2.2.1}

/-- The vector field of the template-assistance model (System (9) of Lemarre, Pujo-Menjouet and
Sindi, J. Math. Biol. 78 (2019)) at `(V, S, U, P)`:
`(λ - γV - ρVf(S) + ωS, ρVf(S) - (ω + δ)S - τSU + βx₀²U, βP - (μ + 2βx₀)U, τSU - βx₀²U - μP)`,
where `τ, β, μ, x₀` are the single strain's recruitment, breakage, clearance and nucleus-size
parameters. -/
noncomputable def templateField (p : TemplateParams) (f : ℝ → ℝ)
    (z : TemplateState) : TemplateState :=
  let V := z.1
  let S := z.2.1
  let U := z.2.2.1
  let P := z.2.2.2
  (p.lambda - p.gamma * V - p.rho * V * f S + p.omega * S,
    p.rho * V * f S - (p.omega + p.delta) * S - p.tau 0 * S * U +
      p.beta 0 * p.x 0 ^ 2 * U,
    p.beta 0 * P - (p.mu 0 + 2 * p.beta 0 * p.x 0) * U,
    p.tau 0 * S * U - p.beta 0 * p.x 0 ^ 2 * U - p.mu 0 * P)

/-- The disease-free state `(λ / γ, 0, 0, 0)`. -/
noncomputable def templateDiseaseFree (p : TemplateParams) : TemplateState :=
  (p.lambda / p.gamma, 0, 0, 0)

/-- A solution on `I` that stays in the physical state space; derivatives are taken within `I`. -/
def IsPhysicalSolutionOn (p : TemplateParams) (f : ℝ → ℝ)
    (z : ℝ → TemplateState) (I : Set ℝ) : Prop :=
  IsIntegralCurveOn z (fun _ => templateField p f) I ∧
    ∀ t ∈ I, z t ∈ physicalStates p

/-- Lyapunov stability on `X`, including forward existence near `e`. Stability tests every
finite forward solution segment, so it does not disregard solutions with finite lifetimes. -/
def IsTemplateLyapunovStable (p : TemplateParams) (f : ℝ → ℝ)
    (e : TemplateState) : Prop :=
  (∃ r > 0, ∀ z₀ ∈ physicalStates p, dist z₀ e < r →
    ∃ z : ℝ → TemplateState, z 0 = z₀ ∧ IsPhysicalSolutionOn p f z (Set.Ici 0)) ∧
  ∀ ε > 0, ∃ η > 0, ∀ T > 0, ∀ z : ℝ → TemplateState,
    IsPhysicalSolutionOn p f z (Set.Icc 0 T) → dist (z 0) e < η →
      ∀ t ∈ Set.Icc 0 T, dist (z t) e < ε

/-- An equilibrium in `X` that is Lyapunov stable and attracts every sufficiently nearby
physical forward solution. Nearby forward existence is part of Lyapunov stability. -/
def IsTemplateLocallyAsymptoticallyStable (p : TemplateParams) (f : ℝ → ℝ)
    (e : TemplateState) : Prop :=
  e ∈ physicalStates p ∧ templateField p f e = 0 ∧
    IsTemplateLyapunovStable p f e ∧
    ∃ r > 0, ∀ z : ℝ → TemplateState,
      IsPhysicalSolutionOn p f z (Set.Ici 0) → dist (z 0) e < r →
        Tendsto z atTop (𝓝 e)

/-- Arbitrarily close physical initial states have a forward solution segment that leaves
one fixed neighborhood of `e`. This is failure of Lyapunov stability, witnessed in finite time. -/
def IsTemplateUnstable (p : TemplateParams) (f : ℝ → ℝ)
    (e : TemplateState) : Prop :=
  ∃ ε > 0, ∀ η > 0, ∃ T > 0, ∃ z : ℝ → TemplateState,
    IsPhysicalSolutionOn p f z (Set.Icc 0 T) ∧ dist (z 0) e < η ∧ ε ≤ dist (z T) e

private noncomputable def extension (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then f x else derivWithin f (Ici 0) 0 * x

private theorem extension_hasDerivAt (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (h0 : f 0 = 0) (x : ℝ) :
    HasDerivAt (extension f)
      (if 0 ≤ x then derivWithin f (Ici 0) x else derivWithin f (Ici 0) 0) x := by
  have hd (y : ℝ) (hy : 0 ≤ y) := (hf.differentiableOn one_ne_zero y hy).hasDerivWithinAt
  by_cases hx : 0 < x
  · have he : extension f =ᶠ[nhds x] f := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [extension, (show 0 < y from hy).le]
    simpa [hx.le] using (hd x hx.le).hasDerivAt (Ici_mem_nhds hx) |>.congr_of_eventuallyEq he
  · by_cases hx0 : x = 0
    · subst x
      have hr : HasDerivWithinAt (extension f) (derivWithin f (Ici 0) 0) (Ici 0) 0 := by
        apply (hd 0 le_rfl).congr
        · intro y hy
          simp [extension, (show 0 ≤ y from hy)]
        · simp [extension]
      have hl : HasDerivWithinAt (extension f) (derivWithin f (Ici 0) 0) (Iic 0) 0 := by
        have hm : HasDerivAt (fun y : ℝ => derivWithin f (Ici 0) 0 * y)
            (derivWithin f (Ici 0) 0) 0 := by
          simpa using (hasDerivAt_id 0).const_mul (derivWithin f (Ici 0) 0)
        apply hm.hasDerivWithinAt.congr
        · intro y hy
          by_cases hy0 : y = 0
          · simp [hy0, extension, h0]
          · simp [extension, not_le.mpr (lt_of_le_of_ne (show y ≤ 0 from hy) hy0)]
        · simp [extension, h0]
      simpa using hr.union hl
    · have hxneg : x < 0 := lt_of_le_of_ne (not_lt.mp hx) hx0
      have he : extension f =ᶠ[nhds x] fun y => derivWithin f (Ici 0) 0 * y := by
        filter_upwards [Iio_mem_nhds hxneg] with y hy
        simp [extension, not_le.mpr (show y < 0 from hy)]
      simpa [not_le.mpr hxneg] using
        ((hasDerivAt_id x).const_mul (derivWithin f (Ici 0) 0)).congr_of_eventuallyEq he

private theorem extension_contDiff (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (h0 : f 0 = 0) : ContDiff ℝ 1 (extension f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (extension_hasDerivAt f hf h0 x).differentiableAt, ?_⟩
  have hderiv : deriv (extension f) = fun x =>
      if 0 ≤ x then derivWithin f (Ici 0) x else derivWithin f (Ici 0) 0 := by
    funext x
    exact (extension_hasDerivAt f hf h0 x).deriv
  rw [hderiv]
  apply continuous_if
  · intro x hx
    change x ∈ frontier (Ici (0 : ℝ)) at hx
    have hx0 : x = 0 := by simpa only [frontier_Ici, mem_singleton_iff] using hx
    simp [hx0]
  · change ContinuousOn (derivWithin f (Ici 0)) (closure (Ici 0))
    simpa only [isClosed_Ici.closure_eq] using
      hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  · exact continuous_const.continuousOn

private noncomputable def eqPoint (p : TemplateParams) : Fin 4 → ℝ := ![p.lambda / p.gamma, 0, 0, 0]

private noncomputable def field (p : TemplateParams) (f : ℝ → ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p.lambda - p.gamma * z 0 - p.rho * z 0 * f (z 1) + p.omega * z 1,
    p.rho * z 0 * f (z 1) - (p.omega + p.delta) * z 1 - p.tau 0 * z 1 * z 2 +
      p.beta 0 * p.x 0 ^ 2 * z 2,
    p.beta 0 * z 3 - (p.mu 0 + p.beta 0 * p.x 0) * z 2,
    p.tau 0 * z 1 * z 2 - (p.mu 0 + p.beta 0 * p.x 0) * z 3]

private noncomputable def jacobian (p : TemplateParams) (d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-p.gamma, p.omega - p.rho * (p.lambda / p.gamma) * d, 0, 0],
    ![0, p.rho * (p.lambda / p.gamma) * d - (p.omega + p.delta), p.beta 0 * p.x 0 ^ 2, 0],
    ![0, 0, -(p.mu 0 + p.beta 0 * p.x 0), p.beta 0],
    ![0, 0, 0, -(p.mu 0 + p.beta 0 * p.x 0)]]

private theorem field_contDiff (p : TemplateParams) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (field p f) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [field] <;> fun_prop

private theorem jacobian_hurwitz (p : TemplateParams) (d : ℝ)
    (hGamma : 0 < p.gamma) (hRho : 0 < p.rho) (hBeta : 0 < p.beta 0)
    (hMu : 0 < p.mu 0) (hNucleus : 0 < p.x 0)
    (hbelow : p.lambda / p.gamma * d < (p.omega + p.delta) / p.rho) :
    (jacobian p d).IsHurwitz := by
  have ha : p.rho * (p.lambda / p.gamma) * d - (p.omega + p.delta) < 0 := by
    have h := (lt_div_iff₀ hRho).mp hbelow
    nlinarith
  have hk : 0 < p.mu 0 + p.beta 0 * p.x 0 := add_pos hMu (mul_pos hBeta hNucleus)
  have ht : ((jacobian p d).map (algebraMap ℝ ℂ)).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [jacobian, Matrix.map] at *
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_of_isUpperTriangular _ ht, Polynomial.IsRoot] at hμ
  have hroot : ∃ i : Fin 4, μ = ((jacobian p d).map (algebraMap ℝ ℂ)) i i := by
    simpa only [Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hμ
  obtain ⟨i, hi⟩ := hroot
  have hreal := congrArg Complex.re hi
  fin_cases i <;> dsimp [jacobian, Matrix.map] at hreal <;> linarith

private theorem field_hasFDerivAt (p : TemplateParams) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (h0 : f 0 = 0) :
    HasFDerivAt (field p (extension f))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian p (derivWithin f (Ici 0) 0))))
      (eqPoint p) := by
  let e := eqPoint p
  let J := LinearMap.toContinuousLinearMap
    (Matrix.toLin' (jacobian p (derivWithin f (Ici 0) 0)))
  have dv : HasFDerivAt (fun z : Fin 4 → ℝ => z 0) (ContinuousLinearMap.proj 0) e :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  have ds : HasFDerivAt (fun z : Fin 4 → ℝ => z 1) (ContinuousLinearMap.proj 1) e :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
  have du : HasFDerivAt (fun z : Fin 4 → ℝ => z 2) (ContinuousLinearMap.proj 2) e :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).hasFDerivAt
  have dw : HasFDerivAt (fun z : Fin 4 → ℝ => z 3) (ContinuousLinearMap.proj 3) e :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt
  have df := (extension_hasDerivAt f hf h0 (e 1)).hasFDerivAt.comp e ds
  have hJ : J = ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.proj i).comp J) := by
    ext z i
    rfl
  change HasFDerivAt (field p (extension f)) J e
  rw [hJ, hasFDerivAt_pi]
  intro i
  fin_cases i
  · convert (((hasFDerivAt_const p.lambda e).sub (dv.const_mul p.gamma)).sub
      ((dv.const_mul p.rho).mul df)).add (ds.const_mul p.omega) using 1
    · funext z
      dsimp [field]
    · ext z
      change (jacobian p (derivWithin f (Ici 0) 0)).mulVec z 0 = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      dsimp [jacobian, e, eqPoint]
      simp [extension, h0]
      ring
  · convert (((dv.const_mul p.rho).mul df).sub (ds.const_mul (p.omega + p.delta))).sub
      ((ds.const_mul (p.tau 0)).mul du) |>.add (du.const_mul (p.beta 0 * p.x 0 ^ 2)) using 1
    · funext z
      dsimp [field]
    · ext z
      change (jacobian p (derivWithin f (Ici 0) 0)).mulVec z 1 = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      dsimp [jacobian, e, eqPoint]
      simp [extension, h0]
      ring
  · convert (dw.const_mul (p.beta 0)).sub (du.const_mul (p.mu 0 + p.beta 0 * p.x 0)) using 1
    · funext z
      dsimp [field]
    · ext z
      change (jacobian p (derivWithin f (Ici 0) 0)).mulVec z 2 = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      dsimp [jacobian, e, eqPoint]
      simp
      ring
  · convert ((ds.const_mul (p.tau 0)).mul du).sub (dw.const_mul (p.mu 0 + p.beta 0 * p.x 0)) using 1
    · funext z
      dsimp [field]
    · ext z
      change (jacobian p (derivWithin f (Ici 0) 0)).mulVec z 3 = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      dsimp [jacobian, e, eqPoint]
      simp
      ring

private theorem field_nonnegative (p : TemplateParams) (f : ℝ → ℝ) (h0 : f 0 = 0)
    (hLambda : 0 < p.lambda) (hOmega : 0 < p.omega) (hTau : 0 < p.tau 0)
    (hBeta : 0 < p.beta 0) (z : Fin 4 → ℝ) (hz : 0 ≤ z) (i : Fin 4) (hi : z i = 0) :
    0 ≤ field p f z i := by
  fin_cases i
  · change z 0 = 0 at hi
    dsimp [field]
    rw [hi]
    simp only [mul_zero, sub_zero, zero_mul]
    exact add_nonneg hLambda.le (mul_nonneg hOmega.le (hz 1))
  · change z 1 = 0 at hi
    dsimp [field]
    rw [hi, h0]
    simp only [mul_zero, zero_mul, sub_zero, zero_add]
    exact mul_nonneg (mul_nonneg hBeta.le (sq_nonneg _)) (hz 2)
  · change z 2 = 0 at hi
    dsimp [field]
    rw [hi]
    simp only [mul_zero, sub_zero]
    exact mul_nonneg hBeta.le (hz 3)
  · change z 3 = 0 at hi
    dsimp [field]
    rw [hi]
    simp only [mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg hTau.le (hz 1)) (hz 2)

private theorem field_invariant (p : TemplateParams) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (h0 : f 0 = 0)
    (hLambda : 0 < p.lambda) (hOmega : 0 < p.omega) (hTau : 0 < p.tau 0)
    (hBeta : 0 < p.beta 0) {T : ℝ} {z : ℝ → Fin 4 → ℝ}
    (hz : IsIntegralCurveOn z (fun _ => field p f) (Icc 0 T)) (hz0 : 0 ≤ z 0) :
    ∀ t ∈ Icc 0 T, 0 ≤ z t := by
  have hF : LocallyLipschitz (field p f) := by
    simpa using ContDiffOn.locallyLipschitzOn convex_univ (field_contDiff p f hf).contDiffOn
  apply Nagumo.mapsTo_of_mem_posTangentConeAt hF isClosed_Ici ?_ hz hz0
  intro x hx
  change 0 ≤ x at hx
  rw [Nagumo.mem_posTangentConeAt_iff]
  intro ε hε δ hδ
  have hray (i : Fin 4) : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), 0 ≤ x i + r * field p f x i := by
    by_cases hi : x i = 0
    · have hv := field_nonnegative p f h0 hLambda hOmega hTau hBeta x hx i hi
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
      simpa only [hi, zero_add] using mul_nonneg (show 0 < r from hr).le hv
    · have hxpos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hi)
      have hc : ContinuousAt (fun r : ℝ => x i + r * field p f x i) 0 := by fun_prop
      have hpos : ∀ᶠ r : ℝ in nhds 0, 0 < x i + r * field p f x i :=
        hc.eventually (lt_mem_nhds (by simpa using hxpos))
      exact (hpos.filter_mono nhdsWithin_le_nhds).mono fun _ hr => hr.le
  have hsmall : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), r ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨r, hr, hray⟩ := (hsmall.and (eventually_all.2 hray)).exists
  refine ⟨r, hr.1, hr.2, x + r • field p f x, hray, ?_⟩
  simpa only [add_sub_cancel_left, sub_self, norm_zero] using mul_nonneg hε.le hr.1.le

private noncomputable def stateMap (p : TemplateParams) : (Fin 4 → ℝ) →L[ℝ] TemplateState :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z 0, z 1, z 2, z 3 + p.x 0 * z 2)
    map_add' := by
      intro a b
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      change a 3 + b 3 + p.x 0 * (a 2 + b 2) = (a 3 + p.x 0 * a 2) + (b 3 + p.x 0 * b 2)
      ring
    map_smul' := by
      intro c z
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      change c * z 3 + p.x 0 * (c * z 2) = c * (z 3 + p.x 0 * z 2)
      ring }

private noncomputable def coordsMap (p : TemplateParams) : TemplateState →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => ![z.1, z.2.1, z.2.2.1, z.2.2.2 - p.x 0 * z.2.2.1]
    map_add' := by
      intro a b
      ext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · change a.2.2.2 + b.2.2.2 - p.x 0 * (a.2.2.1 + b.2.2.1) =
          (a.2.2.2 - p.x 0 * a.2.2.1) + (b.2.2.2 - p.x 0 * b.2.2.1)
        ring
    map_smul' := by
      intro c z
      ext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · change c * z.2.2.2 - p.x 0 * (c * z.2.2.1) = c * (z.2.2.2 - p.x 0 * z.2.2.1)
        ring }

private theorem stateMap_coordsMap (p : TemplateParams) (z : TemplateState) :
    stateMap p (coordsMap p z) = z := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  change (z.2.2.2 - p.x 0 * z.2.2.1) + p.x 0 * z.2.2.1 = z.2.2.2
  ring

private theorem coordsMap_stateMap (p : TemplateParams) (z : Fin 4 → ℝ) :
    coordsMap p (stateMap p z) = z := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change (z 3 + p.x 0 * z 2) - p.x 0 * z 2 = z 3
    ring

private theorem stateMap_equilibrium (p : TemplateParams) :
    stateMap p (eqPoint p) = templateDiseaseFree p := by
  ext <;> simp [stateMap, eqPoint, templateDiseaseFree]

private theorem stateMap_physical (p : TemplateParams) (z : Fin 4 → ℝ) :
    stateMap p z ∈ physicalStates p ↔ 0 ≤ z := by
  change (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧
    0 ≤ (z 3 + p.x 0 * z 2) - p.x 0 * z 2) ↔ _
  simp only [add_sub_cancel_right]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> assumption
  · intro hz
    exact ⟨hz 0, hz 1, hz 2, hz 3⟩

private theorem coordsMap_field (p : TemplateParams) (f : ℝ → ℝ)
    (z : TemplateState) (hz : z ∈ physicalStates p) :
    coordsMap p (templateField p f z) = field p (extension f) (coordsMap p z) := by
  have hS : 0 ≤ z.2.1 := hz.2.1
  ext i
  have he : extension f z.2.1 = f z.2.1 := by simp [extension, hS]
  fin_cases i
  · dsimp [coordsMap, templateField, field]
    rw [he]
  · dsimp [coordsMap, templateField, field]
    rw [he]
  · dsimp [coordsMap, templateField, field]
    ring
  · dsimp [coordsMap, templateField, field]
    ring

private theorem stateMap_field (p : TemplateParams) (f : ℝ → ℝ)
    (z : Fin 4 → ℝ) (hz : 0 ≤ z) :
    stateMap p (field p (extension f) z) = templateField p f (stateMap p z) := by
  rw [← stateMap_coordsMap p (templateField p f (stateMap p z)),
    coordsMap_field p f _ ((stateMap_physical p z).mpr hz), coordsMap_stateMap]

private theorem coordsMap_solution (p : TemplateParams) (f : ℝ → ℝ)
    (z : ℝ → TemplateState) (I : Set ℝ) (hz : IsPhysicalSolutionOn p f z I) :
    IsIntegralCurveOn (fun t => coordsMap p (z t)) (fun _ => field p (extension f)) I ∧
      ∀ t ∈ I, 0 ≤ coordsMap p (z t) := by
  constructor
  · intro t ht
    simpa only [Function.comp_def, coordsMap_field p f _ (hz.2 t ht)] using
      (coordsMap p).hasFDerivAt.comp_hasDerivWithinAt t (hz.1 t ht)
  · intro t ht
    apply (stateMap_physical p _).mp
    simpa only [stateMap_coordsMap] using hz.2 t ht

private theorem stateMap_solution (p : TemplateParams) (f : ℝ → ℝ)
    (z : ℝ → Fin 4 → ℝ) (I : Set ℝ)
    (hz : IsIntegralCurveOn z (fun _ => field p (extension f)) I)
    (hn : ∀ t ∈ I, 0 ≤ z t) :
    IsPhysicalSolutionOn p f (fun t => stateMap p (z t)) I := by
  constructor
  · intro t ht
    simpa only [Function.comp_def, stateMap_field p f _ (hn t ht)] using
      (stateMap p).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  · exact fun t ht => (stateMap_physical p _).mpr (hn t ht)

private theorem stable_of_below (p : TemplateParams) (f : ℝ → ℝ)
    (hLambda : 0 < p.lambda) (hGamma : 0 < p.gamma) (hRho : 0 < p.rho)
    (hOmega : 0 < p.omega) (hTau : 0 < p.tau 0) (hBeta : 0 < p.beta 0)
    (hMu : 0 < p.mu 0) (hNucleus : 0 < p.x 0)
    (hRegular : ContDiffOn ℝ 1 f (Ici 0)) (hZero : f 0 = 0)
    (he : templateDiseaseFree p ∈ physicalStates p ∧ templateField p f (templateDiseaseFree p) = 0)
    (hbelow : p.lambda / p.gamma * derivWithin f (Ici 0) 0 < (p.omega + p.delta) / p.rho) :
    IsTemplateLocallyAsymptoticallyStable p f (templateDiseaseFree p) := by
  let F := field p (extension f)
  let e := eqPoint p
  have hF : ContDiff ℝ 1 F := field_contDiff p _ (extension_contDiff f hRegular hZero)
  have hFL : LocallyLipschitzOn univ F := ContDiffOn.locallyLipschitzOn convex_univ hF.contDiffOn
  have hcoords : coordsMap p (templateDiseaseFree p) = e := by
    rw [← stateMap_equilibrium, coordsMap_stateMap]
  have hEq : F e = 0 := by
    change field p (extension f) e = 0
    rw [← hcoords, ← coordsMap_field p f _ he.1, he.2, map_zero]
  obtain ⟨δ, C, α, hδ, hC, hα, hAll⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt hEq
      (field_hasFDerivAt p f hRegular hZero)
      (jacobian_hurwitz p _ hGamma hRho hBeta hMu hNucleus hbelow) hF.contDiffAt
  let A := ‖stateMap p‖ + 1
  let B := ‖coordsMap p‖ + 1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hB : 0 < B := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hnorm (y : TemplateState) : ‖coordsMap p y - e‖ ≤ B * dist y (templateDiseaseFree p) := by
    rw [← hcoords, ← map_sub]
    calc
      ‖coordsMap p (y - templateDiseaseFree p)‖ ≤ ‖coordsMap p‖ * ‖y - templateDiseaseFree p‖ :=
        (coordsMap p).le_opNorm _
      _ ≤ B * dist y (templateDiseaseFree p) := by
        rw [dist_eq_norm]
        dsimp [B]
        nlinarith [norm_nonneg (y - templateDiseaseFree p)]
  have hdist (y : Fin 4 → ℝ) : dist (stateMap p y) (templateDiseaseFree p) ≤ A * ‖y - e‖ := by
    rw [← stateMap_equilibrium, dist_eq_norm, ← map_sub]
    calc
      ‖stateMap p (y - e)‖ ≤ ‖stateMap p‖ * ‖y - e‖ := (stateMap p).le_opNorm _
      _ ≤ A * ‖y - e‖ := by dsimp [A]; nlinarith [norm_nonneg (y - e)]
  have hsmall (y : TemplateState) (hy : dist y (templateDiseaseFree p) < δ / B) :
      ‖coordsMap p y - e‖ < δ :=
    (hnorm y).trans_lt (by rwa [lt_div_iff₀ hB, mul_comm] at hy)
  have hinv (x : ℝ → Fin 4 → ℝ) (hx : ∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t)
      (hx0 : 0 ≤ x 0) : ∀ t ≥ 0, 0 ≤ x t := by
    intro t ht
    exact field_invariant p _ (extension_contDiff f hRegular hZero) (by simp [extension, hZero])
      hLambda hOmega hTau hBeta (fun s hs => (hx s hs.1).hasDerivWithinAt) hx0 t ⟨ht, le_rfl⟩
  have segment (T : ℝ) (z : ℝ → TemplateState) (hz : IsPhysicalSolutionOn p f z (Icc 0 T))
      (hz0 : ‖coordsMap p (z 0) - e‖ < δ) :
      ∀ t ∈ Icc 0 T, ‖coordsMap p (z t) - e‖ ≤
        C * Real.exp (-(α * t)) * ‖coordsMap p (z 0) - e‖ := by
    let y := fun t => coordsMap p (z t)
    have hy := (coordsMap_solution p f z _ hz).1
    obtain ⟨x, hx0, hx⟩ := (hAll (y 0) hz0).1
    have hxI : IsIntegralCurveOn x (fun _ => F) (Icc 0 T) :=
      fun s hs => (hx s hs.1).hasDerivWithinAt
    let S := y '' Icc 0 T ∪ x '' Icc 0 T
    have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hy.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hxI.continuousOn)
    obtain ⟨L, hL⟩ := (hFL.mono (subset_univ S)).exists_lipschitzOnWith_of_compact hS
    have right {ξ : ℝ → Fin 4 → ℝ} (hξ : IsIntegralCurveOn ξ (fun _ => F) (Icc 0 T))
        (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt ξ (F (ξ s)) (Ici s) s :=
      (hξ s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
    have hagree : EqOn y x (Icc 0 T) := ODE_solution_unique_of_mem_Icc_right (fun _ _ => hL)
      hy.continuousOn (right hy) (fun _ ht => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht)))
      hxI.continuousOn (right hxI)
      (fun _ ht => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))) hx0.symm
    intro t ht
    rw [show coordsMap p (z t) = x t from hagree ht]
    exact (hAll (y 0) hz0).2 x hx hx0 t ht.1
  refine ⟨he.1, he.2, ⟨?_, ?_⟩, δ / B, div_pos hδ hB, ?_⟩
  · refine ⟨δ / B, div_pos hδ hB, ?_⟩
    intro z0 hz0 hnear
    obtain ⟨x, hx0, hx⟩ := (hAll (coordsMap p z0) (hsmall z0 hnear)).1
    have hpos : 0 ≤ x 0 := by
      rw [hx0]
      apply (stateMap_physical p _).mp
      simpa only [stateMap_coordsMap] using hz0
    exact ⟨fun t => stateMap p (x t), by change stateMap p (x 0) = z0; rw [hx0, stateMap_coordsMap],
      stateMap_solution p f x _ (fun t ht => (hx t ht).hasDerivWithinAt) (hinv x hx hpos)⟩
  · intro ε hε
    refine ⟨min (δ / B) (ε / (A * C * B + 1)), lt_min (div_pos hδ hB) (by positivity), ?_⟩
    intro T _ z hz hz0 t ht
    have hnear := hz0.trans_le (min_le_left _ _)
    have hdec := segment T z hz (hsmall _ hnear) t ht
    have hexp : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hbound : dist (z t) (templateDiseaseFree p) ≤
        A * C * B * dist (z 0) (templateDiseaseFree p) := by
      calc
        dist (z t) (templateDiseaseFree p) =
            dist (stateMap p (coordsMap p (z t))) (templateDiseaseFree p) := by
          rw [stateMap_coordsMap]
        _ ≤ A * ‖coordsMap p (z t) - e‖ := hdist _
        _ ≤ A * (C * Real.exp (-(α * t)) * ‖coordsMap p (z 0) - e‖) :=
          mul_le_mul_of_nonneg_left hdec hA.le
        _ ≤ A * C * B * dist (z 0) (templateDiseaseFree p) := by
          have h1 : C * Real.exp (-(α * t)) * ‖coordsMap p (z 0) - e‖ ≤
              C * ‖coordsMap p (z 0) - e‖ := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp hC.le) (norm_nonneg (coordsMap p (z 0) - e))
          have h2 := mul_le_mul_of_nonneg_left (hnorm (z 0)) (mul_nonneg hA.le hC.le)
          exact (mul_le_mul_of_nonneg_left h1 hA.le).trans (by simpa only [mul_assoc] using h2)
    have hη := hz0.trans_le (min_le_right _ _)
    have hm := (lt_div_iff₀ (show 0 < A * C * B + 1 by positivity)).mp hη
    nlinarith [dist_nonneg (x := z 0) (y := templateDiseaseFree p)]
  · intro z hz hz0
    have hzero : Tendsto
        (fun t : ℝ => A * C * Real.exp (-(α * t)) * B * dist (z 0) (templateDiseaseFree p))
        atTop (nhds 0) := by
      have hexp := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      simpa only [Function.comp_def, id_eq, neg_mul, mul_zero, zero_mul] using
        ((hexp.const_mul (A * C)).mul_const B).mul_const (dist (z 0) (templateDiseaseFree p))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t0, htime⟩ := Metric.tendsto_atTop.mp hzero ε hε
    refine ⟨max t0 0, ?_⟩
    intro t ht
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    have hdec := segment t z ⟨hz.1.mono Icc_subset_Ici_self, fun s hs => hz.2 s hs.1⟩
      (hsmall _ hz0) t ⟨ht0, le_rfl⟩
    have hb := hdist (coordsMap p (z t))
    rw [stateMap_coordsMap] at hb
    have hlt := htime t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hnorm0 := hnorm (z 0)
    have hmul := mul_le_mul_of_nonneg_left hdec hA.le
    have hlast := mul_le_mul_of_nonneg_left hnorm0
      (show 0 ≤ A * C * Real.exp (-(α * t)) by positivity)
    nlinarith

private theorem unstable_of_above (p : TemplateParams) (f : ℝ → ℝ)
    (hLambda : 0 < p.lambda) (hGamma : 0 < p.gamma) (hRho : 0 < p.rho)
    (hOmega : 0 < p.omega) (hTau : 0 < p.tau 0) (hBeta : 0 < p.beta 0)
    (hRegular : ContDiffOn ℝ 1 f (Ici 0)) (hZero : f 0 = 0)
    (habove : (p.omega + p.delta) / p.rho < p.lambda / p.gamma * derivWithin f (Ici 0) 0) :
    IsTemplateUnstable p f (templateDiseaseFree p) := by
  let F := field p (extension f)
  let e := eqPoint p
  let H := fun y : Fin 4 → ℝ => p.rho * y 0 * dslope (extension f) 0 (y 1) -
    (p.omega + p.delta) - p.tau 0 * y 2
  have hd := extension_hasDerivAt f hRegular hZero 0
  have hds : ContinuousAt (fun y : Fin 4 → ℝ => dslope (extension f) 0 (y 1)) e := by
    exact (continuousAt_dslope_same.mpr hd.differentiableAt).comp_of_eq
      (continuous_apply 1).continuousAt (by simp [e, eqPoint])
  have hH : ContinuousAt H e := by
    have hv : ContinuousAt (fun y : Fin 4 → ℝ => y 0) e := (continuous_apply 0).continuousAt
    have hu : ContinuousAt (fun y : Fin 4 → ℝ => y 2) e := (continuous_apply 2).continuousAt
    exact (((hv.const_mul p.rho).mul hds).sub continuousAt_const).sub (hu.const_mul (p.tau 0))
  have hHe : 0 < H e := by
    have ha := (div_lt_iff₀ hRho).mp habove
    have hderiv : deriv (extension f) 0 = derivWithin f (Ici 0) 0 := by simpa using hd.deriv
    simp [H, e, eqPoint, hderiv]
    nlinarith
  let c := H e / 2
  have hc : 0 < c := half_pos hHe
  have hnhds : ∀ᶠ y in nhds e, c < H y := hH.eventually (lt_mem_nhds (half_lt_self hHe))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hF : ContDiff ℝ 1 F := field_contDiff p _ (extension_contDiff f hRegular hZero)
  have hFL : LocallyLipschitz F := by
    simpa only [locallyLipschitzOn_univ] using
      ContDiffOn.locallyLipschitzOn convex_univ hF.contDiffOn
  have hG0 : extension f 0 = 0 := by simp [extension, hZero]
  have growth (y : Fin 4 → ℝ) (hy : 0 ≤ y) (hnear : dist y e < r) : c * y 1 ≤ F y 1 := by
    have hcoef : c < H y := hball hnear
    have hid : y 1 * dslope (extension f) 0 (y 1) = extension f (y 1) := by
      simpa only [sub_zero, smul_eq_mul, hG0] using sub_smul_dslope (extension f) 0 (y 1)
    have hform : F y 1 = H y * y 1 + p.beta 0 * p.x 0 ^ 2 * y 2 := by
      dsimp [F, field, H]
      rw [← hid]
      ring
    rw [hform]
    have hterm := mul_nonneg (mul_nonneg hBeta.le (sq_nonneg (p.x 0))) (hy 2)
    exact (mul_le_mul_of_nonneg_right hcoef.le (hy 1)).trans (le_add_of_nonneg_right hterm)
  let A := ‖stateMap p‖ + 1
  let B := ‖coordsMap p‖ + 1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hB : 0 < B := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hbound (y : Fin 4 → ℝ) : dist y e ≤ B * dist (stateMap p y) (templateDiseaseFree p) := by
    calc
      dist y e = ‖coordsMap p (stateMap p y - stateMap p e)‖ := by
        rw [map_sub, coordsMap_stateMap, coordsMap_stateMap, dist_eq_norm]
      _ ≤ ‖coordsMap p‖ * ‖stateMap p y - stateMap p e‖ := (coordsMap p).le_opNorm _
      _ ≤ B * dist (stateMap p y) (templateDiseaseFree p) := by
        rw [← stateMap_equilibrium, dist_eq_norm]
        dsimp [B]
        nlinarith [norm_nonneg (stateMap p y - stateMap p e)]
  refine ⟨r / B, div_pos hr hB, ?_⟩
  intro η hη
  let s := min (min (η / A) r) 1 / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsη : s < η / A := (half_lt_self (lt_min (lt_min (div_pos hη hA) hr) zero_lt_one)).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have hsr : s < r := (half_lt_self (lt_min (lt_min (div_pos hη hA) hr) zero_lt_one)).trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  let u : Fin 4 → ℝ := ![p.lambda / p.gamma, s, 0, 0]
  have hu : 0 ≤ u := by
    intro i
    fin_cases i
    · exact (div_pos hLambda hGamma).le
    · exact hs.le
    · exact le_rfl
    · exact le_rfl
  have hnormu : ‖u - e‖ ≤ s := by
    apply (pi_norm_le_iff_of_nonneg hs.le).mpr
    intro i
    fin_cases i <;> simp [u, e, eqPoint, Real.norm_eq_abs, abs_of_pos hs, hs.le]
  have hunear : dist u e < r := by rw [dist_eq_norm]; exact hnormu.trans_lt hsr
  have huη : dist (stateMap p u) (templateDiseaseFree p) < η := by
    rw [← stateMap_equilibrium, dist_eq_norm, ← map_sub]
    have h := (stateMap p).le_opNorm (u - e)
    have hm := (lt_div_iff₀ hA).mp hsη
    have hsm := mul_le_mul_of_nonneg_left hnormu (norm_nonneg (stateMap p))
    dsimp [A] at hm
    nlinarith
  obtain ⟨I, x, hx0, _, hI0, hI, hx, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
      (fun q => F q.2) 0 u isOpen_univ trivial (hF.continuous.comp continuous_snd).continuousOn
      (fun q _ => by
        obtain ⟨L, N, hN, hL⟩ := hFL q.2
        exact ⟨L, univ ×ˢ N, prod_mem_nhds univ_mem hN,
          fun t a b ha hb => hL.dist_le_mul a ha.1.2 b hb.1.2⟩)
  have hseg (T : ℝ) (hT : T ∈ I) : IsIntegralCurveOn x (fun _ => F) (Icc 0 T) :=
    fun t ht => (hx t (hI 0 hI0 T hT ht)).2.hasDerivWithinAt
  have hpos (T : ℝ) (hT : T ∈ I) : ∀ t ∈ Icc 0 T, 0 ≤ x t :=
    field_invariant p _ (extension_contDiff f hRegular hZero) hG0 hLambda hOmega hTau hBeta
      (hseg T hT) (by rw [hx0]; exact hu)
  by_cases hstay : ∀ t ∈ I, 0 ≤ t → dist (x t) e < r
  · have hglobal : Ici 0 ⊆ I := by
      intro b hb
      by_contra hbI
      obtain ⟨⟨d, hd, hquit⟩, _⟩ := hexit (Icc 0 b ×ˢ Metric.closedBall e r)
        (isCompact_Icc.prod (isCompact_closedBall e r)) (subset_univ _)
      have hm : max d 0 ∈ I := by
        rcases max_cases d 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · exact hd
        · exact hI0
      have hmb : max d 0 ≤ b := le_of_not_gt fun h => hbI (hI 0 hI0 _ hm ⟨hb, h.le⟩)
      exact hquit _ hm (le_max_left _ _)
        ⟨⟨le_max_right _ _, hmb⟩, (hstay _ hm (le_max_right _ _)).le⟩
    have hdx : ∀ t, 0 ≤ t → HasDerivAt (fun t => x t 1) (F (x t) 1) t := by
      intro t ht
      exact (hasDerivAt_pi.mp (hx t (hglobal ht)).2) 1
    have hxS : 0 < x 0 1 := by rw [hx0]; exact hs
    have hlower (t : ℝ) (ht : 0 ≤ t) : x 0 1 * Real.exp (c * t) ≤ x t 1 :=
      MathlibExt.Analysis.ODE.mul_exp_le_of_hasDerivAt hdx hxS
        (fun a ha _ => growth (x a) (hpos a (hglobal ha) a ⟨ha, le_rfl⟩)
          (hstay a (hglobal ha) ha)) ht
    have hupper (t : ℝ) (ht : 0 ≤ t) : x t 1 < r := by
      have hcoord : |x t 1| ≤ ‖x t - e‖ := by
        simpa [e, eqPoint, Real.norm_eq_abs] using norm_le_pi_norm (x t - e) 1
      have hnear := hstay t (hglobal ht) ht
      rw [dist_eq_norm] at hnear
      exact ((le_abs_self _).trans hcoord).trans_lt hnear
    have hlim : Tendsto (fun t : ℝ => Real.exp (c * t) * x 0 1) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).atTop_mul_const hxS
    obtain ⟨t, ht, hgt⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hlim (eventually_gt_atTop r))).exists
    have hgt : r < Real.exp (c * t) * x 0 1 := hgt
    exact False.elim (by nlinarith [hlower t ht, hupper t ht])
  · push Not at hstay
    obtain ⟨T, hTI, hT0, hescape⟩ := hstay
    have hT : 0 < T := lt_of_le_of_ne hT0 (fun h => by
      subst T
      rw [hx0] at hescape
      exact hescape.not_gt hunear)
    refine ⟨T, hT, fun t => stateMap p (x t),
      stateMap_solution p f x _ (hseg T hTI) (hpos T hTI), ?_, ?_⟩
    · change dist (stateMap p (x 0)) (templateDiseaseFree p) < η
      rwa [hx0]
    · change r / B ≤ dist (stateMap p (x T)) (templateDiseaseFree p)
      apply (div_le_iff₀ hB).mpr
      nlinarith [hbound (x T)]

/-- **Local stability of the disease-free state under nonlinear subunit templating.**
For positive parameters and a nonnegative `C¹` templating function on `[0, ∞)` vanishing at
zero, `(λ / γ, 0, 0, 0)` is an equilibrium. It is locally asymptotically stable when
`(λ / γ) f'(0) < (ω + δ) / ρ`, and unstable under the reverse strict inequality.
If `f'(0) = 0`, it is Lyapunov stable for every positive parameter choice.

Stability is relative to `X = {V, S, U, P - x₀ U ≥ 0}`. The derivative at zero is the right
boundary derivative `derivWithin f (Set.Ici 0) 0`; no regularity at negative subunit
concentrations is imposed. Index `0` selects the prerequisite's single strain. No conclusion
is asserted at equality. Nearby forward existence is included in the stability predicates.

Source: P. Lemarre, L. Pujo-Menjouet and S. S. Sindi, "Generalizing a mathematical model of
prion aggregation allows strain coexistence and co-stability by including a novel misfolded
species", Journal of Mathematical Biology 78 (2019), 465–495, Section 3, System (9),
Proposition 1. https://doi.org/10.1007/s00285-018-1280-4 -/
public theorem diseaseFree_local_stability (p : TemplateParams) (f : ℝ → ℝ)
    (hLambda : 0 < p.lambda) (hGamma : 0 < p.gamma)
    (hRho : 0 < p.rho) (hOmega : 0 < p.omega) (hDelta : 0 < p.delta)
    (hTau : 0 < p.tau 0) (hBeta : 0 < p.beta 0)
    (hMu : 0 < p.mu 0) (hNucleus : 0 < p.x 0)
    (hRegular : ContDiffOn ℝ 1 f (Set.Ici 0))
    (hNonnegative : ∀ S ∈ Set.Ici (0 : ℝ), 0 ≤ f S) (hZero : f 0 = 0) :
    (templateDiseaseFree p ∈ physicalStates p ∧
      templateField p f (templateDiseaseFree p) = 0) ∧
    (p.lambda / p.gamma * derivWithin f (Set.Ici 0) 0 < (p.omega + p.delta) / p.rho →
      IsTemplateLocallyAsymptoticallyStable p f (templateDiseaseFree p)) ∧
    ((p.omega + p.delta) / p.rho < p.lambda / p.gamma * derivWithin f (Set.Ici 0) 0 →
      IsTemplateUnstable p f (templateDiseaseFree p)) ∧
    (derivWithin f (Set.Ici 0) 0 = 0 →
      IsTemplateLyapunovStable p f (templateDiseaseFree p)) := by
  have he : templateDiseaseFree p ∈ physicalStates p ∧
      templateField p f (templateDiseaseFree p) = 0 := by
    constructor
    · exact ⟨div_nonneg hLambda.le hGamma.le,
        by simpa only [hZero, templateDiseaseFree] using
          hNonnegative 0 (show 0 ∈ Set.Ici (0 : ℝ) from le_rfl),
        le_rfl, by simp [templateDiseaseFree]⟩
    · have hcancel : p.gamma * (p.lambda / p.gamma) = p.lambda := by
        rw [mul_comm, div_mul_cancel₀ _ hGamma.ne']
      simp [templateField, templateDiseaseFree, hZero, hcancel]
  have hstable : p.lambda / p.gamma * derivWithin f (Set.Ici 0) 0 <
      (p.omega + p.delta) / p.rho →
      IsTemplateLocallyAsymptoticallyStable p f (templateDiseaseFree p) := by
    intro hbelow
    exact stable_of_below p f hLambda hGamma hRho hOmega hTau hBeta hMu hNucleus
      hRegular hZero he hbelow
  refine ⟨he, hstable, ?_, ?_⟩
  · intro habove
    exact unstable_of_above p f hLambda hGamma hRho hOmega hTau hBeta hRegular hZero habove
  · intro hd
    have hthreshold : p.lambda / p.gamma * derivWithin f (Set.Ici 0) 0 <
        (p.omega + p.delta) / p.rho := by
      rw [hd, mul_zero]
      exact div_pos (add_pos hOmega hDelta) hRho
    exact (hstable hthreshold).2.2.1

end WantedExt.Biology.NonlinearSubunitTemplatingWanted
