/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Infinitesimal homeostasis on an equilibrium branch

The input is coordinate zero and the output is the last coordinate. Differentiating the
local equilibrium equation gives a linear system. Its output coordinate is a signed minor
of the state Jacobian times the direct input sensitivity, divided by the full determinant.
Keeping both numerator factors matters at an exceptional value of the input parameter.
-/

@[expose] public section

open Matrix Filter Topology
open scoped ContDiff

namespace InputOutputNetwork

/-- The homeostasis matrix of a state Jacobian in input–regulators–output order deletes its
input row and its output column; this also works when there are no regulatory nodes.

Sources: Lin, Antoneli and Wang, *Automated Classification of Homeostasis Structure in
Input-Output Networks*, §2.1, equation (2.4), doi:10.1007/s11538-026-01679-3. -/
def homeostasisMatrix {n : ℕ} {R : Type*} (J : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := J.submatrix Fin.succ Fin.castSucc

/-- For a differential `D` in parameter–state coordinates, the state Jacobian is the matrix
in the coordinate bases of the restriction `v ↦ D (0, v)`.

Sources: Lin, Antoneli and Wang, §2.1, equation (2.4). -/
noncomputable def stateJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : (ℝ × (ι → ℝ)) →L[ℝ] (ι → ℝ)) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (D.comp (.inr ℝ ℝ (ι → ℝ))).toLinearMap

private theorem output_cofactor {n : ℕ} {J : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    {v : Fin (n + 2) → ℝ} {b : ℝ} (h : J *ᵥ v = -Pi.single 0 b) :
    J.det * v (Fin.last (n + 1)) = (-1 : ℝ) ^ n * b * (homeostasisMatrix J).det := by
  have e := congrFun (congrArg (J.adjugate.mulVec) h) (Fin.last (n + 1))
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_neg, mulVec_single] at e
  change J.det * _ = -(J.adjugate (Fin.last (n + 1)) 0 * b) at e
  rw [e, adjugate_fin_succ_eq_det_submatrix]
  simp [homeostasisMatrix, pow_succ, mul_comm, mul_left_comm]

/-- On a differentiable equilibrium branch with nonsingular state Jacobian `J`, if the
parameter differential is supported in the input equation with value `b`, the derivative
of the output is `(-1)^n b det H / det J`, for `n` regulatory nodes. No nonvanishing
assumption on `b` is needed for the derivative itself.

Sources: Lin, Antoneli and Wang, §2.1, Definition 2.2 and Lemma 2.3, equation (2.5).
The sign is evaluated here for the coordinate order in equation (2.4). -/
theorem output_hasDerivAt {n : ℕ} {F : ℝ × (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
    {X : ℝ → Fin (n + 2) → ℝ} {t b : ℝ} {D : (ℝ × (Fin (n + 2) → ℝ)) →L[ℝ] _}
    (hF : HasFDerivAt F D (t, X t)) (hX : DifferentiableAt ℝ X t)
    (heq : ∀ᶠ s in 𝓝 t, F (s, X s) = 0) (hin : D (1, 0) = Pi.single 0 b)
    (hJ : (stateJacobian D).det ≠ 0) :
    HasDerivAt (fun s ↦ X s (Fin.last (n + 1)))
      ((-1 : ℝ) ^ n * b * (homeostasisMatrix (stateJacobian D)).det / (stateJacobian D).det) t := by
  have hcomp := hF.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hX.hasDerivAt)
  have hzero : HasDerivAt (fun s ↦ F (s, X s)) 0 t :=
    (hasDerivAt_const t 0).congr_of_eventuallyEq heq
  have h := hcomp.unique hzero
  change D (1, deriv X t) = 0 at h
  rw [show ((1, deriv X t) : ℝ × _) = (0, deriv X t) + (1, 0) by simp, map_add, hin] at h
  have hlin : (stateJacobian D) *ᵥ deriv X t = -Pi.single 0 b := by
    simpa [stateJacobian, LinearMap.toMatrix'_mulVec] using eq_neg_of_add_eq_zero_left h
  have hv := output_cofactor hlin
  have hout := hasDerivAt_pi.mp hX.hasDerivAt (Fin.last (n + 1))
  convert hout using 1
  exact ((eq_div_iff hJ).2 (by simpa [mul_comm] using hv)).symm

/-- **Infinitesimal homeostasis criterion.** At a regular point of a differentiable
equilibrium branch, with direct parameter derivative `b` in the input equation only,
the output derivative vanishes exactly when `b = 0` or the homeostasis determinant vanishes.
In particular, at a point where `b ≠ 0` only the determinant can vanish.

Sources: Lin, Antoneli and Wang, §2.1, Definition 2.2 and Lemma 2.3, equations (2.5)–(2.6).
The disjunction retains the exceptional case `b = 0` in (2.5). -/
theorem infinitesimalHomeostasis_iff {n : ℕ}
    {F : ℝ × (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ} {X : ℝ → Fin (n + 2) → ℝ} {t b : ℝ}
    {D : (ℝ × (Fin (n + 2) → ℝ)) →L[ℝ] _} (hF : HasFDerivAt F D (t, X t))
    (hX : DifferentiableAt ℝ X t) (heq : ∀ᶠ s in 𝓝 t, F (s, X s) = 0)
    (hin : D (1, 0) = Pi.single 0 b) (hJ : (stateJacobian D).det ≠ 0) :
    deriv (fun s ↦ X s (Fin.last (n + 1))) t = 0 ↔
      b = 0 ∨ (homeostasisMatrix (stateJacobian D)).det = 0 := by
  rw [(output_hasDerivAt hF hX heq hin hJ).deriv]
  simp [hJ]

/-- A linearly asymptotically stable real state Jacobian is nonsingular: zero cannot be
one of its complex eigenvalues.

Sources: Wang, Huang, Antoneli and Golubitsky, §1.3, proof of Lemma 1.5; this is the
spectral implication used there. -/
theorem det_ne_zero_of_linearStability {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix ι ι ℝ} (hJ : J.IsHurwitz) : J.det ≠ 0 := by
  intro h
  have hz : (0 : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff]
    have hmap : ((algebraMap ℝ ℂ).mapMatrix J).det = 0 := by rw [← RingHom.map_det, h, map_zero]
    simpa [Matrix.isUnit_iff_isUnit_det] using hmap
  simpa using hJ 0 hz

/-- **Determinant criterion at an active input.** On a differentiable equilibrium branch
whose state Jacobian is linearly stable, suppose the only direct parameter dependence is
in the input coordinate and its partial derivative `b` is nonzero at the specified point.
The output has zero derivative there if and only if the input-row/output-column minor vanishes.

Sources: Wang, Huang, Antoneli and Golubitsky, §1.2 equation (1.3) and §1.3 Lemma 1.5;
Lin, Antoneli and Wang, §2.1, Lemma 2.3. -/
theorem infinitesimalHomeostasis_iff_det {n : ℕ}
    {F : ℝ × (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ} {X : ℝ → Fin (n + 2) → ℝ} {t b : ℝ}
    {D : (ℝ × (Fin (n + 2) → ℝ)) →L[ℝ] _} (hF : HasFDerivAt F D (t, X t))
    (hX : DifferentiableAt ℝ X t) (heq : ∀ᶠ s in 𝓝 t, F (s, X s) = 0)
    (hin : D (1, 0) = Pi.single 0 b) (hb : b ≠ 0) (hJ : (stateJacobian D).IsHurwitz) :
    deriv (fun s ↦ X s (Fin.last (n + 1))) t = 0 ↔
      (homeostasisMatrix (stateJacobian D)).det = 0 := by
  simpa only [hb, false_or] using
    infinitesimalHomeostasis_iff hF hX heq hin (det_ne_zero_of_linearStability hJ)

/-- At an equilibrium of a smooth parameterized field with linearly stable state Jacobian
there is a locally unique equilibrium branch through the point, smooth at the parameter;
its state Jacobians remain linearly stable nearby. The field takes the parameter first.

Sources: Lin, Antoneli and Wang, §2.1, paragraph preceding Definition 2.2 (implicit
function theorem). -/
private theorem localEquilibriumAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ × (ι → ℝ) → ι → ℝ} {t : ℝ} {x : ι → ℝ}
    (hF : ContDiffAt ℝ ∞ F (t, x)) (hz : F (t, x) = 0)
    (hJ : (stateJacobian (fderiv ℝ F (t, x))).IsHurwitz) :
    ∃ X : ℝ → ι → ℝ, X t = x ∧ ContDiffAt ℝ ∞ X t ∧
      (∀ᶠ s in 𝓝 t, F (s, X s) = 0) ∧ (∀ᶠ p in 𝓝 (t, x), F p = 0 ↔ X p.1 = p.2) ∧
      ∀ᶠ s in 𝓝 t, (stateJacobian (fderiv ℝ F (s, X s))).IsHurwitz := by
  let L := (fderiv ℝ F (t, x)).comp (.inr ℝ ℝ (ι → ℝ))
  let J := stateJacobian (fderiv ℝ F (t, x))
  have hu : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).mpr
    (isUnit_iff_ne_zero.mpr (det_ne_zero_of_linearStability hJ))
  have he (v : ι → ℝ) : J *ᵥ v = L v := LinearMap.toMatrix'_mulVec _ _
  have hi : Function.Injective L := fun a b hab ↦
    (Matrix.mulVec_injective_iff_isUnit.mpr hu) (by simpa only [he] using hab)
  have hs : Function.Surjective L := by
    intro b
    obtain ⟨a, ha⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu) b
    exact ⟨a, (he a).symm.trans ha⟩
  have hD : L.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), rfl⟩
  let X := hF.implicitFunction (by simp) hD
  have hXt : X t = x := hF.implicitFunction_apply_self _ _
  have hCX : ContDiffAt ℝ ∞ X t := hF.contDiffAt_implicitFunction _ _
  refine ⟨X, hXt, hCX, ?_, ?_, ?_⟩
  · simpa only [hz] using hF.eventually_apply_implicitFunction (by simp) hD
  · simpa only [hz] using hF.eventually_apply_eq_iff_implicitFunction (by simp) hD
  · let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
    let M (s : ℝ) := (stateJacobian (fderiv ℝ F (s, X s))).map (algebraMap ℝ ℂ)
    have hcontD : ContinuousAt (fun s ↦ fderiv ℝ F (s, X s)) t := by
      apply ContinuousAt.comp (g := fderiv ℝ F) (f := fun s ↦ (s, X s))
      · simpa only [hXt] using hF.continuousAt_fderiv (by simp)
      · exact continuousAt_id.prodMk hCX.continuousAt
    have hM : ContinuousAt M t := by
      apply continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
      change ContinuousAt (fun s ↦ ((fderiv ℝ F (s, X s) (0, Pi.single j 1) i : ℝ) : ℂ)) t
      exact Complex.continuous_ofReal.continuousAt.comp
        ((continuous_apply i).continuousAt.comp (hcontD.clm_apply continuousAt_const))
    have hstable : spectrum ℂ (M t) ⊆ {z : ℂ | z.re < 0} := by
      intro z hz'
      apply hJ z
      simpa only [M, hXt] using hz'
    have hev := (upperHemicontinuous_spectrum ℂ (Matrix ι ι ℂ)).forall_isOpen (M t)
      {z : ℂ | z.re < 0} (isOpen_lt Complex.continuous_re continuous_const) hstable
    exact hM.tendsto.eventually hev

/-- A smooth parameterized vector field through a linearly stable equilibrium admits a
locally unique smooth branch: at all inputs in a neighborhood, the branch is smooth,
the field vanishes, and the state Jacobian remains Hurwitz.

Sources: Lin, Antoneli and Wang, §2.1, paragraph preceding Definition 2.2; Wang, Huang,
Antoneli and Golubitsky, §1.2, equations (1.4)–(1.5). -/
theorem exists_localEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ × (ι → ℝ) → ι → ℝ} {t : ℝ} {x : ι → ℝ} (hF : ContDiff ℝ ∞ F) (hz : F (t, x) = 0)
    (hJ : (stateJacobian (fderiv ℝ F (t, x))).IsHurwitz) :
    ∃ X : ℝ → ι → ℝ, X t = x ∧ (∀ᶠ p in 𝓝 (t, x), F p = 0 ↔ X p.1 = p.2) ∧
      ∀ᶠ s in 𝓝 t, F (s, X s) = 0 ∧ ContDiffAt ℝ ∞ X s ∧
        (stateJacobian (fderiv ℝ F (s, X s))).IsHurwitz := by
  obtain ⟨X, hx, hcx, heq, hchart, hs⟩ := localEquilibriumAt hF.contDiffAt hz hJ
  refine ⟨X, hx, hchart, ?_⟩
  have hnear : ∀ᶠ s in 𝓝 t, ∀ᶠ p in 𝓝 (s, X s), F p = 0 ↔ X p.1 = p.2 := by
    have hchart₀ : ∀ᶠ p in 𝓝 (t, X t), ∀ᶠ q in 𝓝 p, F q = 0 ↔ X q.1 = q.2 := by
      simpa only [hx, eventually_eventually_nhds] using hchart
    exact (continuousAt_id.prodMk hcx.continuousAt).tendsto.eventually hchart₀
  filter_upwards [heq, hnear, hs] with s hz' hnear' hs'
  refine ⟨hz', ?_, hs'⟩
  obtain ⟨Y, hy, hcy, heqy, -, -⟩ := localEquilibriumAt hF.contDiffAt hz' hs'
  apply hcy.congr_of_eventuallyEq
  have hg : ∀ᶠ r in 𝓝 s, F (r, Y r) = 0 ↔ X r = Y r := by
    have hchart₁ : ∀ᶠ p in 𝓝 (s, Y s), F p = 0 ↔ X p.1 = p.2 := by
      simpa only [hy] using hnear'
    exact (continuousAt_id.prodMk hcy.continuousAt).tendsto.eventually hchart₁
  filter_upwards [hg, heqy] with r hr he using hr.mp he

/-- On a connected open set of scalar inputs, a differentiable output has zero derivative
throughout (perfect homeostasis) if and only if it is constant there, including the empty set.

Sources: Lin, Antoneli and Wang, §2.1, Definition 2.2. -/
theorem perfectHomeostasis_iff_constant {y : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hc : IsPreconnected s) (hy : DifferentiableOn ℝ y s) :
    (∀ t ∈ s, deriv y t = 0) ↔ ∃ c, ∀ t ∈ s, y t = c := by
  refine ⟨fun h ↦ hs.exists_is_const_of_deriv_eq_zero hc hy h, ?_⟩
  rintro ⟨c, h⟩ t ht
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t c).congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds ht] with a ha using h a ha

end InputOutputNetwork
