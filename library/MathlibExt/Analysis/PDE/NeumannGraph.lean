/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannDensity
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The graph of the weak gradient and Neumann resolvents

Work in the Hilbert sum of the value and gradient spaces. Weighting the gradient
by the square root of the step size realizes a Neumann solve by orthogonal projection.
Compactly supported smooth tests in the ambient space give elements of the graph
without imposing zero trace on the boundary.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {n : ℕ} {U W : Set (E n)} {φ : E n → ℝ}

/-- The real L² space for Lebesgue measure restricted to `U`. -/
public abbrev ScalarL2 (U : Set (E n)) := Lp ℝ 2 (volume.restrict U)

/-- The Hilbert sum of one copy of L² on `U` per spatial direction. -/
public abbrev Grad (U : Set (E n)) := PiLp 2 (fun _ : Fin n => ScalarL2 U)

/-- The L² restriction of a smooth compactly supported test to `U`. -/
public def test (U : Set (E n)) (h : IsTestFunctionOn W φ) : ScalarL2 U :=
  (h.1.continuous.memLp_of_hasCompactSupport h.2.1).toLp φ

private theorem partial_mem (U : Set (E n)) (h : IsTestFunctionOn W φ) (i : Fin n) :
    MemLp (partialDeriv i φ) 2 (volume.restrict U) :=
  ((h.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).memLp_of_hasCompactSupport
    ((h.2.1.fderiv ℝ).comp_left
      (g := fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl)

/-- The tuple of L² restrictions to `U` of the partial derivatives of a smooth test. -/
public def testGrad (U : Set (E n)) (h : IsTestFunctionOn W φ) : Grad U :=
  WithLp.toLp 2 fun i => (partial_mem U h i).toLp (partialDeriv i φ)

/-- The inner product of two real L² classes as an integral of any representatives,
by `MeasureTheory.L2.inner_def`. -/
public theorem pairing {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : Lp ℝ 2 μ}
    {f g : α → ℝ} (ha : ⇑a =ᵐ[μ] f) (hb : ⇑b =ᵐ[μ] g) :
    ⟪a, b⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x hx hy
  simp [hx, hy, mul_comm]

/-- A restricted test agrees almost everywhere on `U` with its defining function
by `MemLp.coeFn_toLp`. -/
public theorem test_ae (U : Set (E n)) (h : IsTestFunctionOn W φ) :
    ⇑(test U h) =ᵐ[volume.restrict U] φ :=
  (h.1.continuous.memLp_of_hasCompactSupport h.2.1).coeFn_toLp

/-- Each component of the restricted test gradient agrees almost everywhere on `U`
with the corresponding derivative by `MemLp.coeFn_toLp`. -/
public theorem testGrad_ae (U : Set (E n)) (h : IsTestFunctionOn W φ) (i : Fin n) :
    ⇑(testGrad U h i) =ᵐ[volume.restrict U] partialDeriv i φ :=
  (partial_mem U h i).coeFn_toLp

/-- Weak spatial gradient of an L² class, tested against interior test functions. -/
@[expose] public def HasGradient (u : ScalarL2 U) (g : Grad U) : Prop :=
  ∀ (i : Fin n) (ψ : E n → ℝ) (h : IsTestFunctionOn U ψ),
    ⟪u, testGrad U h i⟫ = -⟪g i, test U h⟫

/-- The Hilbert space test identity is precisely the weak partial derivative identity
in each coordinate, for any representatives of the value and gradient. -/
public theorem hasGradient_iff {u : ScalarL2 U} {g : Grad U} {f : E n → ℝ}
    {G : Fin n → E n → ℝ} (hu : ⇑u =ᵐ[volume.restrict U] f)
    (hg : ∀ i, ⇑(g i) =ᵐ[volume.restrict U] G i) :
    HasGradient u g ↔ ∀ i, IsWeakPartialDerivOn U i f (G i) := by
  simp only [HasGradient, IsWeakPartialDerivOn, fun i ψ h => pairing hu (testGrad_ae U
    (φ := ψ) (W := U) h i), fun i ψ h => pairing (hg i) (test_ae U (φ := ψ) (W := U) h)]

/-- Restricting a smooth compactly supported function and its gradient gives a weak
gradient pair on `U`, even when the support of the function meets the boundary. -/
public theorem hasGradient_test (U : Set (E n)) (h : IsTestFunctionOn W φ) :
    HasGradient (test U h) (testGrad U h) := by
  rw [hasGradient_iff (test_ae U h) (testGrad_ae U h)]
  intro i ψ hψ
  have h₁ : (∫ x in U, φ x * partialDeriv i ψ x) = ∫ x, φ x * partialDeriv i ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [partialDeriv, fderiv_of_notMem_tsupport ℝ (fun a => hx (hψ.2.2 a))]
  have h₂ : (∫ x in U, partialDeriv i φ x * ψ x) = ∫ x, partialDeriv i φ x * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [show ψ x = 0 from image_eq_zero_of_notMem_tsupport (fun a => hx (hψ.2.2 a)), mul_zero]
  rw [h₁, h₂]
  have hp := (h.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
  have hq := (hψ.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hp.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((h.1.continuous.mul hq).integrable_of_hasCompactSupport h.2.1.mul_right)
    ((h.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport h.2.1.mul_right)
    (fun x _ => (h.1.differentiable (by simp)) x)
    (fun x _ => (hψ.1.differentiable (by simp)) x)

/-- On a smooth bounded domain, every weak gradient pair is the simultaneous L² limit
of smooth tests and their gradients by `IsSmoothBoundedDomain.exists_smooth_approximation`. -/
public theorem HasGradient.approx {u : ScalarL2 U} {g : Grad U} (h : HasGradient u g)
    (hU : IsSmoothBoundedDomain U) :
    ∃ (f : ℕ → E n → ℝ) (hf : ∀ k, IsTestFunctionOn univ (f k)),
      Tendsto (fun k => test U (hf k)) atTop (𝓝 u) ∧
        Tendsto (fun k => testGrad U (hf k)) atTop (𝓝 g) := by
  have hw := (hasGradient_iff (u := u) (g := g) (G := fun i => ⇑(g i))
    EventuallyEq.rfl (fun _ => EventuallyEq.rfl)).mp h
  obtain ⟨f, hf, hu, hg⟩ := hU.exists_smooth_approximation (Lp.memLp u)
    (fun i => ⟨Lp.memLp (g i), hw i⟩)
  refine ⟨f, hf, ?_, ?_⟩
  · simpa only [Lp.toLp_coeFn] using! (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f
      (fun k => (hf k).1.continuous.memLp_of_hasCompactSupport (hf k).2.1) _ (Lp.memLp u)).mpr hu
  · have hd (i : Fin n) : Tendsto (fun k => testGrad U (hf k) i) atTop (𝓝 (g i)) := by
      simpa only [Lp.toLp_coeFn] using! (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
        (fun k => partial_mem U (hf k) i) _ (Lp.memLp (g i))).mpr (hg i)
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hd)

private abbrev Pair (U : Set (E n)) := WithLp 2 (ScalarL2 U × Grad U)

private def graph (U : Set (E n)) (a : ℝ) : Submodule ℝ (Pair U) where
  carrier := {p | HasGradient p.fst (a • p.snd)}
  zero_mem' := by intro i ψ h; simp
  add_mem' := by
    intro p q hp hq i ψ h
    change ⟪p.fst + q.fst, _⟫ = -⟪(a • (p.snd + q.snd)) i, _⟫
    rw [inner_add_left, hp i ψ h, hq i ψ h, smul_add, PiLp.add_apply, inner_add_left, neg_add]
  smul_mem' := by
    intro c p hp i ψ h
    change ⟪c • p.fst, _⟫ = -⟪(a • c • p.snd) i, _⟫
    rw [smul_comm a c, PiLp.smul_apply, real_inner_smul_left, hp i ψ h,
      real_inner_smul_left, mul_neg]

private theorem graph_closed (U : Set (E n)) (a : ℝ) :
    IsClosed (graph U a : Set (Pair U)) := by
  change IsClosed {p : Pair U | ∀ (i : Fin n) (ψ : E n → ℝ) (h : IsTestFunctionOn U ψ),
    ⟪p.fst, testGrad U h i⟫ = -⟪(a • p.snd) i, test U h⟫}
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun ψ => isClosed_iInter fun h =>
    isClosed_eq (by fun_prop) (by fun_prop)

/-- For any set and positive step `s`, every L² datum `f` admits an L² solution `u`
with L² weak gradient `g` to the Neumann resolvent equation. The variational identity
holds for all L² functions with L² weak gradient. -/
public theorem exists_resolvent (U : Set (E n)) {s : ℝ} (hs : 0 < s) (f : ScalarL2 U) :
    ∃ (u : ScalarL2 U) (g : Grad U), HasGradient u g ∧ ∀ (v : ScalarL2 U) (d : Grad U),
      HasGradient v d → ⟪u, v⟫ + s * ⟪g, d⟫ = ⟪f, v⟫ := by
  let a := Real.sqrt s
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  let K := graph U a⁻¹
  let : CompleteSpace K := (graph_closed U a⁻¹).completeSpace_coe
  let F : Pair U := WithLp.toLp 2 (f, 0)
  let p := K.starProjection F
  refine ⟨p.fst, a⁻¹ • p.snd, K.starProjection_apply_mem F, ?_⟩
  intro v d hv
  let q : Pair U := WithLp.toLp 2 (v, a • d)
  have hq : q ∈ K := by
    change HasGradient v (a⁻¹ • a • d)
    rwa [inv_smul_smul₀ ha]
  have h := (K.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal F) q hq
  rw [inner_sub_left, sub_eq_zero, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
  change ⟪f, v⟫ + ⟪(0 : Grad U), a • d⟫ = ⟪p.fst, v⟫ + ⟪p.snd, a • d⟫ at h
  rw [inner_zero_left, add_zero, real_inner_smul_right] at h
  rw [h, real_inner_smul_left, ← mul_assoc, show s * a⁻¹ = a by
    rw [← div_eq_mul_inv, div_eq_iff ha, ← sq, Real.sq_sqrt hs.le]]

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
