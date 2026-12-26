/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.AffineSobolev
public import MathlibExt.Analysis.Numerical.ShapeRegularGeometry

/-!
# Shape regularity and reference-element scaling

The forward estimate follows from the weak chain rule on a compact set. Applying the same
estimate to the inverse affine map gives the reverse inequality with the same constant.
The inscribed balls provide both geometric estimates independently of the Sobolev order.
The statement retains the positive-inradius assumptions of the reference result. Lean
already guarantees them by `Simplex.inradius_pos` for nonzero dimension.
-/

@[expose] public section

namespace MathlibExt.Analysis.ShapeRegularAffineScalingWanted

open Affine
open TestFunction (affineHomeomorph)
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (MemSobolevOn)

private lemma compact_simplexSet {d : ℕ} (S : Simplex ℝ (E d) d) :
    IsCompact (simplexSet S) :=
  (Set.finite_range S.points).isCompact_convexHull ℝ

/-- **Shape-regular triangulations and affine reference-element Sobolev scaling.** Let `d ≥ 1`
(`[NeZero d]`) and write `simplexSet S = convexHull ℝ (Set.range S.points)` for the filled simplex,
`Metric.diam` for its diameter, and `S.inradius` (Mathlib's insphere radius) for the inradius
(radius of the largest inscribed ball). Let `F x = e x + b` with `e : (E d) ≃L[ℝ] (E d)` and
`b : E d` map a reference `d`-simplex `S_hat` in `E d` with `0 < S_hat.inradius` bijectively onto a
`d`-simplex `S` with `0 < S.inradius` (`Set.BijOn`), so `e` is `B_T`, `e.symm` is `B_T⁻¹`,
`‖e.toContinuousLinearMap‖` and `‖e.symm.toContinuousLinearMap‖` are the spectral norms `‖B_T‖₂`
and `‖B_T⁻¹‖₂`, and `|LinearMap.det (e.toLinearEquiv.toLinearMap)|` is `|det B_T|`. For `m : ℕ`
(`m ≥ 0`), `1 ≤ p : ℝ≥0∞` (`p ≤ ∞` automatic), and `v ∈ W^{m,p}(S)` (`MemSobolevOn`), with
`v̂ x = v (e x + b)` (`v ∘ F_T`) and exact-order seminorm
`sobolevSeminorm m p U v = ∑_{|α| = m} ‖D^α v‖_{L^p(U)}` (`weakDerivNorm` over the
`multiIndices` of exact order `m`): then `v̂ ∈ W^{m,p}(S_hat)`, and with a constant `C = C(m, d)`
(`∃ C` before `S_hat`, `p`, `S`, `e`, `b`, `v`, so depending only on `m` and `d`)
`|v|_{W^{m,p}(S)} ≤ C ‖B_T⁻¹‖₂^m |det B_T|^{1/p} |v̂|_{W^{m,p}(S_hat)}` and symmetrically
`|v̂|_{W^{m,p}(S_hat)} ≤ C ‖B_T‖₂^m |det B_T|^{-1/p} |v|_{W^{m,p}(S)}`, where `|det|^{1/p}` is
`(ENNReal.ofReal |det|) ^ ((p.toReal)⁻¹ : ℝ)` (so `1` for `p = ∞`) and `|det|^{-1/p}` uses the
negated exponent. Moreover `‖B_T‖₂ ≤ h_T / (2 hat_ρ)` and `‖B_T⁻¹‖₂ ≤ hat_h / (2 ρ_T)` (Ciarlet
writes `h_T / hat_ρ_C` with the inscribed-ball diameter `hat_ρ_C = 2 hat_ρ`). A family `𝒯` of
triangulations (a set of sets of simplices, the `{𝒯_h}`) is shape regular (`IsShapeRegular 𝒯 σ`)
if `0 < σ` and `h_T / ρ_T ≤ σ` for every `T` (with `0 < inradius`, so the quotient is
meaningful); on such a family, with a constant `Cref = C(S_hat)` (`∀ S_hat` before `∃ Cref`),
`‖B_T‖₂ ‖B_T⁻¹‖₂ ≤ Cref σ`. `Simplex` (affinely independent vertices) encodes nondegeneracy.

Sources: P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM Classics, 2002,
Chapter 3, Theorems 3.1.2 and 3.1.3, pp. 117–120, https://doi.org/10.1137/1.9780898719208;
S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
Springer, 2008, Chapter 4, Section 4.4, pp. 105–110,
https://doi.org/10.1007/978-0-387-75934-0. -/
theorem shape_regular_affine_scaling {d : ℕ} [NeZero d] :
    (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S_hat : Simplex ℝ (E d) d) (_h_hat_pos : 0 < S_hat.inradius)
        (p : ℝ≥0∞) (_hp : (1 : ℝ≥0∞) ≤ p)
        (S : Simplex ℝ (E d) d) (_hS : 0 < S.inradius)
        (e : (E d) ≃L[ℝ] (E d)) (b : E d)
        (_hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S))
        (v : E d → ℝ) (_hv : MemSobolevOn m p (simplexSet S) v),
        MemSobolevOn m p (simplexSet S_hat) (fun x => v (e x + b))
        ∧ sobolevSeminorm m p (simplexSet S) v ≤
          (ENNReal.ofReal C) * ((ENNReal.ofReal ‖e.symm.toContinuousLinearMap‖) ^ m) *
          ((ENNReal.ofReal |LinearMap.det (e.toLinearEquiv.toLinearMap)|) ^
            ((p.toReal)⁻¹ : ℝ)) *
          sobolevSeminorm m p (simplexSet S_hat) (fun x => v (e x + b))
        ∧ sobolevSeminorm m p (simplexSet S_hat) (fun x => v (e x + b)) ≤
          (ENNReal.ofReal C) * ((ENNReal.ofReal ‖e.toContinuousLinearMap‖) ^ m) *
          ((ENNReal.ofReal |LinearMap.det (e.toLinearEquiv.toLinearMap)|) ^
            (-((p.toReal)⁻¹) : ℝ)) *
          sobolevSeminorm m p (simplexSet S) v)
    ∧ (∀ (S_hat : Simplex ℝ (E d) d) (_h_hat_pos : 0 < S_hat.inradius)
        (S : Simplex ℝ (E d) d) (_hS : 0 < S.inradius)
        (e : (E d) ≃L[ℝ] (E d)) (b : E d)
        (_hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S)),
        ‖e.toContinuousLinearMap‖ ≤
          Metric.diam (simplexSet S) / (2 * S_hat.inradius)
        ∧ ‖e.symm.toContinuousLinearMap‖ ≤
          Metric.diam (simplexSet S_hat) / (2 * S.inradius))
    ∧ (∀ (S_hat : Simplex ℝ (E d) d) (_h_hat_pos : 0 < S_hat.inradius),
        ∃ Cref : ℝ, 0 ≤ Cref ∧
        ∀ (𝒯 : Set (Set (Simplex ℝ (E d) d))) (σ : ℝ)
          (_hreg : IsShapeRegular 𝒯 σ)
          (𝒯_h : Set (Simplex ℝ (E d) d)) (_hmem : 𝒯_h ∈ 𝒯)
          (S : Simplex ℝ (E d) d) (_hS : S ∈ 𝒯_h)
          (e : (E d) ≃L[ℝ] (E d)) (b : E d)
          (_hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S)),
          ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤ Cref * σ) := by
  refine ⟨?_, fun R _ S _ e b h => affine_simplex_bounds R S e b h,
    fun R _ => affine_simplex_condition R⟩
  intro m
  refine ⟨scalingConstant d m, scalingConstant_nonneg d m, ?_⟩
  intro R _ p hp S _ e b h v hv
  have hR := compact_simplexSet R
  have hS := compact_simplexSet S
  have hF : Set.BijOn (affineHomeomorph e b) (simplexSet R) (simplexSet S) := h
  have hG : Set.BijOn (affineHomeomorph e.symm (-e.symm b)) (simplexSet S) (simplexSet R) := by
    refine Set.BijOn.symm ?_ hF
    constructor
    · intro y _
      change e (e.symm y + -e.symm b) + b = y
      simp
    · intro x _
      change e.symm (e x + b) + -e.symm b = x
      simp
  have hu := memSobolevOn_affine hR hS hp hF hv
  refine ⟨hu, ?_, ?_⟩
  · have hrev := sobolevSeminorm_affine hS hR hp hG hu.1 m
    have hcomp : (v ∘ affineHomeomorph e b) ∘ affineHomeomorph e.symm (-e.symm b) = v := by
      funext y
      change v (e (e.symm y + -e.symm b) + b) = v y
      simp
    rw [hcomp, volumeFactor_symm] at hrev
    exact hrev
  · have hfwd := sobolevSeminorm_affine hR hS hp hF hv.1 m
    rw [volumeFactor, ENNReal.inv_rpow, ← ENNReal.rpow_neg] at hfwd
    exact hfwd

end MathlibExt.Analysis.ShapeRegularAffineScalingWanted
