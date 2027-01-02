/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import MathlibExt.Analysis.Calculus.DotProductGradient
public import MathlibExt.Analysis.Calculus.Hessian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.Calculus.HadamardLemma

/-!
# Strict monotonicity of the gradient

Let $\Omega \subseteq \mathbb{R}^n$ be open and convex, and let $f : \mathbb{R}^n \to \mathbb{R}$ be
$C^2$ on $\Omega$ with Hessian matrix $H_f(z)$ satisfying $v \cdot (H_f(z)v) > 0$ for every
$z \in \Omega$ and every nonzero $v \in \mathbb{R}^n$. Then its gradient is strictly monotone on
$\Omega$: $(\nabla f(x) - \nabla f(y)) \cdot (x - y) > 0$ for all distinct $x, y \in \Omega$.

## Main results

* `MathlibExt.Analysis.Convex.gradient_sub_dotProduct_sub_pos_of_hessianMatrix_pos`: the strict
  monotonicity of the gradient.
-/

open scoped Matrix
open Filter Topology

namespace MathlibExt.Analysis.Convex

-- A bilinear form on `ℝⁿ` evaluated on the diagonal, expanded in the standard basis.
private theorem clm_apply_self_eq_sum {n : ℕ}
    (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    B v v = ∑ i, ∑ j, v i * B (Pi.single i 1) (Pi.single j 1) * v j := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

-- At a point of an open set on which `f` is C², the Hessian entries are the second Fréchet
-- derivatives: a smooth bump function cuts `f` off to a globally C² function equal to `f` near the
-- point, to which `MetaMathlibExt.hessianMatrix_eq_fderiv_fderiv` applies.
private theorem hessianMatrix_eq_fderiv_fderiv_of_mem {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (ho : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {z : Fin n → ℝ} (hz : z ∈ Ω)
    (i j : Fin n) :
    MetaMathlibExt.hessianMatrix f z i j =
      fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single j 1) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho z hz
  let χ : ContDiffBump z := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set g : (Fin n → ℝ) → ℝ := fun w => χ w * f w with hg
  -- `g` is C² everywhere: like `f` on `Ω`, and zero near every point outside `Ω`.
  have hgC : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ Ω
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (ho.mem_nhds hw))
    · have hwt : w ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun hw' => hw (hball (Metric.closedBall_subset_ball
          (show ε / 2 < ε by linarith) hw'))
      have h0 : g =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hwt] with u hu
        simp [hg, image_eq_zero_of_notMem_tsupport hu]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  -- `g = f` on the ball of radius `ε / 4` around `z`.
  have hgf : ∀ u ∈ Metric.ball z (ε / 4), g u = f u := fun u hu => by
    simp [hg, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)]
  have hgf' : g =ᶠ[𝓝 z] f :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity)) hgf
  -- Hence the Hessian entries of `g` and `f` at `z` agree.
  have hH : MetaMathlibExt.hessianMatrix g z i j = MetaMathlibExt.hessianMatrix f z i j := by
    simp only [MetaMathlibExt.hessianMatrix_apply]
    apply Filter.EventuallyEq.deriv_eq
    have hs : ∀ᶠ s in 𝓝 (0 : ℝ), z + s • (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈
        Metric.ball z (ε / 4) := by
      have hc : Continuous fun s : ℝ => z + s • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by fun_prop
      refine hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
      rw [zero_smul, add_zero]
      exact Metric.mem_ball_self (by linarith)
    filter_upwards [hs] with s hs
    apply Filter.EventuallyEq.deriv_eq
    have hc : Continuous fun t : ℝ =>
        z + s • (Pi.single i (1 : ℝ) : Fin n → ℝ) + t • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
      fun_prop
    have h0 : z + s • (Pi.single i (1 : ℝ) : Fin n → ℝ) +
        (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin n → ℝ) ∈ Metric.ball z (ε / 4) := by
      rw [zero_smul, add_zero]
      exact hs
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0)] with t ht
    exact hgf _ ht
  rw [← hH, MetaMathlibExt.hessianMatrix_eq_fderiv_fderiv g hgC z i j, hgf'.fderiv.fderiv_eq]

/-- **Strict monotonicity of the gradient.** Let $\Omega \subseteq \mathbb{R}^n$ be open and
convex, and let $f : \mathbb{R}^n \to \mathbb{R}$ be $C^2$ on $\Omega$. Suppose its Hessian
matrix $H_f(z)$ satisfies $v \cdot (H_f(z)v) > 0$ for every $z \in \Omega$ and every nonzero
$v \in \mathbb{R}^n$. Write $\nabla f(z)$ for the vector representing $Df(z)$ under the Euclidean
dot product, with coordinates $Df(z)[e_i]$ in the standard basis. Hunter and Nachtergaele state
that for any distinct $x,y \in \Omega$,

$$
(\nabla f(x) - \nabla f(y)) \cdot (x-y) > 0.
$$

There are no such pairs when $n = 0$ or $\Omega$ is empty.

Source: John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific, 2001 (§13.8, Hessian hypothesis
and (13.73), p. 417; segment identities and strict inequality in the proof of Lemma 13.41,
p. 418) (not read; unverified). -/
public theorem gradient_sub_dotProduct_sub_pos_of_hessianMatrix_pos {n : ℕ}
    {Ω : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hf : ContDiffOn ℝ 2 f Ω)
    (hpos : ∀ z ∈ Ω, ∀ v : Fin n → ℝ, v ≠ 0 →
      0 < v ⬝ᵥ (MetaMathlibExt.hessianMatrix f z *ᵥ v))
    {x y : Fin n → ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (hxy : x ≠ y) :
    let g (z : Fin n → ℝ) (i : Fin n) := fderiv ℝ f z (Pi.single i 1)
    0 < Real.dotL (x - y) (g x - g y) := by
  intro g
  set h : Fin n → ℝ := x - y with hh
  have hh0 : h ≠ 0 := sub_ne_zero.2 hxy
  -- The dot product with `h` of the gradient at `z` is `Df(z) h`.
  have hdot : ∀ z, g z ⬝ᵥ h = fderiv ℝ f z h := by
    intro z
    classical
    conv_rhs => rw [pi_eq_sum_univ' h]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, g]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Real.dotL_apply, sub_dotProduct, hdot, hdot]
  -- Hadamard's lemma for `φ = Df(·) h` on the segment from `y` to `x`.
  set φ : (Fin n → ℝ) → ℝ := fun z => fderiv ℝ f z h with hφ
  have hφC : ContDiffOn ℝ 1 φ Ω :=
    (hf.fderiv_of_isOpen ho (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hHad := hc.eq_add_segmentAverageFDeriv_apply_sub ho hφC hy hx
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, y + t • h ∈ Ω := fun t ht =>
    hc.add_smul_sub_mem hy hx (by rwa [Set.uIcc_of_le zero_le_one] at ht)
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ φ (y + t • h)) (Set.uIcc 0 1) :=
    (hφC.continuousOn_fderiv_of_isOpen ho le_rfl).comp (by fun_prop) hseg
  -- The averaged derivative along the segment is positive.
  have hpos' : 0 < segmentAverageFDeriv φ y x h := by
    rw [segmentAverageFDeriv, ContinuousLinearMap.intervalIntegral_apply hcont.intervalIntegrable]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((ContinuousLinearMap.apply ℝ ℝ h).continuous.comp_continuousOn hcont).intervalIntegrable
      (fun t ht => ?_) zero_lt_one
    have hp : y + t • h ∈ Ω := hseg t (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.Ioo_subset_Icc_self ht)
    have hD : DifferentiableAt ℝ (fderiv ℝ f) (y + t • h) :=
      ((hf.contDiffAt (ho.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)
    -- The derivative of `φ` along `h` is the second derivative of `f` on the diagonal, which is
    -- the Hessian quadratic form.
    have hφD : fderiv ℝ φ (y + t • h) =
        (ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ f) (y + t • h)) :=
      ((ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp _ hD.hasFDerivAt).fderiv
    rw [hφD]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply]
    rw [clm_apply_self_eq_sum]
    convert hpos _ hp h hh0 using 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum,
      hessianMatrix_eq_fderiv_fderiv_of_mem ho hf hp]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change 0 < φ x - φ y
  rw [hHad, ← hh]
  linarith

end MathlibExt.Analysis.Convex
