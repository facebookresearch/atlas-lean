/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Wang transform

Let $\Phi$ be the standard normal distribution function. For a random variable with
distribution function $F$ and a parameter $\lambda \in \mathbb R$, the market price of risk,
the Wang transform is the distribution function

$F^*(x) = \Phi(\Phi^{-1}(F(x)) + \lambda)$,

with the conventions $\Phi^{-1}(0) = -\infty$, $\Phi^{-1}(1) = +\infty$,
$\Phi(-\infty) = 0$ and $\Phi(+\infty) = 1$, so that $F^*(x) = 0$ where $F(x) = 0$
and $F^*(x) = 1$ where $F(x) = 1$; and, for a discount factor $D$ (the time-zero
price of a unit payable at horizon $T$), the risk-adjusted value of an asset with
distribution $F$ at horizon $T$ is $D$ times the mean under $F^*$, when that mean
is finite. For a liability with loss variable $X$ and survival function
$S(x) = 1 - F(x)$ the transform is applied in the form
$S^*(x) = \Phi(\Phi^{-1}(S(x)) + \lambda)$.

Sources:
- S. S. Wang, "A universal framework for pricing financial and insurance risks",
  _ASTIN Bulletin_ 32(2):213–234, 2002, https://doi.org/10.2143/AST.32.2.1027,
  equations (1)–(2). On printed p. 216 the author attributes the transform to his
  earlier paper, S. S. Wang, _Journal of Risk and Insurance_ 67(1):15–36, 2000.
-/
module

public import MathlibExt.Probability.BerryEsseenModel
public import MathlibExt.Probability.HellySelection
import Mathlib.Topology.Order.MonotoneContinuity
import MathlibExt.Probability.Distributions.GaussianCdf

public section

namespace MathlibExt.Economics.WangTransformWanted

section Distortion

open ProbabilityTheory Set

-- The standard normal distribution function is strictly increasing.
private theorem strictMono_normalCDF : StrictMono BerryEsseenModel.normalCDF :=
  fun _ _ h => strictMono_cdf_gaussianReal 0 one_ne_zero h

-- The standard normal distribution function takes its values in `(0, 1)`.
private theorem normalCDF_mem_Ioo (y : ℝ) : BerryEsseenModel.normalCDF y ∈ Ioo (0 : ℝ) 1 :=
  ⟨(cdf_nonneg _ (y - 1)).trans_lt (strictMono_normalCDF (sub_one_lt y)),
    (strictMono_normalCDF (lt_add_one y)).trans_le (cdf_le_one _ (y + 1))⟩

-- On `(0, 1)`, the standard normal quantile is a right inverse of the distribution function.
private theorem normalCDF_cdfQuantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    BerryEsseenModel.normalCDF (cdfQuantile (gaussianReal 0 1) u) = u :=
  cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero) hu

-- The standard normal quantile is a left inverse of the distribution function.
private theorem cdfQuantile_normalCDF (y : ℝ) :
    cdfQuantile (gaussianReal 0 1) (BerryEsseenModel.normalCDF y) = y :=
  cdfQuantile_cdf_of_strictMono _ (strictMono_cdf_gaussianReal 0 one_ne_zero) y

-- The distortion `u ↦ Φ(Φ⁻¹(u) + λ)` on `(0, 1)`, extended by the identity outside `(0, 1)`.
private noncomputable def distortion (lam u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then BerryEsseenModel.normalCDF (cdfQuantile (gaussianReal 0 1) u + lam)
  else u

private theorem distortion_of_not_mem {lam u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) :
    distortion lam u = u := by
  simp [distortion, hu]

private theorem distortion_zero (lam : ℝ) : distortion lam 0 = 0 :=
  distortion_of_not_mem fun h => lt_irrefl _ h.1

private theorem distortion_one (lam : ℝ) : distortion lam 1 = 1 :=
  distortion_of_not_mem fun h => lt_irrefl _ h.2

private theorem distortion_normalCDF (lam y : ℝ) :
    distortion lam (BerryEsseenModel.normalCDF y) = BerryEsseenModel.normalCDF (y + lam) := by
  simp [distortion, normalCDF_mem_Ioo y, cdfQuantile_normalCDF y]

private theorem monotone_distortion (lam : ℝ) : Monotone (distortion lam) := by
  intro u v huv
  by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;> by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · simp only [distortion, hu, hv, ite_true]
    exact strictMono_normalCDF.monotone
      (by linarith [cdfQuantile_monoOn (gaussianReal 0 1) hu hv huv])
  · have hv1 : 1 ≤ v := by
      by_contra h
      exact hv ⟨hu.1.trans_le huv, lt_of_not_ge h⟩
    rw [distortion_of_not_mem hv]
    simp only [distortion, hu, ite_true]
    exact (normalCDF_mem_Ioo _).2.le.trans hv1
  · have hu0 : u ≤ 0 := by
      by_contra h
      exact hu ⟨lt_of_not_ge h, huv.trans_lt hv.2⟩
    rw [distortion_of_not_mem hu]
    simp only [distortion, hv, ite_true]
    exact hu0.trans (normalCDF_mem_Ioo _).1.le
  · rw [distortion_of_not_mem hu, distortion_of_not_mem hv]
    exact huv

-- The distortion with parameter `λ` undoes the one with parameter `-λ`.
private theorem distortion_distortion_neg (lam u : ℝ) :
    distortion lam (distortion (-lam) u) = u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · have h : distortion (-lam) u =
        BerryEsseenModel.normalCDF (cdfQuantile (gaussianReal 0 1) u + -lam) := by
      simp [distortion, hu]
    rw [h, distortion_normalCDF, neg_add_cancel_right, normalCDF_cdfQuantile hu]
  · rw [distortion_of_not_mem hu, distortion_of_not_mem hu]

private theorem continuous_distortion (lam : ℝ) : Continuous (distortion lam) :=
  (monotone_distortion lam).continuous_of_surjective
    fun u => ⟨distortion (-lam) u, distortion_distortion_neg lam u⟩

-- The Wang transform `x ↦ Φ(Φ⁻¹(F x) + λ)` of a Stieltjes function `F`, with values in `[0, 1]`.
private noncomputable def wangCDF (F : StieltjesFunction ℝ) (lam : ℝ) : StieltjesFunction ℝ where
  toFun x := distortion lam (F x)
  mono' := (monotone_distortion lam).comp F.mono
  right_continuous' x :=
    (continuous_distortion lam).continuousAt.comp_continuousWithinAt (F.right_continuous x)

private theorem coe_wangCDF (F : StieltjesFunction ℝ) (lam : ℝ) :
    ⇑(wangCDF F lam) = distortion lam ∘ F :=
  rfl

end Distortion

/-- **Wang transform of a distribution function, its liability survival form, and the
risk-adjusted asset value.** Let $\Phi$ be the standard normal distribution function
(`BerryEsseenModel.normalCDF`). For a distribution function $F$ and a market price of
risk $\lambda \in \mathbb{R}$, the Wang transform is the distribution function $F^*$ with
$F^*(x) = \Phi(\Phi^{-1}(F(x)) + \lambda)$, where the normal quantile $\Phi^{-1}$ carries
the conventions $\Phi^{-1}(0) = -\infty$, $\Phi^{-1}(1) = +\infty$, $\Phi(-\infty) = 0$
and $\Phi(+\infty) = 1$, so that $F^*(x) = 0$ where $F(x) = 0$ and $F^*(x) = 1$ where
$F(x) = 1$. In Lean, $\Phi^{-1}$ is captured by its graph: $F^*(x) = \Phi(y + \lambda)$
whenever $\Phi(y) = F(x)$ for a real $y$; since $\Phi$ takes values in $(0, 1)$ on
$\mathbb{R}$, this is vacuous at the boundaries, where the explicit $0$/$1$ clauses apply.
For a liability with loss variable $X$ and survival function $S(x) = 1 - F(x)$, the
transform is $S^*(x) = \Phi(\Phi^{-1}(S(x)) + \lambda)$ with the same conventions, so
$S^*(x) = 0$ where $S(x) = 0$ and $S^*(x) = 1$ where $S(x) = 1$. The declaration returns
the triple $(F^*, S^*, v)$, with $F$ the law of the asset value, resp. of $X$. The third
component $v$ is the risk-adjusted value at horizon $T$: for a discount factor $D$, the
time-zero price of a unit payable at horizon $T$, when the mean under $F^*$ is finite
(the identity is integrable for $F^*$'s measure), $v(D) = D$ times the mean under $F^*$.
The source (printed p. 216) says only that the mean under $F^*$ "can be further discounted
to time zero, using the risk-free interest rate"; the declaration stays neutral to the
compounding rule by taking the discount factor as a binder.

Source: S. S. Wang, "A universal framework for pricing financial and insurance risks",
_ASTIN Bulletin_ 32(2):213–234, 2002, https://doi.org/10.2143/AST.32.2.1027,
equations (1)–(2). On printed p. 216 the author attributes the transform to his earlier
paper, S. S. Wang, _Journal of Risk and Insurance_ 67(1):15–36, 2000. -/
noncomputable def wangTransform (F : StieltjesFunction ℝ)
    (hF : ProbabilityTheory.IsDistributionFunction F) (lam : ℝ) :
    { p : StieltjesFunction ℝ × (ℝ → ℝ) × (ℝ → ℝ) //
      ProbabilityTheory.IsDistributionFunction p.1 ∧
      (∀ x : ℝ, F x = 0 → p.1 x = 0) ∧
      (∀ x : ℝ, F x = 1 → p.1 x = 1) ∧
      (∀ x y : ℝ, BerryEsseenModel.normalCDF y = F x →
        p.1 x = BerryEsseenModel.normalCDF (y + lam)) ∧
      (∀ x : ℝ, 1 - F x = 0 → p.2.1 x = 0) ∧
      (∀ x : ℝ, 1 - F x = 1 → p.2.1 x = 1) ∧
      (∀ x y : ℝ, BerryEsseenModel.normalCDF y = 1 - F x →
        p.2.1 x = BerryEsseenModel.normalCDF (y + lam)) ∧
      (∀ D : ℝ, MeasureTheory.Integrable (fun x => x) p.1.measure →
        p.2.2 D = D *
          MeasureTheory.integral p.1.measure (fun x => x)) } :=
  ⟨(wangCDF F lam, fun x => distortion lam (1 - F x),
      fun D => D * MeasureTheory.integral (wangCDF F lam).measure (fun x => x)),
    ⟨⟨by
          rw [coe_wangCDF, ← distortion_zero lam]
          exact ((continuous_distortion lam).tendsto 0).comp hF.tendsto_atBot,
        by
          rw [coe_wangCDF, ← distortion_one lam]
          exact ((continuous_distortion lam).tendsto 1).comp hF.tendsto_atTop⟩,
      fun x hx => by
        change distortion lam (F x) = 0
        rw [hx, distortion_zero],
      fun x hx => by
        change distortion lam (F x) = 1
        rw [hx, distortion_one],
      fun x y hy => by
        change distortion lam (F x) = _
        rw [← hy, distortion_normalCDF],
      fun x hx => by
        change distortion lam (1 - F x) = 0
        rw [hx, distortion_zero],
      fun x hx => by
        change distortion lam (1 - F x) = 1
        rw [hx, distortion_one],
      fun x y hy => by
        change distortion lam (1 - F x) = _
        rw [← hy, distortion_normalCDF],
      fun _ _ => rfl⟩⟩

end MathlibExt.Economics.WangTransformWanted
