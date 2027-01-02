/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.BergmanMinimalModel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import MathlibExt.Analysis.ODE.Duhamel
import MathlibExt.Analysis.ODE.LinearFirstOrder
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positivity and integrating-factor solution of the Bergman minimal model

`bergmanMinimalModel_explicit_solution`: for a continuous plasma insulin input that stays at or
above baseline and positive parameters, the Bergman minimal model
`WantedExt.Biology.BergmanMinimalModelWanted.bergmanMinimalModel` has the explicit solution given
by variation of constants for the insulin action `X` and by an integrating factor for the glucose
`G`. It is continuously differentiable on `[0, ∞)`, every continuously differentiable solution of
the model agrees with it on `[0, ∞)`, `X` is nonnegative, and `G` stays positive and below the
decaying envelope `G_b + (G₀ - G_b)₊ e^{-p₁ t} ≤ max(G₀, G_b)`.
-/

-- The insulin-action part comes from `MathlibExt.Analysis.ODE.DuhamelWanted.
-- duhamel_variation_of_constants` applied to the insulin input extended continuously to negative
-- times, uniqueness on `[0, ∞)` from `Real.existsUnique_linear_ode`, and the envelope from an
-- integrating factor.

public section

namespace Domains.Biology.Physiology.BergmanMinimalModelSolution

open Set
open WantedExt.Biology.BergmanMinimalModelWanted (bergmanMinimalModel MinimalModel)
open MathlibExt.Analysis.ODE.DuhamelWanted (duhamel_variation_of_constants)

/-- **Positivity and integrating-factor solution of the Bergman minimal model.** Consider the
Bergman minimal model with $p_1, p_2, p_3, G_b, G_0 > 0$, $I_b \ge 0$ and a plasma insulin input
$I$ continuous on $[0, \infty)$ with $I(t) \ge I_b$ for all $t \ge 0$. Put

$$X(t) = p_3 \int_0^t e^{-p_2 (t - s)} \bigl(I(s) - I_b\bigr)\,ds, \qquad
\Lambda(t) = p_1 t + \int_0^t X(u)\,du,$$

$$G(t) = e^{-\Lambda(t)} \Bigl(G_0 + p_1 G_b \int_0^t e^{\Lambda(s)}\,ds\Bigr).$$

Then $(G, X)$ is a solution of the model, continuously differentiable on $[0, \infty)$, and every
continuously differentiable solution of the model agrees with it on $[0, \infty)$. For all
$t \ge 0$, $X(t) \ge 0$ and

$$0 < G(t) \le G_b + (G_0 - G_b)_+ \, e^{-p_1 t} \le \max(G_0, G_b).$$

The page restricts uniqueness to continuously differentiable solutions; the proof does not use
that restriction.

Source: as stated on the repository page `graph/roadmap/Biology/physiology/endocrine-feedback/`
`bergman-minimal-glucose-insulin-model/`
`bergman-minimal-model-positivity-and-integrating-factor.md`, which credits [A. De Gaetano and
O. Arino, *Mathematical modelling of the intravenous glucose tolerance test* (Section 2
(well-posedness and positivity of the Bergman glucose disappearance
submodel))][degaetano2000mathematical] (not read; unverified) and [R. N. Bergman, Y. Z. Ider,
C. R. Bowden and C. Cobelli, *Quantitative estimation of insulin
sensitivity*][bergman1979quantitative] (not read; unverified). -/
theorem bergmanMinimalModel_explicit_solution (G_b I_b G_0 p₁ p₂ p₃ : ℝ) (I : ℝ → ℝ)
    (hG_b : 0 < G_b) (hI_b : 0 ≤ I_b) (hG_0 : 0 < G_0) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp₃ : 0 < p₃) (hI : ContinuousOn I (Ici 0)) (hII : ∀ t, 0 ≤ t → I_b ≤ I t) :
    let M := bergmanMinimalModel G_b I_b G_0 p₁ p₂ p₃ I hG_b hI_b hG_0 hp₁ hp₂ hp₃ hI
    let X : ℝ → ℝ := fun t => p₃ * ∫ s in (0 : ℝ)..t, Real.exp (-p₂ * (t - s)) * (I s - I_b)
    let Λ : ℝ → ℝ := fun t => p₁ * t + ∫ u in (0 : ℝ)..t, X u
    let G : ℝ → ℝ := fun t =>
      Real.exp (-Λ t) * (G_0 + p₁ * G_b * ∫ s in (0 : ℝ)..t, Real.exp (Λ s))
    (M.isSolution G X ∧ ContDiffOn ℝ 1 G (Ici 0) ∧ ContDiffOn ℝ 1 X (Ici 0) ∧
        ∀ G' X' : ℝ → ℝ, M.isSolution G' X' → ContDiffOn ℝ 1 G' (Ici 0) →
          ContDiffOn ℝ 1 X' (Ici 0) → ∀ t, 0 ≤ t → G' t = G t ∧ X' t = X t) ∧
      ∀ t, 0 ≤ t → 0 ≤ X t ∧ 0 < G t ∧
        G t ≤ G_b + max (G_0 - G_b) 0 * Real.exp (-p₁ * t) ∧
        G_b + max (G_0 - G_b) 0 * Real.exp (-p₁ * t) ≤ max G_0 G_b := by
  intro M X Λ G
  -- The insulin input extended continuously to negative times.
  set J : ℝ → ℝ := fun t => I (max t 0) with hJdef
  have hJ : Continuous J :=
    hI.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hJI : ∀ t, 0 ≤ t → J t = I t := fun t ht => by simp only [J, max_eq_left ht]
  -- Duhamel's formula for the insulin-action equation with the extended input.
  set A : ℝ →L[ℝ] ℝ := (-p₂) • ContinuousLinearMap.id ℝ ℝ with hAdef
  have hb : Continuous fun t => p₃ * (J t - I_b) := continuous_const.mul (hJ.sub continuous_const)
  obtain ⟨x, hx0, hxf, hxd, -⟩ :=
    duhamel_variation_of_constants A (fun t => p₃ * (J t - I_b)) 0 0 hb
  have hexp : ∀ r y : ℝ, (NormedSpace.exp (r • A)) y = Real.exp (-p₂ * r) * y := by
    intro r y
    have hr : r • A = algebraMap ℝ (ℝ →L[ℝ] ℝ) (-p₂ * r) := by
      ext
      simp [A, Algebra.algebraMap_eq_smul_one]
      ring
    rw [hr, ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ]
    simp [Algebra.algebraMap_eq_smul_one]
  have hxe : ∀ t, x t = p₃ * ∫ s in (0 : ℝ)..t, Real.exp (-p₂ * (t - s)) * (J s - I_b) := by
    intro t
    rw [hxf t, hexp, mul_zero, zero_add, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hexp]
    ring
  have hxX : ∀ t, 0 ≤ t → x t = X t := by
    intro t ht
    rw [hxe t]
    simp only [X]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [hJI s hs.1]
  have hxd' : ∀ t, HasDerivAt x (-p₂ * x t + p₃ * (J t - I_b)) t := fun t =>
    (hxd t).congr_deriv (by simp [A])
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hxd' t).continuousAt
  -- The integrating factor and the glucose solution, built from `x`.
  set L : ℝ → ℝ := fun t => p₁ * t + ∫ u in (0 : ℝ)..t, x u with hLdef
  have hLd : ∀ t, HasDerivAt L (p₁ + x t) t := fun t =>
    (((hasDerivAt_id t).const_mul p₁).add
      (hxc.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv (by simp)
  have hLc : Continuous L := continuous_iff_continuousAt.2 fun t => (hLd t).continuousAt
  have hLΛ : ∀ t, 0 ≤ t → L t = Λ t := by
    intro t ht
    simp only [L, Λ]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht] at hu
    exact hxX u hu.1
  set H : ℝ → ℝ := fun t =>
    Real.exp (-L t) * (G_0 + p₁ * G_b * ∫ s in (0 : ℝ)..t, Real.exp (L s)) with hHdef
  have hHd : ∀ t, HasDerivAt H (-(p₁ + x t) * H t + p₁ * G_b) t := by
    intro t
    have h1 := (hLd t).neg.exp
    have h2 := (((Real.continuous_exp.comp hLc).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul
      (p₁ * G_b)).const_add G_0
    have he : Real.exp (-L t) * Real.exp (L t) = 1 := by rw [← Real.exp_add]; simp
    exact (h1.mul h2).congr_deriv (by
      simp only [H, Function.comp]
      linear_combination (p₁ * G_b) * he)
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun t => (hHd t).continuousAt
  have hHG : ∀ t, 0 ≤ t → H t = G t := by
    intro t ht
    simp only [H, G, hLΛ t ht]
    congr 3
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [hLΛ s hs.1]
  have hH0 : H 0 = G_0 := by simp [H, L]
  -- Pointwise facts on `[0, ∞)`.
  have hXnn : ∀ t, 0 ≤ t → 0 ≤ X t := by
    intro t ht
    refine mul_nonneg hp₃.le (intervalIntegral.integral_nonneg ht fun s hs => ?_)
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hII s hs.1))
  have hGpos : ∀ t, 0 ≤ t → 0 < G t := by
    intro t ht
    refine mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg hG_0 ?_)
    exact mul_nonneg (mul_nonneg hp₁.le hG_b.le)
      (intervalIntegral.integral_nonneg ht fun s _ => (Real.exp_pos _).le)
  refine ⟨⟨(M.solution_iff G X).2 ⟨?_, ?_, fun t ht => ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩, fun t ht => ?_⟩
  · rw [← hHG 0 le_rfl, hH0]
  · simp [X]
  · refine ((hHd t).hasDerivWithinAt.congr_of_mem (fun s hs => (hHG s hs).symm) ht).congr_deriv ?_
    rw [hxX t ht, hHG t ht]
  · refine ((hxd' t).hasDerivWithinAt.congr_of_mem (fun s hs => (hxX s hs).symm) ht).congr_deriv ?_
    rw [hxX t ht, hJI t ht]
  · have hC1 : ContDiff ℝ 1 H := by
      refine contDiff_one_iff_deriv.2 ⟨fun t => (hHd t).differentiableAt, ?_⟩
      rw [show deriv H = fun t => -(p₁ + x t) * H t + p₁ * G_b from funext fun t => (hHd t).deriv]
      fun_prop
    exact hC1.contDiffOn.congr fun t ht => (hHG t ht).symm
  · have hC1 : ContDiff ℝ 1 x := by
      refine contDiff_one_iff_deriv.2 ⟨fun t => (hxd' t).differentiableAt, ?_⟩
      rw [show deriv x = fun t => -p₂ * x t + p₃ * (J t - I_b) from
        funext fun t => (hxd' t).deriv]
      fun_prop
    exact hC1.contDiffOn.congr fun t ht => (hxX t ht).symm
  · intro G' X' hsol _hG' _hX' t ht
    obtain ⟨hG0', hX0', hd'⟩ := (M.solution_iff G' X').1 hsol
    -- The insulin action is unique.
    obtain ⟨fX, -, -, hXu⟩ := Real.existsUnique_linear_ode (I := Ici (0 : ℝ)) (x₀ := 0)
      ordConnected_Ici (mem_Ici.2 le_rfl) 0 (p := fun _ => p₂) (q := fun s => p₃ * (J s - I_b))
      continuousOn_const hb.continuousOn
    have hXx : ∀ s, 0 ≤ s → X' s = x s := by
      intro s hs
      refine (hXu X' hX0' (fun u hu => (hd' u hu).2.congr_deriv ?_) hs).trans
        (hXu x hx0 (fun u _ => (hxd' u).hasDerivWithinAt.congr_deriv ?_) hs).symm
      · show _ = p₃ * (J u - I_b) - p₂ * X' u
        rw [hJI u hu]
        ring
      · show _ = p₃ * (J u - I_b) - p₂ * x u
        ring
    -- Then the glucose is unique.
    obtain ⟨fG, -, -, hGu⟩ := Real.existsUnique_linear_ode (I := Ici (0 : ℝ)) (x₀ := 0)
      ordConnected_Ici (mem_Ici.2 le_rfl) G_0 (p := fun s => p₁ + x s) (q := fun _ => p₁ * G_b)
      (continuous_const.add hxc).continuousOn continuousOn_const
    have hGH : G' t = H t := by
      refine (hGu G' hG0' (fun u hu => (hd' u hu).1.congr_deriv ?_) ht).trans
        (hGu H hH0 (fun u _ => (hHd u).hasDerivWithinAt.congr_deriv ?_) ht).symm
      · show _ = p₁ * G_b - (p₁ + x u) * G' u
        rw [hXx u hu]
        ring
      · show _ = p₁ * G_b - (p₁ + x u) * H u
        ring
    exact ⟨hGH.trans (hHG t ht), (hXx t ht).trans (hxX t ht)⟩
  -- The envelope.
  have he1 : Real.exp (-p₁ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hmono : AntitoneOn (fun s => Real.exp (p₁ * s) * (H s - G_b)) (Ici 0) := by
    have hd : ∀ s, HasDerivAt (fun s => Real.exp (p₁ * s) * (H s - G_b))
        (Real.exp (p₁ * s) * (-(x s * H s))) s := by
      intro s
      have h1 := ((hasDerivAt_id s).const_mul p₁).exp
      exact (h1.mul ((hHd s).sub_const G_b)).congr_deriv (by simp only [id]; ring)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    have hs' : (0 : ℝ) ≤ s := le_of_lt hs
    have hxs : 0 ≤ x s := (hxX s hs').symm ▸ hXnn s hs'
    have hHs : 0 < H s := (hHG s hs').symm ▸ hGpos s hs'
    nlinarith [Real.exp_pos (p₁ * s), mul_nonneg hxs hHs.le]
  have hle := hmono (mem_Ici.2 le_rfl) ht ht
  simp only [mul_zero, Real.exp_zero, one_mul, hH0] at hle
  have he : Real.exp (-p₁ * t) * Real.exp (p₁ * t) = 1 := by rw [← Real.exp_add]; simp
  have hGt : G t - G_b ≤ (G_0 - G_b) * Real.exp (-p₁ * t) := by
    rw [← hHG t ht]
    calc H t - G_b = Real.exp (-p₁ * t) * (Real.exp (p₁ * t) * (H t - G_b)) := by
          rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (-p₁ * t) * (G_0 - G_b) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = (G_0 - G_b) * Real.exp (-p₁ * t) := mul_comm _ _
  refine ⟨hXnn t ht, hGpos t ht, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (le_max_left (G_0 - G_b) 0) (Real.exp_pos (-p₁ * t)).le
    linarith
  · have h1 := mul_le_mul_of_nonneg_left he1 (le_max_right (G_0 - G_b) 0)
    have h2 : G_b + max (G_0 - G_b) 0 = max G_0 G_b := by
      rw [← max_add_add_left]
      congr 1 <;> ring
    linarith

end Domains.Biology.Physiology.BergmanMinimalModelSolution
