/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Schwarzian derivative of a holomorphic function

`schwarzian f z = f'''/f' - (3/2) (f''/f')²`, its chain rule, its behaviour under rescaling, and
the local rigidity statement: a holomorphic map with nonvanishing derivative and vanishing
Schwarzian on a convex open set is a Möbius transformation there.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex

open scoped Topology

noncomputable section

/-- **The Schwarzian derivative.** For $f$ holomorphic,
$\{f, z\} = f'''(z)/f'(z) - \tfrac32 \bigl(f''(z)/f'(z)\bigr)^2$. -/
def schwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv (deriv f)) z / deriv f z - 3 / 2 * (deriv (deriv f) z / deriv f z) ^ 2

/-- **Chain rule for the Schwarzian.** If $f$ is analytic at $z$, $g$ is analytic at $f(z)$ and
both derivatives are nonzero there, then $\{g \circ f, z\} = \{g, f(z)\} f'(z)^2 + \{f, z\}$. -/
theorem schwarzian_comp {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z))
    (hf' : deriv f z ≠ 0) (hg' : deriv g (f z) ≠ 0) :
    schwarzian (g ∘ f) z = schwarzian g (f z) * deriv f z ^ 2 + schwarzian f z := by
  unfold schwarzian
  set F1 := deriv f
  set F2 := deriv F1
  set F3 := deriv F2
  set G1 := deriv g
  set G2 := deriv G1
  set G3 := deriv G2
  have hgev : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g (f w) :=
    hf.continuousAt.tendsto.eventually hg.eventually_analyticAt
  have hev1 : deriv (g ∘ f) =ᶠ[𝓝 z] fun w => G1 (f w) * F1 w := by
    filter_upwards [hf.eventually_analyticAt, hgev] with w hfw hgw
    exact deriv_comp w hgw.differentiableAt hfw.differentiableAt
  have hev2 : deriv (deriv (g ∘ f)) =ᶠ[𝓝 z]
      fun w => G2 (f w) * F1 w * F1 w + G1 (f w) * F2 w := by
    filter_upwards [hev1.deriv, hf.eventually_analyticAt, hgev] with w hw hfw hgw
    rw [hw]
    exact ((hgw.deriv.differentiableAt.hasDerivAt.comp w
      hfw.differentiableAt.hasDerivAt).mul hfw.deriv.differentiableAt.hasDerivAt).deriv
  have h3 : deriv (deriv (deriv (g ∘ f))) z =
      G3 (f z) * F1 z * F1 z * F1 z + G2 (f z) * F2 z * F1 z + G2 (f z) * F1 z * F2 z
        + (G2 (f z) * F1 z * F2 z + G1 (f z) * F3 z) := by
    rw [hev2.deriv_eq]
    have hA := hf.differentiableAt.hasDerivAt
    have hA1 := hf.deriv.differentiableAt.hasDerivAt
    have hA2 := hf.deriv.deriv.differentiableAt.hasDerivAt
    have hB1 := hg.deriv.differentiableAt.hasDerivAt
    have hB2 := hg.deriv.deriv.differentiableAt.hasDerivAt
    exact ((((hB2.comp z hA).mul hA1).mul hA1).add ((hB1.comp z hA).mul hA2)).congr_deriv
      (by simp only [Function.comp_apply, Pi.mul_apply]; ring) |>.deriv
  have h1 : deriv (g ∘ f) z = G1 (f z) * F1 z := hev1.self_of_nhds
  have h2 : deriv (deriv (g ∘ f)) z = G2 (f z) * F1 z * F1 z + G1 (f z) * F2 z :=
    hev2.self_of_nhds
  rw [h1, h2, h3]
  field_simp
  ring

/-- **The Schwarzian of a rescaling.** If $f$ is analytic at $cz$, then
$\{w \mapsto f(cw), z\} = c^2 \{f, cz\}$. -/
theorem schwarzian_comp_const_mul {f : ℂ → ℂ} (c z : ℂ) (hf : AnalyticAt ℂ f (c * z)) :
    schwarzian (fun w => f (c * w)) z = c ^ 2 * schwarzian f (c * z) := by
  have e1 : deriv (fun w => f (c * w)) = fun w => c * deriv f (c * w) := by
    funext w
    simpa using deriv_comp_mul_left c f w
  have e2 : deriv (deriv fun w => f (c * w)) = fun w => c * (c * deriv (deriv f) (c * w)) := by
    rw [e1]
    funext w
    rw [deriv_const_mul_field']
    simpa using congrArg (c * ·) (deriv_comp_mul_left c (deriv f) w)
  have e3 : deriv (deriv (deriv fun w => f (c * w))) z =
      c * (c * (c * deriv (deriv (deriv f)) (c * z))) := by
    rw [e2, deriv_const_mul_field', deriv_const_mul_field']
    simpa using congrArg (fun t => c * (c * t)) (deriv_comp_mul_left c (deriv (deriv f)) z)
  unfold schwarzian
  rw [e3, e2, e1]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases eq_or_ne (deriv f (c * z)) 0 with h0 | h0
  · simp [h0]
  field_simp

-- A function with zero derivative at every point of a convex open set is constant there.
private lemma eq_of_hasDerivAt_zero {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) {φ : ℂ → ℂ}
    (h : ∀ z ∈ U, HasDerivAt φ 0 z) {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) : φ x = φ y :=
  hU.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z hz).deriv) hx hy

-- The derivative of a Möbius transformation.
private lemma hasDerivAt_moebius (a b c d z : ℂ) (hz : c * z + d ≠ 0) :
    HasDerivAt (fun w => (a * w + b) / (c * w + d))
      ((a * d - b * c) / (c * z + d) ^ 2) z := by
  have h := (((hasDerivAt_id z).const_mul a).add_const b).div
    (((hasDerivAt_id z).const_mul c).add_const d) hz
  refine h.congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- **A vanishing Schwarzian forces a Möbius map.** On a nonempty convex open set where $f$ is
holomorphic with nonvanishing derivative and vanishing Schwarzian, $f$ agrees with a Möbius
transformation of determinant one. -/
theorem exists_moebius_of_schwarzian_eq_zero {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (hne : U.Nonempty) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hf' : ∀ z ∈ U, deriv f z ≠ 0) (hS : ∀ z ∈ U, schwarzian f z = 0) :
    ∃ a b c d : ℂ, a * d - b * c = 1 ∧
      ∀ z ∈ U, c * z + d ≠ 0 ∧ f z = (a * z + b) / (c * z + d) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hfa : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have h0 : ∀ z ∈ U, HasDerivAt f (deriv f z) z := fun z hz =>
    (hfa z hz).differentiableAt.hasDerivAt
  have h1 : ∀ z ∈ U, HasDerivAt (deriv f) (deriv (deriv f) z) z := fun z hz =>
    (hfa z hz).deriv.differentiableAt.hasDerivAt
  have h2 : ∀ z ∈ U, HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) z) z :=
    fun z hz => (hfa z hz).deriv.deriv.differentiableAt.hasDerivAt
  -- The vanishing Schwarzian, with denominators cleared.
  have hS' : ∀ z ∈ U,
      2 * deriv (deriv (deriv f)) z * deriv f z = 3 * deriv (deriv f) z ^ 2 := by
    intro z hz
    have n := hf' z hz
    have key : 2 * deriv (deriv (deriv f)) z * deriv f z - 3 * deriv (deriv f) z ^ 2 =
        2 * deriv f z ^ 2 * schwarzian f z := by
      unfold schwarzian
      field_simp
    linear_combination key + 2 * deriv f z ^ 2 * hS z hz
  generalize deriv (deriv (deriv f)) = f3 at h2 hS'
  generalize deriv (deriv f) = f2 at h1 h2 hS'
  generalize deriv f = f1 at h0 h1 hS' hf'
  -- `A = W''` and `B = W'` for `W = 1 / f'`.
  obtain ⟨A, hA⟩ : ∃ A : ℂ → ℂ, A = fun z => f2 z ^ 2 / (2 * f1 z ^ 3) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ → ℂ, B = fun z => -f2 z / f1 z ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℂ → ℂ, W = fun z => (f1 z)⁻¹ := ⟨_, rfl⟩
  have hdA : ∀ z ∈ U, HasDerivAt A 0 z := by
    intro z hz
    have n := hf' z hz
    rw [hA]
    refine (((h2 z hz).pow 2).div (((h1 z hz).pow 3).const_mul 2) (by simp [n])).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    simp only [Pi.pow_apply]
    norm_num
    linear_combination (2 * f2 z * f1 z ^ 2) * hS' z hz
  have hdB : ∀ z ∈ U, HasDerivAt B (A z) z := by
    intro z hz
    have n := hf' z hz
    rw [hB, hA]
    refine (((h2 z hz).neg).div ((h1 z hz).pow 2) (by simp [n])).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.neg_apply]
    field_simp
    linear_combination (-f1 z) * hS' z hz
  have hdW : ∀ z ∈ U, HasDerivAt W (B z) z := by
    intro z hz
    have n := hf' z hz
    rw [hW, hB]
    refine ((h1 z hz).inv n).congr_deriv ?_
    ring
  obtain ⟨α, hα⟩ : ∃ α, α = A z₀ := ⟨_, rfl⟩
  have hAc : ∀ z ∈ U, A z = α := fun z hz => hα ▸ eq_of_hasDerivAt_zero hU hc hdA hz hz₀
  obtain ⟨β, hβ⟩ : ∃ β, β = B z₀ - α * z₀ := ⟨_, rfl⟩
  have hBc : ∀ z ∈ U, B z = α * z + β := by
    intro z hz
    have := eq_of_hasDerivAt_zero (φ := fun z => B z - α * z) hU hc (fun w hw =>
      ((hdB w hw).sub ((hasDerivAt_id w).const_mul α)).congr_deriv
        (by simp [hAc w hw])) hz hz₀
    linear_combination this - hβ
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = W z₀ - (α / 2 * z₀ ^ 2 + β * z₀) := ⟨_, rfl⟩
  have hWc : ∀ z ∈ U, W z = α / 2 * z ^ 2 + β * z + γ := by
    intro z hz
    have := eq_of_hasDerivAt_zero (φ := fun z => W z - (α / 2 * z ^ 2 + β * z)) hU hc
      (fun w hw => ((hdW w hw).sub ((((hasDerivAt_id w).pow 2).const_mul (α / 2)).add
          ((hasDerivAt_id w).const_mul β))).congr_deriv (by
        simp only [id, hBc w hw]
        ring)) hz hz₀
    linear_combination this - hγ
  -- `2 W W'' = W'^2` pins the discriminant.
  have hrel : ∀ z ∈ U, 2 * W z * A z = B z ^ 2 := by
    intro z hz
    have n := hf' z hz
    rw [hW, hA, hB]
    field_simp
  have hdisc : β ^ 2 = 2 * α * γ := by
    have := hrel z₀ hz₀
    rw [hWc z₀ hz₀, hAc z₀ hz₀, hBc z₀ hz₀] at this
    linear_combination -this
  have hWne : ∀ z ∈ U, W z ≠ 0 := fun z hz => by
    rw [hW]
    exact inv_ne_zero (hf' z hz)
  -- Write `W = (c z + d)^2`.
  obtain ⟨c, d, hcd⟩ : ∃ c d : ℂ, ∀ z, (c * z + d) ^ 2 = α / 2 * z ^ 2 + β * z + γ := by
    rcases eq_or_ne α 0 with hα0 | hα0
    · have hβ0 : β = 0 := by simpa [hα0] using hdisc
      refine ⟨0, γ ^ (2⁻¹ : ℂ), fun z => ?_⟩
      rw [hα0, hβ0]
      simp
    · obtain ⟨c, hc2⟩ : ∃ c : ℂ, c ^ 2 = α / 2 :=
        ⟨(α / 2) ^ (2⁻¹ : ℂ), by simp⟩
      refine ⟨c, c * β / α, fun z => ?_⟩
      have hγ' : γ = β ^ 2 / (2 * α) := by
        field_simp
        linear_combination -hdisc
      calc (c * z + c * β / α) ^ 2 = c ^ 2 * (z + β / α) ^ 2 := by ring
        _ = _ := by
          rw [hc2, hγ']
          field_simp
          ring
  have hden : ∀ z ∈ U, c * z + d ≠ 0 := by
    intro z hz h
    apply hWne z hz
    rw [hWc z hz, ← hcd z, h]
    ring
  have hf1 : ∀ z ∈ U, f1 z = 1 / (c * z + d) ^ 2 := by
    intro z hz
    have := hWc z hz
    rw [← hcd z, hW] at this
    rw [← this, one_div, inv_inv]
  -- Choose `a, b` with `a d - b c = 1`.
  obtain ⟨a, b, hdet⟩ : ∃ a b : ℂ, a * d - b * c = 1 := by
    rcases eq_or_ne c 0 with hc0 | hc0
    · have hd : d ≠ 0 := by simpa [hc0] using hden z₀ hz₀
      exact ⟨1 / d, 0, by field_simp; ring⟩
    · exact ⟨0, -1 / c, by field_simp; ring⟩
  obtain ⟨k, hk⟩ : ∃ k, k = f z₀ - (a * z₀ + b) / (c * z₀ + d) := ⟨_, rfl⟩
  have hfM : ∀ z ∈ U, f z = (a * z + b) / (c * z + d) + k := by
    intro z hz
    have := eq_of_hasDerivAt_zero (φ := fun z => f z - (a * z + b) / (c * z + d)) hU hc
      (fun w hw => ((h0 w hw).sub (hasDerivAt_moebius a b c d w (hden w hw))).congr_deriv (by
        rw [hf1 w hw, hdet]
        ring)) hz hz₀
    linear_combination this - hk
  refine ⟨a + k * c, b + k * d, c, d, by linear_combination hdet, fun z hz => ⟨hden z hz, ?_⟩⟩
  rw [hfM z hz, div_add' _ _ _ (hden z hz)]
  congr 1
  ring

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
