/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AdaptiveContactRateSIR
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Tests for the adaptive-contact-rate SIR model

All examples use the Monod response `h(x) = 2 / (1 + x)` of the source's Section V (with
`K = 2`), which is `C¹`, positive and strictly decreasing on `[0, ∞)`. In Lean,
`monod (-1) = 2 / 0 = 0` by the convention `x / 0 = 0`; the hypotheses of the main theorems
concern `h` on `[0, ∞)` only.

* **Non-vacuity.** For `g(β) = β`, `cs = γ = α = u = 1`, every hypothesis of
  `contactRate_regulation` holds, (A4) included; the endemic state is `(1, 1)`, with
  `g'(1) = 1 > 0` and `h'(1) = -1/2 < 0`, the disease-free state is `(0, 2)` with
  `cs βd - γ = 1`, the constant endemic state is a solution, and the solution from `(1/2, 3)`
  tends to `(1, 1)`.
* **Set point.** For the same model, `I* = 1/2` gives `u* = 2`, whose endemic level is `1/2`.
* **The page's counterexample.** For `g(β) = (β - 1)³ + 1` (strictly increasing, with
  `g'(1) = 0`), `h` as above and `γ / cs = 1`, (A1)–(A4) hold, the endemic state is `(1, 1)`,
  and the Jacobian `[[0, 1], [-1/2, 0]]` there is not Hurwitz: its eigenvalues have real part `0`.
  So the local exponential stability clause needs `g'(γ / cs) > 0`.
* **The orthant is not invariant.** For `g(β) = β + 1`, `cs = α = u = 1` and `γ = 1/2`, (A4)
  holds, `β' = -1/3` at `(2, 0)`, and the solution from `(2, 0)` has `β(t) < 0` at some `t > 0`,
  while it still tends to the endemic state, as `g` is increasing on all of `ℝ`. So the closed
  orthant is not forward invariant. Nor is the open one: the solution from `(12, 1/10)` has
  `β(1/2) < 0`.
* **Singular perturbation.** For `g(β) = β`, `c = γ = α = u = 1` and the window `[0, 1]`, the
  reduced slow flow is `S̄(τ) = (1 + e^{-2τ}) / 2`, with endemic level `e^{-2τ}`; (A4) and the
  derivative conditions hold along it, so `tikhonov_approximation` applies.
-/

namespace DomainsTest.Biology.Epidemiology.AdaptiveContactRateSIR

open Domains.Biology.Epidemiology.AdaptiveContactRateSIR
open Set Filter Real
open scoped Topology

/-! ### The Monod response `h(x) = 2 / (1 + x)` -/

-- The Monod response with `K = 2`.
noncomputable def monod (x : ℝ) : ℝ := 2 / (1 + x)

-- `h` is strictly decreasing on `[0, ∞)`.
theorem monod_strictAntiOn : StrictAntiOn monod (Ici 0) := by
  intro a ha b hb hab
  simp only [monod, mem_Ici] at *
  exact div_lt_div_of_pos_left two_pos (by linarith) (by linarith)

-- `h` is `C¹` on `[0, ∞)`.
theorem monod_contDiffOn : ContDiffOn ℝ 1 monod (Ici 0) := by
  refine contDiffOn_const.div (contDiffOn_const.add contDiffOn_id) fun x hx => ?_
  simp only [mem_Ici] at hx
  linarith

-- The derivative of `h` at `x > -1` is `-2 / (1 + x)²`.
theorem hasDerivAt_monod {x : ℝ} (hx : -1 < x) : HasDerivAt monod (-2 / (1 + x) ^ 2) x := by
  have h1 : (1 + x) ≠ 0 := by linarith
  have h2 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have h3 := HasDerivAt.div (hasDerivAt_const x (2 : ℝ)) h2 h1
  show HasDerivAt (fun y : ℝ => 2 / (1 + y)) _ x
  convert h3 using 1
  ring

-- Every `y ∈ (0, 2)` is an interior point of `h '' [0, ∞)`: each `z ∈ (0, 2)` is `h(2 / z - 1)`,
-- with `2 / z - 1 > 0`.
theorem mem_interior_monod_image {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) :
    y ∈ interior (monod '' Ici 0) := by
  refine mem_interior.2 ⟨Ioo 0 2, fun z hz => ?_, isOpen_Ioo, ⟨hy0, hy2⟩⟩
  refine ⟨2 / z - 1, mem_Ici.2 ?_, ?_⟩
  · have : 1 ≤ 2 / z := by rw [le_div_iff₀ hz.1]; linarith [hz.2]
    linarith
  · simp only [monod]
    have : (1 : ℝ) + (2 / z - 1) = 2 / z := by ring
    rw [this]
    field_simp [hz.1.ne']

-- If `h(x) = y` with `x ≥ 0`, then `h⁻¹(y) = x`.
theorem invFunOn_monod {x y : ℝ} (hx : 0 ≤ x) (hxy : monod x = y) :
    Function.invFunOn monod (Ici 0) y = x := by
  have hex : ∃ a ∈ Ici (0 : ℝ), monod a = y := ⟨x, hx, hxy⟩
  exact monod_strictAntiOn.injOn (Function.invFunOn_mem hex) hx
    ((Function.invFunOn_eq hex).trans hxy.symm)

theorem monod_one : monod 1 = 1 := by norm_num [monod]

/-! ### Non-vacuity: `g(β) = β`, `cs = γ = α = u = 1` -/

-- For `g(β) = β`: `g` is `C¹` and strictly increasing, and (A4) holds at `γ / cs = 1`.
theorem monod_hyps :
    ContDiff ℝ 1 (fun β : ℝ => β) ∧ StrictMono (fun β : ℝ => β) ∧
      (fun β : ℝ => β) (1 / 1) ∈ interior (monod '' Ici 0) :=
  ⟨contDiff_id, strictMono_id, by norm_num; exact mem_interior_monod_image one_pos one_lt_two⟩

/-- The endemic infective level is `h⁻¹(g(1)) / 1 = 1`. -/
example : endemicInfected (fun β : ℝ => β) monod 1 1 1 = 1 := by
  simp only [endemicInfected, div_one]
  exact invFunOn_monod zero_le_one monod_one

/-- `(1, 1)` is a steady state of the reduced field. -/
example : vectorField (fun β : ℝ => β) monod 1 1 1 1 ![1, 1] = 0 := by
  ext i; fin_cases i <;> simp [vectorField, monod_one]

/-- The constant endemic state is a solution. -/
example : IsSolution (fun β : ℝ => β) monod 1 1 1 1 (fun _ => 1) (fun _ => 1) :=
  ⟨fun t _ => by simpa using hasDerivAt_const t (1 : ℝ),
    fun t _ => by simpa [monod_one] using hasDerivAt_const t (1 : ℝ)⟩

/-- The derivative conditions of local exponential stability hold at the endemic state:
`g'(1) = 1 > 0` and `h'(1) = -1/2 < 0`. -/
example : 0 < deriv (fun β : ℝ => β) (1 / 1) ∧ deriv monod (1 * 1) < 0 := by
  refine ⟨by simp, ?_⟩
  rw [(hasDerivAt_monod (by norm_num : (-1 : ℝ) < 1 * 1)).deriv]
  norm_num

/-- `(0, 2)` is the disease-free steady state, `g(2) = 2 = h(0)`, and `cs βd - γ = 1 > 0`. -/
example : vectorField (fun β : ℝ => β) monod 1 1 1 1 ![0, 2] = 0 ∧ (0 : ℝ) < 1 * 2 - 1 := by
  refine ⟨?_, by norm_num⟩
  ext i; fin_cases i <;> norm_num [vectorField, monod]

/-- The main theorem applies: the solution from `(1/2, 3)` exists and tends to `(1, 1)`. -/
example : ∃ I β : ℝ → ℝ, IsSolution (fun β : ℝ => β) monod 1 1 1 1 I β ∧ I 0 = 1 / 2 ∧
    β 0 = 3 ∧ Tendsto (fun t => (I t, β t)) atTop (𝓝 (1, 1)) := by
  obtain ⟨hg, hmono, hA4⟩ := monod_hyps
  have key := (contactRate_regulation (cs := 1) (γ := 1) (α := 1) (u := 1) one_pos one_pos one_pos
    one_pos hg monod_contDiffOn hmono monod_strictAntiOn).2.1 hA4
  obtain ⟨I, β, hsol, hI0, hβ0⟩ := key.2.2.2.2.1 (1 / 2) 3 (by norm_num)
  have hIe : endemicInfected (fun β : ℝ => β) monod 1 1 1 = 1 := by
    simp only [endemicInfected, div_one]
    exact invFunOn_monod zero_le_one monod_one
  refine ⟨I, β, hsol, hI0, hβ0, ?_⟩
  have := key.2.2.2.2.2.2.2.2.1 I β hsol (by rw [hI0]; norm_num)
  simpa [hIe] using this

/-! ### Set point -/

/-- For `I* = 1/2` the parameter `u* = h⁻¹(g(1)) / I* = 2` puts the endemic level at `1/2`. -/
example : Function.invFunOn monod (Ici 0) ((fun β : ℝ => β) (1 / 1)) / (1 / 2) = 2 ∧
    endemicInfected (fun β : ℝ => β) monod 1 1 2 = 1 / 2 := by
  have h1 : Function.invFunOn monod (Ici 0) ((fun β : ℝ => β) (1 / 1)) = 1 := by
    norm_num; exact invFunOn_monod zero_le_one monod_one
  refine ⟨by rw [h1]; norm_num, ?_⟩
  simp only [endemicInfected]
  norm_num at h1 ⊢
  rw [h1]

/-! ### The page's counterexample: `g(β) = (β - 1)³ + 1` -/

-- The contact-rate response of the counterexample.
noncomputable def cubic (β : ℝ) : ℝ := (β - 1) ^ 3 + 1

theorem cubic_strictMono : StrictMono cubic := by
  intro a b hab
  simp only [cubic]
  have := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3) (show a - 1 < b - 1 by linarith)
  linarith

theorem cubic_contDiff : ContDiff ℝ 1 cubic := by
  unfold cubic; fun_prop

theorem deriv_cubic_one : deriv cubic 1 = 0 := by
  have h1 : HasDerivAt (fun β : ℝ => β - 1) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).sub_const 1
  have h2 := HasDerivAt.add_const 1 (HasDerivAt.pow h1 3)
  have : HasDerivAt cubic (↑3 * (1 - 1) ^ (3 - 1) * 1) 1 := h2
  rw [this.deriv]; norm_num

/-- (A4) holds for the counterexample, `g(1) = 1 = h(1)`, and the endemic level is `1`. -/
example : cubic (1 / 1) ∈ interior (monod '' Ici 0) ∧
    endemicInfected cubic monod 1 1 1 = 1 := by
  have hc : cubic 1 = 1 := by norm_num [cubic]
  refine ⟨by rw [div_one, hc]; exact mem_interior_monod_image one_pos one_lt_two, ?_⟩
  simp only [endemicInfected, div_one, hc]
  exact invFunOn_monod zero_le_one monod_one

/-- At the endemic state `(1, 1)` the Jacobian is `[[0, 1], [-1/2, 0]]`. -/
theorem jacobian_cubic : jacobian cubic monod 1 1 1 1 1 1 = !![0, 1; -1 / 2, 0] := by
  have hd : derivWithin monod (Ici 0) 1 = -1 / 2 := by
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds (by norm_num)),
      (hasDerivAt_monod (by norm_num : (-1 : ℝ) < 1)).deriv]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian, hd, deriv_cubic_one]

/-- The eigenvalues of that Jacobian have real part `0`, so it is not Hurwitz: (A1)–(A4) do not
give local exponential stability. -/
example : (∀ z ∈ spectrum ℂ ((jacobian cubic monod 1 1 1 1 1 1).map (algebraMap ℝ ℂ)),
      z.re = 0) ∧ ¬ (jacobian cubic monod 1 1 1 1 1 1).IsHurwitz := by
  have hre : ∀ z ∈ spectrum ℂ ((jacobian cubic monod 1 1 1 1 1 1).map (algebraMap ℝ ℂ)),
      z.re = 0 := by
    intro z hz
    rw [MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_isCharRoot,
      jacobian_cubic] at hz
    refine hz.re_eq_zero ?_ ?_
    · simp [Matrix.trace_fin_two]
    · norm_num [Matrix.det_fin_two]
  refine ⟨hre, fun hH => ?_⟩
  rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
    jacobian_cubic] at hH
  simp [Matrix.trace_fin_two] at hH

/-! ### The orthant is not forward invariant: `g(β) = β + 1`, `γ = 1/2` -/

/-- (A4) holds: `g(1/2) = 3/2 ∈ (0, 2)`. -/
example : (fun β : ℝ => β + 1) (1 / 2 / 1) ∈ interior (monod '' Ici 0) := by
  norm_num
  exact mem_interior_monod_image (by norm_num) (by norm_num)

/-- At `(2, 0)` the contact rate decreases: `β' = -(g(0) - h(2)) = -1/3`. -/
example : vectorField (fun β : ℝ => β + 1) monod 1 (1 / 2) 1 1 ![2, 0] 1 = -1 / 3 := by
  norm_num [vectorField, monod]

/-- The solution from `(2, 0)` has a negative contact rate at some time `t > 0`, and it tends to
the endemic state `(h⁻¹(3/2), 1/2)`. -/
example : ∃ I β : ℝ → ℝ, IsSolution (fun β : ℝ => β + 1) monod 1 (1 / 2) 1 1 I β ∧ I 0 = 2 ∧
    β 0 = 0 ∧ (∃ t > 0, β t < 0) ∧
    Tendsto (fun t => (I t, β t)) atTop
      (𝓝 (endemicInfected (fun β : ℝ => β + 1) monod 1 (1 / 2) 1, 1 / 2 / 1)) := by
  have hA4 : (fun β : ℝ => β + 1) (1 / 2 / 1) ∈ interior (monod '' Ici 0) := by
    norm_num
    exact mem_interior_monod_image (by norm_num) (by norm_num)
  have key := (contactRate_regulation (cs := 1) (γ := 1 / 2) (α := 1) (u := 1) one_pos
    (by norm_num) one_pos one_pos (contDiff_id.add contDiff_const) monod_contDiffOn
    (strictMono_id.add_const 1) monod_strictAntiOn).2.1 hA4
  obtain ⟨I, β, hsol, hI0, hβ0⟩ := key.2.2.2.2.1 2 0 two_pos
  refine ⟨I, β, hsol, hI0, hβ0, ?_, key.2.2.2.2.2.2.2.2.1 I β hsol (by rw [hI0]; norm_num)⟩
  have hd := hsol.hasDerivAt_contactRate 0 le_rfl
  rw [hβ0, hI0] at hd
  have hneg : -1 * ((0 : ℝ) + 1 - monod (1 * 2)) < 0 := by norm_num [monod]
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (gt_mem_nhds hneg)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope β 0 t < 0 :=
    hslope.filter_mono (nhdsWithin_mono _ fun t (ht : t ∈ Ioi (0 : ℝ)) => (ne_of_gt ht : t ≠ 0))
  obtain ⟨t, ht, ht0⟩ := (hpos.and self_mem_nhdsWithin).exists
  refine ⟨t, ht0, ?_⟩
  rw [slope_def_field, hβ0, sub_zero, sub_zero] at ht
  rcases div_neg_iff.1 ht with h | h
  · exact absurd h.2 (not_lt.2 ht0.le)
  · exact h.1

/-- An interior start: the solution from `(12, 1/10)` has `β(1/2) < 0`. Along it `β + 1 > 0`,
so `I(t) ≥ 12 e^{-3t/2} ≥ 3` on `[0, 1/2]`; there `h(I) ≤ 1/2`, so `(β + 1/2) e^t` does not
increase, and `β(1/2) + 1/2 ≤ (3/5) e^{-1/2} < 1/2`. -/
example : ∃ I β : ℝ → ℝ, IsSolution (fun β : ℝ => β + 1) monod 1 (1 / 2) 1 1 I β ∧ I 0 = 12 ∧
    β 0 = 1 / 10 ∧ β (1 / 2) < 0 := by
  have hA4 : (fun β : ℝ => β + 1) (1 / 2 / 1) ∈ interior (monod '' Ici 0) := by
    norm_num
    exact mem_interior_monod_image (by norm_num) (by norm_num)
  have key := (contactRate_regulation (cs := 1) (γ := 1 / 2) (α := 1) (u := 1) one_pos
    (by norm_num) one_pos one_pos (contDiff_id.add contDiff_const) monod_contDiffOn
    (strictMono_id.add_const 1) monod_strictAntiOn).2.1 hA4
  obtain ⟨I, β, hsol, hI0, hβ0⟩ := key.2.2.2.2.1 12 (1 / 10) (by norm_num)
  refine ⟨I, β, hsol, hI0, hβ0, ?_⟩
  have hIpos : ∀ t, 0 ≤ t → 0 < I t := key.2.2.2.2.2.2.1 I β hsol (by rw [hI0]; norm_num)
  have hmonod : ∀ t, 0 ≤ t → 0 < monod (1 * I t) := fun t ht => by
    have := hIpos t ht
    simp only [monod]
    exact div_pos two_pos (by linarith)
  -- `β + 1 > 0`, as `((β + 1) e^t)' = h(I) e^t ≥ 0`
  have hβ1 : ∀ t, 0 ≤ t → 0 < β t + 1 := by
    intro t ht
    have hφ : ∀ s, 0 ≤ s → HasDerivAt (fun s => (β s + 1) * exp s)
        (monod (1 * I s) * exp s) s := fun s hs =>
      (((hsol.hasDerivAt_contactRate s hs).add_const 1).mul (hasDerivAt_exp s)).congr_deriv
        (by simp only [id]; ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hφ s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hφ s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hφ s (interior_subset hs).1).deriv]
        exact (mul_pos (hmonod s (interior_subset hs).1) (exp_pos s)).le)
    have h0t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simp only [hβ0, exp_zero] at h0t
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h0t) (exp_pos t).le
  -- `I ≥ 3` on `[0, 1/2]`, as `(I e^{3t/2})' = (β + 1) I e^{3t/2} ≥ 0`
  have hI3 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 3 ≤ I t := by
    intro t ht
    have hψ : ∀ s, 0 ≤ s → HasDerivAt (fun s => I s * exp (3 / 2 * s))
        ((β s + 1) * I s * exp (3 / 2 * s)) s := fun s hs =>
      ((hsol.hasDerivAt_infected s hs).mul
        (((hasDerivAt_id' s).const_mul (3 / 2)).exp)).congr_deriv (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hψ s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hψ s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hψ s (interior_subset hs).1).deriv]
        have hs' := (interior_subset hs).1
        exact (mul_pos (mul_pos (hβ1 s hs') (hIpos s hs')) (exp_pos _)).le)
    have h0t := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [hI0, mul_zero, exp_zero, mul_one] at h0t
    have he : exp (3 / 2 * t) ≤ 1 / (1 - 3 / 2 * t) :=
      Real.exp_bound_div_one_sub_of_interval (by linarith [ht.1]) (by linarith [ht.2])
    have he1 : 1 / (1 - 3 / 2 * t) ≤ 4 := by
      rw [div_le_iff₀ (by linarith [ht.2])]
      linarith [ht.2]
    have hpos := exp_pos (3 / 2 * t)
    by_contra hcon
    push Not at hcon
    nlinarith [hIpos t ht.1]
  -- `((β + 1/2) e^t)' = (h(I) - 1/2) e^t ≤ 0` on `[0, 1/2]`
  have hχ : ∀ s, 0 ≤ s → HasDerivAt (fun s => (β s + 1 / 2) * exp s)
      ((monod (1 * I s) - 1 / 2) * exp s) s := fun s hs =>
    (((hsol.hasDerivAt_contactRate s hs).add_const (1 / 2)).mul (hasDerivAt_exp s)).congr_deriv
      (by simp only [id]; ring)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) (1 / 2))
    (fun s hs => (hχ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hχ s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hs' := interior_subset hs
      rw [(hχ s hs'.1).deriv]
      have h3 := hI3 s hs'
      have hh : monod (1 * I s) ≤ 1 / 2 := by
        simp only [monod, one_mul]
        rw [div_le_iff₀ (by linarith)]
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos s).le)
  have h := hanti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  simp only [hβ0, exp_zero] at h
  have he : 3 / 2 ≤ exp (1 / 2) := by linarith [add_one_le_exp (1 / 2 : ℝ)]
  by_contra hcon
  push Not at hcon
  nlinarith

/-! ### Singular perturbation: a reduced slow flow for the Monod model -/

-- `S̄(τ) = (1 + e^{-2τ}) / 2`, the reduced slow flow for `g(β) = β`, `h` Monod and
-- `c = γ = u = 1` (`hasDerivAt_monodSlowFlow`).
noncomputable def monodSlowFlow (τ : ℝ) : ℝ := (1 + exp (-(2 * τ))) / 2

-- `S̄(τ) > 1/2`.
theorem half_lt_monodSlowFlow (τ : ℝ) : 1 / 2 < monodSlowFlow τ := by
  have := exp_pos (-(2 * τ))
  unfold monodSlowFlow
  linarith

-- The endemic infective level along `S̄` is `2 S̄(τ) - 1 = e^{-2τ}`.
theorem endemicInfected_monodSlowFlow (τ : ℝ) :
    endemicInfected (fun β : ℝ => β) monod (1 * monodSlowFlow τ) 1 1 = exp (-(2 * τ)) := by
  simp only [endemicInfected, div_one]
  apply invFunOn_monod (exp_pos _).le
  have h1 : (0 : ℝ) < 1 + exp (-(2 * τ)) := by positivity
  simp only [monod, monodSlowFlow, one_mul]
  field_simp

-- `S̄` solves the reduced slow equation `S̄' = -c β_e S̄ I_e`.
theorem hasDerivAt_monodSlowFlow (τ : ℝ) :
    HasDerivAt monodSlowFlow (-(1 * (1 / (1 * monodSlowFlow τ)) * monodSlowFlow τ *
      endemicInfected (fun β : ℝ => β) monod (1 * monodSlowFlow τ) 1 1)) τ := by
  rw [endemicInfected_monodSlowFlow]
  have hS : 0 < monodSlowFlow τ := lt_trans (by norm_num) (half_lt_monodSlowFlow τ)
  have h1 : HasDerivAt (fun x : ℝ => -(2 * x)) (-(2 * 1)) τ :=
    HasDerivAt.neg (HasDerivAt.const_mul 2 (hasDerivAt_id' τ))
  have h2 : HasDerivAt (fun x : ℝ => exp (-(2 * x))) (exp (-(2 * τ)) * -(2 * 1)) τ :=
    HasDerivAt.exp h1
  have h3 : HasDerivAt (fun x : ℝ => (1 + exp (-(2 * x))) / 2)
      (exp (-(2 * τ)) * -(2 * 1) / 2) τ :=
    HasDerivAt.div_const (HasDerivAt.const_add 1 h2) 2
  have hS' := hS.ne'
  exact h3.congr_deriv (by field_simp)

/-- The hypotheses of `tikhonov_approximation` hold for `g(β) = β`, the Monod `h`,
`c = γ = α = u = 1`, the window `[0, 1]` and the reduced slow flow `S̄(τ) = (1 + e^{-2τ}) / 2`:
at `cs = S̄(τ) ∈ (1/2, 1]`, (A4) holds, `g'(1 / cs) = 1 > 0` and `h'(e^{-2τ}) < 0`. So for small
`ε` the full model has a solution from `(S̄(0), I₀, β₀)` that follows `S̄` within `C ε` and
the quasi-steady state within `C (e^{-κ τ / ε} + ε)`. -/
example {I₀ β₀ : ℝ} (hI₀ : 0 < I₀) : ∃ ε₀ > 0, ∃ C κ : ℝ, 0 < κ ∧ ∀ ε ∈ Ioo 0 ε₀,
    ∃ S I β : ℝ → ℝ, IsFullSolution (fun β : ℝ => β) monod 1 1 1 1 ε 1 S I β ∧
      S 0 = monodSlowFlow 0 ∧ I 0 = I₀ ∧ β 0 = β₀ ∧ ∀ τ ∈ Icc 0 1,
        |S τ - monodSlowFlow τ| ≤ C * ε ∧
        dist (I τ, β τ) (exp (-(2 * τ)), 1 / (1 * monodSlowFlow τ)) ≤
          C * (exp (-(κ * τ / ε)) + ε) := by
  have hS : ∀ τ, 0 < monodSlowFlow τ := fun τ =>
    lt_trans (by norm_num) (half_lt_monodSlowFlow τ)
  obtain ⟨ε₀, hε₀, C, κ, hκ, hT⟩ := tikhonov_approximation (g := fun β : ℝ => β) (h := monod)
    (γ := 1) one_pos one_pos one_pos contDiff_id monod_contDiffOn strictMono_id
    monod_strictAntiOn one_pos
    (fun τ _ => (hasDerivAt_monodSlowFlow τ).hasDerivWithinAt) (fun τ _ => hS τ)
    (fun τ _ => by
      refine mem_interior_monod_image (by have := hS τ; positivity) ?_
      rw [one_mul, div_lt_iff₀ (hS τ)]
      linarith [half_lt_monodSlowFlow τ])
    (fun τ _ => by simp)
    (fun τ _ => by
      rw [endemicInfected_monodSlowFlow, one_mul,
        (hasDerivAt_monod (by linarith [exp_pos (-(2 * τ))])).deriv]
      have : 0 < (1 + exp (-(2 * τ))) ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (by norm_num) this) β₀ hI₀
  refine ⟨ε₀, hε₀, C, κ, hκ, fun ε hε => ?_⟩
  obtain ⟨⟨S, I, β, hsol, hS0, hI0, hβ0⟩, hbd⟩ := hT ε hε
  refine ⟨S, I, β, hsol, hS0, hI0, hβ0, fun τ hτ => ?_⟩
  have := hbd S I β hsol hS0 hI0 hβ0 τ hτ
  rwa [endemicInfected_monodSlowFlow] at this

end DomainsTest.Biology.Epidemiology.AdaptiveContactRateSIR
