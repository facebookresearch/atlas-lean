/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching
public import MathlibExt.Probability.BranchingProcess.MultitypeFellerDiffusion
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Reduction of the subcritical quasi-stationary law to `α = -1/2`

Write `ζ_{α,θ}(φ)` for the Laplace transform of the quasi-stationary distribution of the neutral
multitype Feller diffusion (`MathlibExt.Probability.MultitypeFellerDiffusion`) with diffusion
coefficient `1/2`, Malthusian growth parameter `α` and mutation rate matrix `γ = ½ θ (P - 1)`
(`mutationRateMatrix`): the limit as `t → ∞` of the Laplace transform of `X(t)` given survival.
Any `α < 0` reduces to `α = -1/2` (Burden and Griffiths 2023, Section 5.1, numbered as in
arXiv:2107.13197v3): `ζ_{α,θ}(φ) = ζ_{-1/2, θ/(2|α|)}(φ/(2|α|))`, the right-hand side for the
diffusion started at `2|α| · x₀`.

## Main statements

* `quasiStationaryLaplace_subcriticalReduction`: the reduction identity above.

## Implementation notes

The proof has two parts.

* Scaling: if `μ` solves the forward equation with growth parameter `α`, then the laws
  `t ↦ (μ (t / c)).map (c • ·)` with `c = 2|α|` solve it with growth parameter `-1/2`, mutation
  rate `θ / c`, started at `c • x₀`, and their Laplace transforms given survival at `φ / c` are
  those of `μ` at `φ`, at the rescaled times.
* Uniqueness: two solutions of the forward equation (on the exponentials) with the same
  parameters and starting point have the same Laplace transforms given survival. Along a
  characteristic `v` of the first-order equation `∂ₜ L = -ψ(φ) · ∇_φ L` of the Laplace transform,
  with `v' = ψ(v)` and `v(t) = φ`, the map `s ↦ ∫ e^{-v(s)·x} dμ_s` has derivative `0`, so the
  Laplace transform at time `t` is `e^{-v(0)·x₀}`. The characteristic comes from the
  Picard–Lindelöf theorem for a clamped vector field, and stays in a box where the clamp is
  inactive by barrier arguments. The mass of the extinct states is the limit of the Laplace
  transform at `n • 1` as `n → ∞`.

## References

* C. J. Burden and R. C. Griffiths, *The stationary and quasi-stationary properties of neutral
  multi-type branching process diffusions*, Stochastic Models 39 (2023), 185–218,
  doi:10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3: Section 5.1
  (Eqs. (27)–(29)).
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix Set Asymptotics

namespace WantedExt.Biology.PopulationGenetics.Diffusion
namespace MultitypeBranchingSubcriticalReductionWanted

open MathlibExt.Probability.MultitypeFellerDiffusion
open Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching

/-! ### Elementary bounds -/

private theorem exp_sub_one_sub_nonneg (y : ℝ) : 0 ≤ Real.exp y - 1 - y := by
  linarith [Real.add_one_le_exp y]

private theorem exp_sub_one_sub_le (y : ℝ) :
    Real.exp y - 1 - y ≤ y ^ 2 * Real.exp (max y 0) := by
  have h1 := Real.add_one_le_exp y
  have h2 := Real.add_one_le_exp (-y)
  have hm : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos y
  have hpos' := Real.exp_pos (-y)
  have h3 : Real.exp y * (1 - y) ≤ 1 := by nlinarith
  rcases le_total 0 y with hy | hy
  · rw [max_eq_left hy]
    nlinarith [mul_nonneg hy (by nlinarith : (0 : ℝ) ≤ y * Real.exp y - (Real.exp y - 1))]
  · rw [max_eq_right hy, Real.exp_zero]
    nlinarith [mul_nonneg (neg_nonneg.2 hy) (by linarith : (0 : ℝ) ≤ -y - (1 - Real.exp y))]

private theorem mul_exp_neg_le {δ s : ℝ} (hδ : 0 < δ) :
    s * Real.exp (-(δ * s)) ≤ 1 / δ := by
  have h1 := Real.add_one_le_exp (δ * s)
  have hm : Real.exp (δ * s) * Real.exp (-(δ * s)) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-(δ * s))
  rw [le_div_iff₀ hδ]
  nlinarith [mul_nonneg hpos.le (by linarith : (0 : ℝ) ≤ Real.exp (δ * s) - 1 - δ * s)]

private theorem sq_mul_exp_neg_le {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    s ^ 2 * Real.exp (-(δ * s)) ≤ 2 / δ ^ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hδ.le hs)
  have hm : Real.exp (δ * s) * Real.exp (-(δ * s)) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-(δ * s))
  have hδ2 : 0 < δ ^ 2 := by positivity
  rw [le_div_iff₀ hδ2]
  have hδs : 0 ≤ δ * s := mul_nonneg hδ.le hs
  nlinarith [mul_nonneg hpos.le
    (by linarith : (0 : ℝ) ≤ Real.exp (δ * s) - 1 - δ * s - (δ * s) ^ 2 / 2),
    mul_nonneg hpos.le hδs]

-- A positive vector has a positive lower bound, also when there are no types.
private theorem exists_pos_le {d : ℕ} {p : Fin d → ℝ} (hp : ∀ i, 0 < p i) :
    ∃ δ, 0 < δ ∧ ∀ i, δ ≤ p i := by
  refine ⟨1 / (1 + ∑ j, 1 / p j), ?_, fun i => ?_⟩
  · have : 0 ≤ ∑ j, 1 / p j := Finset.sum_nonneg fun j _ => (one_div_pos.2 (hp j)).le
    positivity
  · have hs : 0 ≤ ∑ j, 1 / p j := Finset.sum_nonneg fun j _ => (one_div_pos.2 (hp j)).le
    have hi : 1 / p i ≤ ∑ j, 1 / p j :=
      Finset.single_le_sum (f := fun j => 1 / p j) (fun j _ => (one_div_pos.2 (hp j)).le)
        (Finset.mem_univ i)
    rw [div_le_iff₀ (by linarith)]
    have := hp i
    rw [div_le_iff₀ this] at hi
    nlinarith

private theorem le_dotProduct {d : ℕ} {p x : Fin d → ℝ} {δ : ℝ} (hp : ∀ i, δ ≤ p i)
    (hx : ∀ i, 0 ≤ x i) : δ * ∑ i, x i ≤ p ⬝ᵥ x := by
  rw [Finset.mul_sum, dotProduct]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (hx i)

private theorem abs_dotProduct_le {d : ℕ} (w : Fin d → ℝ) {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) :
    |w ⬝ᵥ x| ≤ ‖w‖ * ∑ i, x i := by
  rw [Finset.mul_sum, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hx i)]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i) (hx i)

private theorem laplaceTest_pos {d : ℕ} (p x : Fin d → ℝ) : 0 < laplaceTest p x :=
  Real.exp_pos _

private theorem laplaceTest_le_one {d : ℕ} {p x : Fin d → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, 0 ≤ x i) : laplaceTest p x ≤ 1 := by
  rw [laplaceTest, Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hx i)

private theorem laplaceTest_le_exp {d : ℕ} {p x : Fin d → ℝ} {δ : ℝ} (hp : ∀ i, δ ≤ p i)
    (hx : ∀ i, 0 ≤ x i) : laplaceTest p x ≤ Real.exp (-(δ * ∑ i, x i)) := by
  rw [laplaceTest, Real.exp_le_exp, neg_le_neg_iff]
  exact le_dotProduct hp hx

private theorem abs_dotProduct_mul_laplaceTest_le {d : ℕ} (w : Fin d → ℝ) {p x : Fin d → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hp : ∀ i, δ ≤ p i) (hx : ∀ i, 0 ≤ x i) :
    |(w ⬝ᵥ x) * laplaceTest p x| ≤ ‖w‖ / δ := by
  have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  rw [abs_mul, abs_of_pos (laplaceTest_pos p x)]
  calc |w ⬝ᵥ x| * laplaceTest p x ≤ (‖w‖ * ∑ i, x i) * Real.exp (-(δ * ∑ i, x i)) :=
        mul_le_mul (abs_dotProduct_le w hx) (laplaceTest_le_exp hp hx)
          (laplaceTest_pos p x).le (by positivity)
    _ = ‖w‖ * ((∑ i, x i) * Real.exp (-(δ * ∑ i, x i))) := by ring
    _ ≤ ‖w‖ * (1 / δ) := mul_le_mul_of_nonneg_left (mul_exp_neg_le hδ) (norm_nonneg w)
    _ = ‖w‖ / δ := by ring

-- The second-order Taylor bound for the exponential test functions, uniform on `ℝ_+^d`.
private theorem abs_laplaceTest_taylor_le {d : ℕ} {p q x : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ i, δ ≤ p i) (hq : ∀ i, δ ≤ q i) (hx : ∀ i, 0 ≤ x i) :
    |laplaceTest q x - laplaceTest p x + ((q - p) ⬝ᵥ x) * laplaceTest p x| ≤
      ‖q - p‖ ^ 2 * (2 / δ ^ 2) := by
  set s := ∑ i, x i with hs_def
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hx i
  set y := p ⬝ᵥ x - q ⬝ᵥ x with hy
  have hqp : (q - p) ⬝ᵥ x = -y := by rw [sub_dotProduct, hy]; ring
  have hE : laplaceTest q x - laplaceTest p x + ((q - p) ⬝ᵥ x) * laplaceTest p x =
      Real.exp (-(p ⬝ᵥ x)) * (Real.exp y - 1 - y) := by
    rw [hqp, laplaceTest, laplaceTest, mul_sub, mul_sub, mul_one, ← Real.exp_add]
    have : -(p ⬝ᵥ x) + y = -(q ⬝ᵥ x) := by rw [hy]; ring
    rw [this]
    ring
  rw [hE, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (exp_sub_one_sub_nonneg y))]
  have hyb : |y| ≤ ‖q - p‖ * s := by
    have := abs_dotProduct_le (q - p) hx
    rwa [hqp, abs_neg] at this
  have hy2 : y ^ 2 ≤ (‖q - p‖ * s) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg y) hyb 2
  have hexp : Real.exp (-(p ⬝ᵥ x)) * Real.exp (max y 0) ≤ Real.exp (-(δ * s)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := le_dotProduct hp hx
    have h2 := le_dotProduct hq hx
    rcases le_total y 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, hy]; linarith
  calc Real.exp (-(p ⬝ᵥ x)) * (Real.exp y - 1 - y)
      ≤ Real.exp (-(p ⬝ᵥ x)) * (y ^ 2 * Real.exp (max y 0)) :=
        mul_le_mul_of_nonneg_left (exp_sub_one_sub_le y) (Real.exp_pos _).le
    _ = y ^ 2 * (Real.exp (-(p ⬝ᵥ x)) * Real.exp (max y 0)) := by ring
    _ ≤ (‖q - p‖ * s) ^ 2 * Real.exp (-(δ * s)) :=
        mul_le_mul hy2 hexp (by positivity) (by positivity)
    _ = ‖q - p‖ ^ 2 * (s ^ 2 * Real.exp (-(δ * s))) := by ring
    _ ≤ ‖q - p‖ ^ 2 * (2 / δ ^ 2) :=
        mul_le_mul_of_nonneg_left (sq_mul_exp_neg_le hδ hs) (by positivity)

/-! ### Laplace transforms of a measure carried by `ℝ_+^d` -/

/-- The Laplace transform `∫ e^{-p·x} dν(x)`. -/
private noncomputable def lap {d : ℕ} (ν : Measure (Fin d → ℝ)) (p : Fin d → ℝ) : ℝ :=
  ∫ x, laplaceTest p x ∂ν

/-- The weighted first-moment integral `∫ (w·x) e^{-p·x} dν(x)`. For a probability law
supported on the nonnegative orthant and strictly positive coordinates of `p`, this is the
derivative of the Laplace transform at `p` in the direction `-w`. -/
private noncomputable def grad {d : ℕ} (ν : Measure (Fin d → ℝ)) (p w : Fin d → ℝ) : ℝ :=
  ∫ x, (w ⬝ᵥ x) * laplaceTest p x ∂ν

private theorem continuous_laplaceTest {d : ℕ} (p : Fin d → ℝ) : Continuous (laplaceTest p) := by
  unfold laplaceTest
  simp only [dotProduct]
  fun_prop

private theorem continuous_dotProduct_mul_laplaceTest {d : ℕ} (p w : Fin d → ℝ) :
    Continuous fun x => (w ⬝ᵥ x) * laplaceTest p x := by
  unfold laplaceTest
  simp only [dotProduct]
  fun_prop

private theorem grad_smul {d : ℕ} (ν : Measure (Fin d → ℝ)) (p : Fin d → ℝ) (c : ℝ)
    (w : Fin d → ℝ) :
    grad ν p (c • w) = c * grad ν p w := by
  rw [grad, grad, ← integral_const_mul]
  congr 1
  funext x
  rw [smul_dotProduct, smul_eq_mul]
  ring

section Measure

variable {d : ℕ} {ν : Measure (Fin d → ℝ)} [IsProbabilityMeasure ν]

private theorem integrable_laplaceTest (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) {p : Fin d → ℝ}
    (hp : ∀ i, 0 ≤ p i) : Integrable (laplaceTest p) ν := by
  refine Integrable.of_bound (continuous_laplaceTest p).aestronglyMeasurable 1 ?_
  filter_upwards [hν] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (laplaceTest_pos p x)]
  exact laplaceTest_le_one hp hx

private theorem integrable_grad (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) {p : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hp : ∀ i, δ ≤ p i) (w : Fin d → ℝ) :
    Integrable (fun x => (w ⬝ᵥ x) * laplaceTest p x) ν := by
  refine Integrable.of_bound (continuous_dotProduct_mul_laplaceTest p w).aestronglyMeasurable
    (‖w‖ / δ) ?_
  filter_upwards [hν] with x hx
  rw [Real.norm_eq_abs]
  exact abs_dotProduct_mul_laplaceTest_le w hδ hp hx

private theorem abs_grad_le (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) {p : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hp : ∀ i, δ ≤ p i) (w : Fin d → ℝ) : |grad ν p w| ≤ ‖w‖ / δ := by
  have h : ∀ᵐ x ∂ν, ‖(w ⬝ᵥ x) * laplaceTest p x‖ ≤ ‖w‖ / δ := by
    filter_upwards [hν] with x hx
    rw [Real.norm_eq_abs]
    exact abs_dotProduct_mul_laplaceTest_le w hδ hp hx
  have := norm_integral_le_of_norm_le_const h
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

private theorem grad_sub (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) {p : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hp : ∀ i, δ ≤ p i) (w₁ w₂ : Fin d → ℝ) :
    grad ν p w₁ - grad ν p w₂ = grad ν p (w₁ - w₂) := by
  rw [grad, grad, grad, ← integral_sub (integrable_grad hν hδ hp w₁)
    (integrable_grad hν hδ hp w₂)]
  congr 1
  funext x
  rw [sub_dotProduct]
  ring

-- The integrated second-order Taylor bound.
private theorem abs_lap_taylor_le (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) {p q : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hp : ∀ i, δ ≤ p i) (hq : ∀ i, δ ≤ q i) :
    |lap ν q - lap ν p + grad ν p (q - p)| ≤ ‖q - p‖ ^ 2 * (2 / δ ^ 2) := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => hδ.le.trans (hp i)
  have hq0 : ∀ i, 0 ≤ q i := fun i => hδ.le.trans (hq i)
  have heq : lap ν q - lap ν p + grad ν p (q - p) =
      ∫ x, (laplaceTest q x - laplaceTest p x + ((q - p) ⬝ᵥ x) * laplaceTest p x) ∂ν := by
    have h1 := integrable_laplaceTest hν hq0
    have h2 := integrable_laplaceTest hν hp0
    have h12 : Integrable (fun x => laplaceTest q x - laplaceTest p x) ν := h1.sub h2
    rw [lap, lap, grad, ← integral_sub h1 h2, ← integral_add h12 (integrable_grad hν hδ hp _)]
  have h : ∀ᵐ x ∂ν, ‖laplaceTest q x - laplaceTest p x + ((q - p) ⬝ᵥ x) * laplaceTest p x‖ ≤
      ‖q - p‖ ^ 2 * (2 / δ ^ 2) := by
    filter_upwards [hν] with x hx
    rw [Real.norm_eq_abs]
    exact abs_laplaceTest_taylor_le hδ hp hq hx
  have := norm_integral_le_of_norm_le_const h
  rwa [probReal_univ, mul_one, Real.norm_eq_abs, ← heq] at this

end Measure

/-! ### The Laplace transform given survival -/

/-- The set `{x | 0 < ∑ᵢ xᵢ}` of states with a positive total mass. -/
private theorem measurableSet_survival {d : ℕ} :
    MeasurableSet {x : Fin d → ℝ | 0 < ∑ i, x i} :=
  measurableSet_lt measurable_const (by fun_prop)

private theorem survivalLaplace_eq {d : ℕ} (ν : Measure (Fin d → ℝ)) (φ : Fin d → ℝ) :
    survivalLaplace ν φ = (ν {x | 0 < ∑ i, x i}).toReal⁻¹ *
      ∫ x in {x | 0 < ∑ i, x i}, laplaceTest φ x ∂ν := by
  rw [survivalLaplace, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul]

-- On `ℝ_+^d` the extinct states are the point `0`, where every test function is `1`.
private theorem eq_zero_of_sum_nonpos {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : x ∈ {x : Fin d → ℝ | 0 < ∑ i, x i}ᶜ) : ∀ i, x i = 0 := by
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at h
  have h0 : ∑ i, x i = 0 := le_antisymm h (Finset.sum_nonneg fun i _ => hx i)
  intro i
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).1 h0 i (Finset.mem_univ i)

-- The mass of the extinct states is the limit of the Laplace transform at `(n + 1) • 1`.
private theorem tendsto_lap_extinct {d : ℕ} {ν : Measure (Fin d → ℝ)} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) :
    Tendsto (fun n : ℕ => lap ν (fun _ => (n : ℝ) + 1)) atTop
      (𝓝 (ν.real {x : Fin d → ℝ | 0 < ∑ i, x i}ᶜ)) := by
  rw [← integral_indicator_one measurableSet_survival.compl]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (continuous_laplaceTest _).aestronglyMeasurable) (integrable_const 1)
    (fun n => ?_) ?_
  · filter_upwards [hν] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (laplaceTest_pos _ x)]
    exact laplaceTest_le_one (fun _ => by positivity) hx
  · filter_upwards [hν] with x hx
    have hdot : ∀ n : ℕ, (fun _ : Fin d => (n : ℝ) + 1) ⬝ᵥ x = ((n : ℝ) + 1) * ∑ i, x i := by
      intro n
      rw [dotProduct, Finset.mul_sum]
    by_cases hS : x ∈ {x : Fin d → ℝ | 0 < ∑ i, x i}ᶜ
    · have h0 := eq_zero_of_sum_nonpos hx hS
      rw [indicator_of_mem hS]
      have : ∀ n : ℕ, laplaceTest (fun _ : Fin d => (n : ℝ) + 1) x = 1 := by
        intro n
        rw [laplaceTest, hdot, Finset.sum_eq_zero fun i _ => h0 i]
        simp
      simp only [this, Pi.one_apply]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem hS]
      simp only [mem_compl_iff, not_not, mem_ofPred_eq] at hS
      simp only [laplaceTest, hdot]
      refine Real.tendsto_exp_atBot.comp ?_
      refine tendsto_neg_atTop_atBot.comp ?_
      refine Tendsto.atTop_mul_const hS ?_
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private theorem setIntegral_survival_eq {d : ℕ} {ν : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i) {φ : Fin d → ℝ}
    (hφ : ∀ i, 0 < φ i) :
    ∫ x in {x | 0 < ∑ i, x i}, laplaceTest φ x ∂ν =
      lap ν φ - ν.real {x : Fin d → ℝ | 0 < ∑ i, x i}ᶜ := by
  have h := integral_add_compl measurableSet_survival
    (integrable_laplaceTest hν fun i => (hφ i).le)
  have hc : ∫ x in {x : Fin d → ℝ | 0 < ∑ i, x i}ᶜ, laplaceTest φ x ∂ν =
      ∫ x in {x : Fin d → ℝ | 0 < ∑ i, x i}ᶜ, (1 : ℝ) ∂ν := by
    refine setIntegral_congr_ae measurableSet_survival.compl ?_
    filter_upwards [hν] with x hx hS
    have h0 := eq_zero_of_sum_nonpos hx hS
    rw [laplaceTest, dotProduct, Finset.sum_eq_zero fun i _ => by rw [h0 i, mul_zero]]
    simp
  rw [hc, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [lap, ← h]
  ring

-- The Laplace transform given survival is determined by the Laplace transform.
private theorem survivalLaplace_eq_of_lap_eq {d : ℕ} {ν₁ ν₂ : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : ∀ᵐ x ∂ν₁, ∀ i, 0 ≤ x i) (h₂ : ∀ᵐ x ∂ν₂, ∀ i, 0 ≤ x i)
    (h : ∀ φ : Fin d → ℝ, (∀ i, 0 < φ i) → lap ν₁ φ = lap ν₂ φ) {φ : Fin d → ℝ}
    (hφ : ∀ i, 0 < φ i) : survivalLaplace ν₁ φ = survivalLaplace ν₂ φ := by
  have hext : ν₁.real {x : Fin d → ℝ | 0 < ∑ i, x i}ᶜ =
      ν₂.real {x : Fin d → ℝ | 0 < ∑ i, x i}ᶜ := by
    refine tendsto_nhds_unique (tendsto_lap_extinct h₁) ?_
    have : (fun n : ℕ => lap ν₁ (fun _ => (n : ℝ) + 1)) =
        fun n : ℕ => lap ν₂ (fun _ => (n : ℝ) + 1) :=
      funext fun n => h _ fun _ => by positivity
    rw [this]
    exact tendsto_lap_extinct h₂
  have hsurv : (ν₁ {x : Fin d → ℝ | 0 < ∑ i, x i}).toReal =
      (ν₂ {x : Fin d → ℝ | 0 < ∑ i, x i}).toReal := by
    rw [← measureReal_def, ← measureReal_def, ← compl_compl {x : Fin d → ℝ | 0 < ∑ i, x i},
      probReal_compl_eq_one_sub measurableSet_survival.compl,
      probReal_compl_eq_one_sub measurableSet_survival.compl, hext]
  rw [survivalLaplace_eq, survivalLaplace_eq, setIntegral_survival_eq h₁ hφ,
    setIntegral_survival_eq h₂ hφ, hsurv, hext, h φ hφ]

/-! ### Scaling -/

-- The pushforward of the forward equation along `x ↦ c • x`, with time slowed by `c`.
private theorem solvesForwardEquation_scale {d : ℕ} {b r : ℝ} {γ : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {μ : ℝ → Measure (Fin d → ℝ)} (hμ : SolvesForwardEquation b r γ x₀ μ)
    {c : ℝ} (hc : 0 < c) :
    SolvesForwardEquation b (r / c) (c⁻¹ • γ) (c • x₀)
      (fun t => (μ (t / c)).map (c • ·)) where
  isProbabilityMeasure t ht := by
    have := hμ.isProbabilityMeasure (t / c) (div_nonneg ht hc.le)
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const_smul c).aemeasurable).2 this
  ae_nonneg t ht := by
    have hm : MeasurableSet {y : Fin d → ℝ | ∀ i, 0 ≤ y i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    rw [ae_map_iff (measurable_const_smul c).aemeasurable hm]
    filter_upwards [hμ.ae_nonneg (t / c) (div_nonneg ht hc.le)] with x hx i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc.le (hx i)
  initial := by
    simp only [zero_div, hμ.initial]
    exact Measure.map_dirac' (measurable_const_smul c) x₀
  hasDerivWithinAt φ hφ t ht := by
    have hcφ : ∀ i, 0 < (c • φ) i := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_pos hc (hφ i)
    have hlap : ∀ s, ∫ x, laplaceTest φ x ∂((μ (s / c)).map (c • ·)) =
        ∫ x, laplaceTest (c • φ) x ∂(μ (s / c)) := by
      intro s
      rw [integral_map (measurable_const_smul c).aemeasurable
        (continuous_laplaceTest φ).aestronglyMeasurable]
      congr 1
      funext x
      rw [laplaceTest, laplaceTest, dotProduct_smul, smul_dotProduct]
    have hgen : Continuous (generator b (r / c) (c⁻¹ • γ) (laplaceTest φ)) := by
      rw [funext (generator_laplaceTest b (r / c) (c⁻¹ • γ) φ)]
      exact (by unfold laplaceTest; simp only [dotProduct]; fun_prop)
    have h1 := hμ.hasDerivWithinAt (c • φ) hcφ (t / c) (div_nonneg ht hc.le)
    have h2 : HasDerivWithinAt (fun s : ℝ => s / c) (1 / c) (Ici 0) t :=
      ((hasDerivAt_id t).div_const c).hasDerivWithinAt
    have h3 := h1.comp t h2 (fun s hs => div_nonneg hs hc.le)
    rw [show (fun s => ∫ x, laplaceTest φ x ∂((μ (s / c)).map (c • ·))) =
      (fun s => ∫ x, laplaceTest (c • φ) x ∂μ s) ∘ (fun s : ℝ => s / c) from funext hlap]
    convert h3 using 1
    rw [integral_map (measurable_const_smul c).aemeasurable hgen.aestronglyMeasurable,
      ← integral_mul_const]
    congr 1
    funext x
    have hψ : branchingMechanism b r γ (c • φ) =
        (c ^ 2) • branchingMechanism b (r / c) (c⁻¹ • γ) φ := by
      funext j
      simp only [branchingMechanism, Pi.smul_apply, smul_eq_mul, mulVec_smul, smul_mulVec]
      field_simp
    rw [generator_laplaceTest, generator_laplaceTest, hψ, laplaceTest, laplaceTest,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul]
    field_simp


private theorem survivalLaplace_map_smul {d : ℕ} (ν : Measure (Fin d → ℝ)) {c : ℝ} (hc : 0 < c)
    (φ : Fin d → ℝ) :
    survivalLaplace (ν.map (c • ·)) (fun i => φ i / c) = survivalLaplace ν φ := by
  have hm : Measurable fun x : Fin d → ℝ => c • x := measurable_const_smul c
  have hpre : (fun x : Fin d → ℝ => c • x) ⁻¹' {x | 0 < ∑ i, x i} = {x | 0 < ∑ i, x i} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    constructor
    · intro h
      by_contra h'
      have := not_lt.1 h'
      nlinarith
    · intro h
      exact mul_pos hc h
  rw [survivalLaplace_eq, survivalLaplace_eq, Measure.map_apply hm measurableSet_survival, hpre,
    setIntegral_map measurableSet_survival (continuous_laplaceTest _).aestronglyMeasurable
      hm.aemeasurable, hpre]
  congr 2
  funext x
  rw [laplaceTest, laplaceTest]
  congr 2
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp

/-! ### The forward equation along a characteristic -/

section Forward

variable {d : ℕ} {b r : ℝ} {γ : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ}
  {μ : ℝ → Measure (Fin d → ℝ)}

private theorem hasDerivWithinAt_lap (hμ : SolvesForwardEquation b r γ x₀ μ) {p : Fin d → ℝ}
    (hp : ∀ i, 0 < p i) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun s => lap (μ s) p) (grad (μ s) p (branchingMechanism b r γ p))
      (Ici 0) s := by
  have h := hμ.hasDerivWithinAt p hp s hs
  have heq : ∫ x, generator b r γ (laplaceTest p) x ∂μ s =
      grad (μ s) p (branchingMechanism b r γ p) := by
    rw [grad]
    congr 1
    funext x
    rw [generator_laplaceTest, dotProduct_comm]
  rw [← heq]
  exact h

-- The derivative of the Laplace transform in `φ` is continuous in time, as a uniform limit of
-- difference quotients.
private theorem continuousWithinAt_grad (hμ : SolvesForwardEquation b r γ x₀ μ)
    {p : Fin d → ℝ} (hp : ∀ i, 0 < p i) (w : Fin d → ℝ) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    ContinuousWithinAt (fun s => grad (μ s) p w) (Ici 0) s₀ := by
  obtain ⟨δ', hδ', hpδ'⟩ := exists_pos_le hp
  have hδ : 0 < δ' / 2 := by positivity
  have hpδ : ∀ i, δ' / 2 ≤ p i := fun i => by linarith [hpδ' i]
  have hC : 0 ≤ ‖w‖ ^ 2 * (2 / (δ' / 2) ^ 2) := by positivity
  refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt (mem_Ici.2 hs₀) ?_
  intro u hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨h, hh, hhw, hhC⟩ : ∃ h : ℝ, 0 < h ∧ h * ‖w‖ ≤ δ' / 2 ∧
      h * (‖w‖ ^ 2 * (2 / (δ' / 2) ^ 2)) < ε := by
    refine ⟨min (δ' / 2 / (‖w‖ + 1)) (ε / (2 * (‖w‖ ^ 2 * (2 / (δ' / 2) ^ 2) + 1))),
      lt_min (by positivity) (by positivity), ?_, ?_⟩
    · calc min (δ' / 2 / (‖w‖ + 1)) _ * ‖w‖ ≤ δ' / 2 / (‖w‖ + 1) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg w)
        _ ≤ δ' / 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg w]
    · calc min _ (ε / (2 * (‖w‖ ^ 2 * (2 / (δ' / 2) ^ 2) + 1))) *
            (‖w‖ ^ 2 * (2 / (δ' / 2) ^ 2)) ≤
            ε / (2 * (‖w‖ ^ 2 * (2 / (δ' / 2) ^ 2) + 1)) * (‖w‖ ^ 2 * (2 / (δ' / 2) ^ 2)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hC
        _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
  have hqδ : ∀ i, δ' / 2 ≤ (p + h • w) i := by
    intro i
    have hwi : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i
    have h1 : -(h * ‖w‖) ≤ h * w i := by
      have := neg_abs_le (w i)
      nlinarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hpδ' i]
  have hq : ∀ i, 0 < (p + h • w) i := fun i => hδ.trans_le (hqδ i)
  refine ⟨Ici 0, self_mem_nhdsWithin, fun s => (lap (μ s) p - lap (μ s) (p + h • w)) / h, ?_, ?_⟩
  · exact (((hasDerivWithinAt_lap hμ hp hs₀).continuousWithinAt).sub
      ((hasDerivWithinAt_lap hμ hq hs₀).continuousWithinAt)).div_const h
  · intro s hs
    apply hεu
    have := hμ.isProbabilityMeasure s hs
    have hT := abs_lap_taylor_le (hμ.ae_nonneg s hs) hδ hpδ hqδ
    rw [add_sub_cancel_left, grad_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hT
    rw [Real.dist_eq]
    have heq : grad (μ s) p w - (lap (μ s) p - lap (μ s) (p + h • w)) / h =
        (lap (μ s) (p + h • w) - lap (μ s) p + h * grad (μ s) p w) / h := by
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos hh, div_lt_iff₀ hh]
    calc _ ≤ (h * ‖w‖) ^ 2 * (2 / (δ' / 2) ^ 2) := hT
      _ = h * (‖w‖ ^ 2 * (2 / (δ' / 2) ^ 2)) * h := by ring
      _ < ε * h := by nlinarith

-- Along a characteristic `v' = ψ(v)`, the Laplace transform `∫ e^{-v(s)·x} dμ_s` is constant.
private theorem hasDerivWithinAt_lap_characteristic (hμ : SolvesForwardEquation b r γ x₀ μ)
    {T : ℝ} {v : ℝ → Fin d → ℝ} (hpos : ∀ s ∈ Icc 0 T, ∀ i, 0 < v s i)
    (hv : ∀ s ∈ Icc 0 T, HasDerivWithinAt v (branchingMechanism b r γ (v s)) (Icc 0 T) s)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => lap (μ s) (v s)) 0 (Icc 0 T) s := by
  obtain ⟨δ', hδ', hpδ'⟩ := exists_pos_le (hpos s hs)
  have hδ : 0 < δ' / 2 := by positivity
  have hpδ : ∀ i, δ' / 2 ≤ v s i := fun i => by linarith [hpδ' i]
  have hvs := hv s hs
  have hev0 : ∀ᶠ s' in 𝓝[Icc 0 T] s, 0 ≤ s' :=
    eventually_nhdsWithin_of_forall fun s' hs' => hs'.1
  have hevδ : ∀ᶠ s' in 𝓝[Icc 0 T] s, ∀ i, δ' / 2 ≤ v s' i := by
    filter_upwards [Filter.Tendsto.eventually_mem hvs.continuousWithinAt
      (Metric.ball_mem_nhds (v s) hδ)] with s' hs' i
    have h1 : |v s' i - v s i| < δ' / 2 := by
      have := (dist_le_pi_dist (v s') (v s) i).trans_lt (Metric.mem_ball.1 hs')
      rwa [Real.dist_eq] at this
    have h2 := (abs_lt.1 h1).1
    linarith [hpδ' i]
  have hD : (fun s' => lap (μ s') (v s) - lap (μ s) (v s) -
      (s' - s) * grad (μ s) (v s) (branchingMechanism b r γ (v s))) =o[𝓝[Icc 0 T] s]
      (fun s' => s' - s) := by
    have := (hasDerivWithinAt_lap hμ (hpos s hs) hs.1).mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
    rw [hasDerivWithinAt_iff_isLittleO] at this
    simpa only [smul_eq_mul] using this
  have hC : (fun s' => (s' - s) * (grad (μ s) (v s) (branchingMechanism b r γ (v s)) -
      grad (μ s') (v s) (branchingMechanism b r γ (v s)))) =o[𝓝[Icc 0 T] s]
      (fun s' => s' - s) := by
    have hcont := (continuousWithinAt_grad hμ (hpos s hs) (branchingMechanism b r γ (v s))
      hs.1).mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
    have ht : Tendsto (fun s' => grad (μ s) (v s) (branchingMechanism b r γ (v s)) -
        grad (μ s') (v s) (branchingMechanism b r γ (v s))) (𝓝[Icc 0 T] s) (𝓝 0) := by
      have := (tendsto_const_nhds (x := grad (μ s) (v s) (branchingMechanism b r γ (v s)))).sub
        hcont
      simpa using this
    have := (isBigO_refl (fun s' => s' - s) (𝓝[Icc 0 T] s)).mul_isLittleO
      ((isLittleO_one_iff ℝ).2 ht)
    simpa only [mul_one] using this
  have hR := hvs
  rw [hasDerivWithinAt_iff_isLittleO] at hR
  have hB : (fun s' => grad (μ s') (v s) (v s' - v s - (s' - s) • branchingMechanism b r γ (v s)))
      =o[𝓝[Icc 0 T] s] (fun s' => s' - s) := by
    refine IsBigO.trans_isLittleO ?_ hR
    refine IsBigO.of_bound (1 / (δ' / 2)) ?_
    filter_upwards [hev0] with s' hs'
    have := hμ.isProbabilityMeasure s' hs'
    have h := abs_grad_le (hμ.ae_nonneg s' hs') hδ hpδ
      (v s' - v s - (s' - s) • branchingMechanism b r γ (v s))
    rw [Real.norm_eq_abs]
    calc _ ≤ _ := h
      _ = 1 / (δ' / 2) * ‖v s' - v s - (s' - s) • branchingMechanism b r γ (v s)‖ := by ring
  have hO := hvs.hasFDerivWithinAt.isBigO_sub
  have ho : (fun s' => v s' - v s) =o[𝓝[Icc 0 T] s] (fun _ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    exact tendsto_sub_nhds_zero_iff.2 hvs.continuousWithinAt
  have hsq : (fun s' => ‖v s' - v s‖ * ‖v s' - v s‖) =o[𝓝[Icc 0 T] s] (fun s' => s' - s) := by
    have := hO.norm_left.mul_isLittleO ho.norm_left
    simpa only [mul_one] using this
  have hA : (fun s' => lap (μ s') (v s') - lap (μ s') (v s) + grad (μ s') (v s) (v s' - v s))
      =o[𝓝[Icc 0 T] s] (fun s' => s' - s) := by
    refine IsBigO.trans_isLittleO ?_ hsq
    refine IsBigO.of_bound (2 / (δ' / 2) ^ 2) ?_
    filter_upwards [hev0, hevδ] with s' hs' hδs'
    have := hμ.isProbabilityMeasure s' hs'
    have h := abs_lap_taylor_le (hμ.ae_nonneg s' hs') hδ hpδ hδs'
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖v s' - v s‖ * ‖v s' - v s‖)]
    calc _ ≤ _ := h
      _ = 2 / (δ' / 2) ^ 2 * (‖v s' - v s‖ * ‖v s' - v s‖) := by ring
  rw [hasDerivWithinAt_iff_isLittleO]
  refine (((hA.sub hB).add hC).add hD).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev0] with s' hs'
  have := hμ.isProbabilityMeasure s' hs'
  have h1 := grad_sub (hμ.ae_nonneg s' hs') hδ hpδ (v s' - v s)
    (v s' - v s - (s' - s) • branchingMechanism b r γ (v s))
  rw [sub_sub_cancel, grad_smul] at h1
  simp only [smul_zero, sub_zero]
  linear_combination h1

private theorem lap_characteristic (hμ : SolvesForwardEquation b r γ x₀ μ) {T : ℝ}
    (hT : 0 ≤ T) {v : ℝ → Fin d → ℝ} (hpos : ∀ s ∈ Icc 0 T, ∀ i, 0 < v s i)
    (hv : ∀ s ∈ Icc 0 T, HasDerivWithinAt v (branchingMechanism b r γ (v s)) (Icc 0 T) s) :
    lap (μ T) (v T) = laplaceTest (v 0) x₀ := by
  have hF : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => lap (μ s) (v s)) 0 (Icc 0 T) s :=
    fun s hs => hasDerivWithinAt_lap_characteristic hμ hpos hv hs
  have hconst := constant_of_has_deriv_right_zero (f := fun s => lap (μ s) (v s))
    (fun s hs => (hF s hs).continuousWithinAt)
    (fun s hs => (hF s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))) T ⟨hT, le_rfl⟩
  rw [hconst, lap, hμ.initial, integral_dirac]

end Forward

/-! ### Existence of the characteristics -/

/-- Clamp to the box `[0, M]^d` for `M ≥ 0`; return the zero vector otherwise. -/
private noncomputable def clampBox {d : ℕ} (M : ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i => max 0 (min (u i) M)

private theorem clampBox_mem {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (u : Fin d → ℝ) (i : Fin d) :
    0 ≤ clampBox M u i ∧ clampBox M u i ≤ M :=
  ⟨le_max_left _ _, max_le hM (min_le_right _ _)⟩

private theorem clampBox_eq {d : ℕ} {M : ℝ} {u : Fin d → ℝ} (h0 : ∀ i, 0 ≤ u i)
    (hM : ∀ i, u i ≤ M) : clampBox M u = u := by
  funext i
  simp only [clampBox, min_eq_left (hM i), max_eq_right (h0 i)]

private theorem lipschitzWith_clampBox {d : ℕ} (M : ℝ) : LipschitzWith 1 (clampBox (d := d) M) := by
  refine LipschitzWith.of_dist_le_mul fun u u' => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  refine le_trans ?_ (dist_le_pi_dist u u' i)
  simp only [clampBox, Real.dist_eq]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self M, abs_zero]
  exact max_le le_rfl (abs_nonneg _)

private theorem mutationRateMatrix_mulVec {d : ℕ} (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (j : Fin d) :
    (mutationRateMatrix θ P *ᵥ u) j = θ / 2 * ((P *ᵥ u) j - u j) := by
  simp only [mutationRateMatrix, smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]

private theorem mulVec_nonneg_le {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) {u : Fin d → ℝ} {M : ℝ} (h0 : ∀ i, 0 ≤ u i)
    (hM : ∀ i, u i ≤ M) (j : Fin d) : 0 ≤ (P *ᵥ u) j ∧ (P *ᵥ u) j ≤ M := by
  constructor
  · change 0 ≤ ∑ i, P j i * u i
    exact Finset.sum_nonneg fun i _ => mul_nonneg (nonneg_of_mem_rowStochastic hP) (h0 i)
  · calc (P *ᵥ u) j = ∑ i, P j i * u i := rfl
      _ ≤ ∑ i, P j i * M := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hM i) (nonneg_of_mem_rowStochastic hP)
      _ = M := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP j, one_mul]

-- The backward characteristic from `φ` at time `T`: `v' = ψ(v)` on `[0, T]`, `v(T) = φ`, with
-- `v > 0`. It is the time reversal of a solution of `u' = -ψ(u)`, `u(0) = φ`, which stays in
-- the box `(0, M]^d` by barrier arguments.
private theorem exists_characteristic {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) {b r θ : ℝ} (hb : 0 < b) (hθ : 0 ≤ θ) {T : ℝ}
    (hT : 0 ≤ T) {φ : Fin d → ℝ} (hφ : ∀ i, 0 < φ i) :
    ∃ v : ℝ → Fin d → ℝ, v T = φ ∧ (∀ s ∈ Icc 0 T, ∀ i, 0 < v s i) ∧
      ∀ s ∈ Icc 0 T, HasDerivWithinAt v
        (branchingMechanism b r (mutationRateMatrix θ P) (v s)) (Icc 0 T) s := by
  set ψ := branchingMechanism b r (mutationRateMatrix θ P) with hψ
  set M := ‖φ‖ + |r| / b + 1 with hM_def
  have hM0 : 0 < M := by positivity
  have hφM : ∀ i, φ i ≤ M := fun i => by
    have h1 : |φ i| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm φ i
    have h2 : 0 ≤ |r| / b := by positivity
    linarith [le_abs_self (φ i)]
  have hbM : r < b * M := by
    have : b * M = b * ‖φ‖ + |r| + b := by rw [hM_def]; field_simp
    rw [this]
    nlinarith [le_abs_self r, norm_nonneg φ]
  set f : (Fin d → ℝ) → (Fin d → ℝ) := fun u => -ψ (clampBox M u) with hf
  have hbox : IsCompact (Icc (0 : Fin d → ℝ) (fun _ => M)) := isCompact_Icc
  have hconv : Convex ℝ (Icc (0 : Fin d → ℝ) (fun _ => M)) := convex_Icc _ _
  have hψd : ContDiff ℝ 1 ψ := by
    rw [hψ]
    unfold branchingMechanism
    simp only [mulVec, dotProduct]
    fun_prop
  obtain ⟨K, hK⟩ := hψd.contDiffOn.exists_lipschitzOnWith one_ne_zero hconv hbox
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hψd.continuous.continuousOn
  have hmaps : ∀ u, clampBox M u ∈ Icc (0 : Fin d → ℝ) (fun _ => M) := fun u =>
    ⟨fun i => (clampBox_mem hM0.le u i).1, fun i => (clampBox_mem hM0.le u i).2⟩
  have h1 : LipschitzOnWith (K * 1) (ψ ∘ clampBox M) univ :=
    hK.comp (lipschitzWith_clampBox M).lipschitzOnWith (fun u _ => hmaps u)
  have hfL : LipschitzOnWith (K * 1) f univ := fun x hx y hy => by
    simpa [hf, edist_neg_neg] using h1 hx hy
  have hfC : ∀ u, ‖f u‖ ≤ C.toNNReal := fun u => by
    rw [hf, norm_neg]
    exact (hC _ (hmaps u)).trans (Real.le_coe_toNNReal C)
  have hPL : IsPicardLindelof (fun _ => f) (tmin := 0) (tmax := T) ⟨0, left_mem_Icc.2 hT⟩ φ
      (C.toNNReal * T.toNNReal) 0 C.toNNReal (K * 1) := by
    apply IsPicardLindelof.of_time_independent
    · intro u _
      exact hfC u
    · exact hfL.mono (subset_univ _)
    · rw [NNReal.coe_mul, Real.coe_toNNReal _ hT]
      simp [hT]
  obtain ⟨u, hu0, hu⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hu0' : u 0 = φ := hu0
  have hu' : ∀ τ ∈ Icc 0 T, ∀ j, HasDerivWithinAt (fun τ => u τ j) (f (u τ) j) (Icc 0 T) τ :=
    fun τ hτ j => hasDerivWithinAt_pi.1 (hu τ hτ) j
  have hucont : ∀ j, ContinuousOn (fun τ => u τ j) (Icc 0 T) :=
    fun j τ hτ => (hu' τ hτ j).continuousWithinAt
  have huIci : ∀ j, ∀ τ ∈ Ico 0 T, HasDerivWithinAt (fun τ => u τ j) (f (u τ) j) (Ici τ) τ :=
    fun j τ hτ => (hu' τ (Ico_subset_Icc_self hτ) j).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc_left hτ.1))
  have hfj : ∀ w j, f w j = -(b * clampBox M w j ^ 2) + r * clampBox M w j +
      θ / 2 * ((P *ᵥ clampBox M w) j - clampBox M w j) := by
    intro w j
    simp only [hf, hψ, branchingMechanism, Pi.neg_apply, mutationRateMatrix_mulVec]
    ring
  have hup : ∀ j, ∀ τ ∈ Icc 0 T, u τ j ≤ M := by
    intro j
    refine image_le_of_deriv_right_lt_deriv_boundary (hucont j) (huIci j)
      (B := fun _ => M) (B' := fun _ => 0) ?_ (fun _ => hasDerivAt_const _ _) ?_
    · show u 0 j ≤ M
      rw [hu0']
      exact hφM j
    · intro τ _ hτM
      rw [hfj]
      have hcj : clampBox M (u τ) j = M := by simp [clampBox, hτM, hM0.le]
      have hPc := (mulVec_nonneg_le hP (fun i => (clampBox_mem hM0.le (u τ) i).1)
        (fun i => (clampBox_mem hM0.le (u τ) i).2) j).2
      rw [hcj]
      nlinarith [mul_pos hM0 (sub_pos.2 hbM), mul_nonneg hθ (sub_nonneg.2 hPc)]
  set k := 2 * (|r| + θ / 2 + b * M + 1) with hk
  have hlow : ∀ j, ∀ τ ∈ Icc 0 T, φ j / 2 * Real.exp (-k * τ) ≤ u τ j := by
    intro j
    refine image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun τ => φ j / 2 * Real.exp (-k * τ))
      (f' := fun τ => -k * (φ j / 2 * Real.exp (-k * τ))) (by fun_prop) ?_ ?_ (hucont j)
      (huIci j) ?_
    · intro τ _
      have := (((hasDerivAt_id' τ).const_mul (-k)).exp.const_mul (φ j / 2)).hasDerivWithinAt
        (s := Ici τ)
      convert this using 1
      ring
    · simp only [mul_zero, Real.exp_zero, mul_one]
      rw [hu0']
      linarith [hφ j]
    · intro τ _ heq
      rw [hfj, heq]
      have hupos : 0 < u τ j := by
        rw [← heq]
        have := hφ j
        positivity
      have hc0 : 0 ≤ clampBox M (u τ) j := (clampBox_mem hM0.le (u τ) j).1
      have hcM : clampBox M (u τ) j ≤ M := (clampBox_mem hM0.le (u τ) j).2
      have hcu : clampBox M (u τ) j ≤ u τ j := max_le hupos.le (min_le_left _ _)
      have hPc := (mulVec_nonneg_le hP (fun i => (clampBox_mem hM0.le (u τ) i).1)
        (fun i => (clampBox_mem hM0.le (u τ) i).2) j).1
      rw [hk]
      nlinarith [mul_nonneg (mul_nonneg hb.le hc0) (sub_nonneg.2 hcM),
        mul_nonneg (by linarith [neg_abs_le r] : 0 ≤ r + |r|) hc0, mul_nonneg hθ hPc,
        mul_nonneg (by positivity : 0 ≤ |r| + θ / 2 + b * M) (sub_nonneg.2 hcu),
        mul_pos (by positivity : 0 < |r| + θ / 2 + b * M + 2) hupos]
  have hupos : ∀ τ ∈ Icc 0 T, ∀ i, 0 < u τ i := fun τ hτ i =>
    lt_of_lt_of_le (by have := hφ i; positivity) (hlow i τ hτ)
  have hin : ∀ τ ∈ Icc 0 T, clampBox M (u τ) = u τ := fun τ hτ =>
    clampBox_eq (fun i => (hupos τ hτ i).le) (fun i => hup i τ hτ)
  have hmem : ∀ s ∈ Icc 0 T, T - s ∈ Icc 0 T := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s => u (T - s), by simp [hu0'], fun s hs i => hupos _ (hmem s hs) i,
    fun s hs => ?_⟩
  have h3 := (hu (T - s) (hmem s hs)).scomp s
    (((hasDerivAt_id' s).const_sub T).hasDerivWithinAt (s := Icc 0 T)) (fun s' hs' => hmem s' hs')
  have hval : (-1 : ℝ) • f (u (T - s)) = ψ (u (T - s)) := by
    rw [hf]
    simp only [hin (T - s) (hmem s hs), neg_smul, one_smul, neg_neg]
  rw [hval] at h3
  exact h3

-- Two solutions of the forward equation with the same parameters and starting point have the
-- same Laplace transforms given survival.
private theorem survivalLaplace_eq_of_solves {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) {b r θ : ℝ} (hb : 0 < b) (hθ : 0 ≤ θ) {x₀ : Fin d → ℝ}
    {μ₁ μ₂ : ℝ → Measure (Fin d → ℝ)}
    (h₁ : SolvesForwardEquation b r (mutationRateMatrix θ P) x₀ μ₁)
    (h₂ : SolvesForwardEquation b r (mutationRateMatrix θ P) x₀ μ₂)
    {t : ℝ} (ht : 0 ≤ t) {φ : Fin d → ℝ} (hφ : ∀ i, 0 < φ i) :
    survivalLaplace (μ₁ t) φ = survivalLaplace (μ₂ t) φ := by
  have := h₁.isProbabilityMeasure t ht
  have := h₂.isProbabilityMeasure t ht
  refine survivalLaplace_eq_of_lap_eq (h₁.ae_nonneg t ht) (h₂.ae_nonneg t ht) (fun ψ hψ => ?_) hφ
  obtain ⟨v, hvt, hpos, hv⟩ := exists_characteristic hP hb hθ ht hψ
  rw [← hvt, lap_characteristic h₁ ht hpos hv, lap_characteristic h₂ ht hpos hv]

/-! ### The reduction -/

/-- **Reduction of the subcritical quasi-stationary law to `α = -1/2`** (Burden and Griffiths
2023, Section 5.1, numbered as in arXiv:2107.13197v3). Let `P` be a stochastic `d × d` matrix
(`Matrix.rowStochastic`). Let `x₀ᵢ ≥ 0` with `∑ᵢ x₀ᵢ = 1`. For the Malthusian growth parameter
`α < 0` and the overall mutation rate `θ > 0`, let `μ` be a family of measures that solves the
Kolmogorov forward equation (`SolvesForwardEquation`) of the neutral multitype Feller diffusion
with diffusion coefficient `1/2`, growth parameter `α` and mutation rate matrix `γ = ½ θ (P - 1)`
(`mutationRateMatrix θ P`), started at `x₀`, on the exponentials `f(x) = e^{-φ·x}`. Fix `φ` with
`φᵢ > 0` for all `i`, and suppose that the Laplace transform at `φ` of `μ t` conditioned on a
positive total mass (`survivalLaplace`) tends to `ζ` as `t → ∞`. Let `μ'` be a family of measures
that solves the forward equation with diffusion coefficient `1/2`, growth parameter `-1/2` and
mutation rate matrix `γ̃ = ½ θ̃ (P - 1)` for the rescaled rate `θ̃ = θ / (2|α|)`, started at the
rescaled point `2|α| · x₀`, and suppose that the Laplace transform at the rescaled vector
`φ̃ = φ / (2|α|)` of `μ' t` conditioned on a positive total mass tends to `ζ'` as `t → ∞`. Then

`ζ = ζ'`,

i.e. `ζ_{α,θ}(φ) = ζ_{-1/2, θ/(2|α|)}(φ/(2|α|))`. The starting point `2|α| · x₀` of the rescaled
diffusion is the image of `x₀` under the space-time scaling of the source's Section 5.1; the
source presupposes the limits `ζ` and `ζ'`, the Laplace transforms of the quasi-stationary
distributions (its Lemma 1), so the statement takes them as hypotheses. Irreducibility of `P` and
its stationary distribution play no role in the reduction and are not assumed.

Source: C. J. Burden and R. C. Griffiths, "The stationary and quasi-stationary properties of
neutral multi-type branching process diffusions", Stochastic Models 39 (2023), 185–218,
https://doi.org/10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3,
https://arxiv.org/abs/2107.13197v3: Section 5.1 (Eqs. (27)–(29)). -/
public theorem quasiStationaryLaplace_subcriticalReduction {d : ℕ}
    (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : P ∈ rowStochastic ℝ (Fin d))
    (x₀ : Fin d → ℝ) (hx₀_nonneg : ∀ i, 0 ≤ x₀ i) (hx₀_sum : ∑ i, x₀ i = 1)
    (α θ : ℝ) (hα : α < 0) (hθ : 0 < θ)
    (μ : ℝ → Measure (Fin d → ℝ))
    (hμ : SolvesForwardEquation (1 / 2) α (mutationRateMatrix θ P) x₀ μ)
    (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i)
    (ζ : ℝ)
    (hζ : Tendsto (fun t => survivalLaplace (μ t) φ) atTop (𝓝 ζ))
    (μ' : ℝ → Measure (Fin d → ℝ))
    (hμ' : SolvesForwardEquation (1 / 2) (-1 / 2)
      (mutationRateMatrix (θ / (2 * |α|)) P) (fun i => 2 * |α| * x₀ i) μ')
    (ζ' : ℝ)
    (hζ' : Tendsto (fun t => survivalLaplace (μ' t) (fun i => φ i / (2 * |α|))) atTop (𝓝 ζ')) :
    ζ = ζ'
    := by
  -- The normalization of the starting point plays no role in the reduction.
  have _ := hx₀_nonneg
  have _ := hx₀_sum
  have hc : 0 < 2 * |α| := by
    have := abs_pos.2 hα.ne
    positivity
  have hαc : α / (2 * |α|) = -1 / 2 := by
    rw [div_eq_iff hc.ne', abs_of_neg hα]
    ring
  have hγc : (2 * |α|)⁻¹ • mutationRateMatrix θ P = mutationRateMatrix (θ / (2 * |α|)) P := by
    rw [mutationRateMatrix, mutationRateMatrix, smul_smul]
    congr 1
    ring
  have hν := solvesForwardEquation_scale hμ hc
  rw [hαc, hγc] at hν
  have hscale : ∀ t, survivalLaplace ((μ (t / (2 * |α|))).map ((2 * |α|) • ·))
      (fun i => φ i / (2 * |α|)) = survivalLaplace (μ (t / (2 * |α|))) φ :=
    fun t => survivalLaplace_map_smul _ hc φ
  have h1 : Tendsto (fun t => survivalLaplace ((μ (t / (2 * |α|))).map ((2 * |α|) • ·))
      (fun i => φ i / (2 * |α|))) atTop (𝓝 ζ) := by
    simp only [hscale]
    exact hζ.comp (tendsto_id.atTop_div_const hc)
  have h2 : (fun t => survivalLaplace (μ' t) (fun i => φ i / (2 * |α|))) =ᶠ[atTop]
      (fun t => survivalLaplace ((μ (t / (2 * |α|))).map ((2 * |α|) • ·))
        (fun i => φ i / (2 * |α|))) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact survivalLaplace_eq_of_solves hP (by norm_num) (by positivity) hμ' hν ht
      (fun i => div_pos (hφ i) hc)
  exact tendsto_nhds_unique h1 (hζ'.congr' h2)

end MultitypeBranchingSubcriticalReductionWanted
end WantedExt.Biology.PopulationGenetics.Diffusion
