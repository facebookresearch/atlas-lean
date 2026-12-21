/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Long-time behaviour of the phenotype-structured model under a constant cytotoxic drug

Cancer cells are structured by the rescaled expression level `x ∈ ℝ` of a gene controlling drug
resistance (`x = 1`) and proliferative potential (`x = 0`). Under a cytotoxic drug at constant
concentration `C ≥ 0` the density `n(x, t) ≥ 0` solves

$$\partial_t n = \beta\,\partial_{xx} n + \big(\gamma - \eta x^2 - d\rho(t) - C (x - 1)^2\big) n,
  \qquad \rho(t) = \int_{\mathbb R} n(x, t)\,dx,$$

in the sense of
`Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium.IsSolution`, with `β > 0`,
`γ > 0`, `η > 0` and `d > 0`, and an initial datum `n₀ ∈ L¹ ∩ L^∞(ℝ)` with `n₀ ≥ 0` almost
everywhere and `n₀ > 0` almost everywhere on a compact set `Ω` of positive Lebesgue measure. With
`γ_C = γ - η C / (η + C)` and `η_C = η + C`, the total number of cells tends to `0` when
`γ_C ≤ (β η_C)^{1/2}`; when `γ_C > (β η_C)^{1/2}` it tends to
`ρ̄_C = (γ_C - (β η_C)^{1/2}) / d`, and the mean phenotype and the phenotypic variance tend to
`x̄_C = C / (η + C)` and `(β / η_C)^{1/2}`, the mean and variance of the Gaussian equilibrium
`n̄_C`.

## Main result

* `tendsto_of_isSolution`: the long-time limits of `ρ`, `μ` and `σ²`.

## Proof outline

Write `z = x - x̄_C`, `k = (β η_C)^{1/2} / (2 β)` (so that `4 β k^2 = η_C`) and
`E(t) = exp(d ∫₁ᵗ ρ)`. Then `m = E n` solves the linear equation
`∂ₜ m = β ∂ₓₓ m + (γ_C - η_C z^2) m`, and the Gaussians
`ψ = (a + b z + c z^2) exp(θ - κ z^2)` with `κ = k tanh(4 β k (T - t))` and explicit `θ`, `a`, `b`,
`c` solve the backward adjoint equation. Multiplying by a cutoff in `x`, integrating by parts
and letting the cutoff go to infinity (using only `n ≥ 0`, integrable time slices and the
continuity of `ρ`) shows that `∫ m ψ` is constant in time. Letting `t → 0⁺` (the initial datum
is attained in `L¹`) and then the final time decrease to `t` (Fatou's lemma gives the
finiteness of the second moment) expresses `ρ(T)`, `∫ z n(z, T)` and `∫ z^2 n(z, T)` through
explicit Gaussian integrals of `n₀`. Their ratios give the mean and the variance, and
`E' = d ρ E` turns the formula for `ρ` into
`ρ(T) = e^{λ T} H(T) / (E(1) + d ∫₁ᵀ e^{λ s} H(s) ds)` with `λ = γ_C - (β η_C)^{1/2}` and
`H(T) → h > 0`, whose limit is `0` for `λ ≤ 0` and `λ / d` for `λ > 0`.

## References

* T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell populations
  through the mathematical lens of phenotype-structured equations", *Biology Direct* 11 (2016),
  43, Results and discussion, Theorem 1, Eqs. (9)–(12) (the case `C = 0`), and Theorem 2,
  Eqs. (13)–(18) (the case `C > 0`); Appendix 1, Lemma 2, Eq. (23); model and data, Methods,
  Eqs. (1)–(7). https://doi.org/10.1186/s13062-016-0143-4
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.CytotoxicPhenotypeEquilibriumWanted

open MeasureTheory Filter Topology Real Set
open Domains.Biology.CancerGenomics.CytotoxicPhenotypeEquilibrium
open scoped ContDiff

/-- A smooth cutoff equal to `1` on `[-1, 1]` and `0` outside `[-2, 2]`. -/
private lemma exists_cutoff : ∃ χ χ₁ χ₂ : ℝ → ℝ, (∀ y, HasDerivAt χ (χ₁ y) y) ∧
    (∀ y, HasDerivAt χ₁ (χ₂ y) y) ∧ Continuous χ₂ ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
    (∀ y, |y| < 1 → χ y = 1 ∧ χ₁ y = 0 ∧ χ₂ y = 0) ∧
    (∀ y, 2 < |y| → χ y = 0 ∧ χ₁ y = 0 ∧ χ₂ y = 0) ∧ ∃ K, ∀ y, |χ₁ y| ≤ K ∧ |χ₂ y| ≤ K := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hb1 : ContDiff ℝ ∞ (deriv b) := by simpa using hb.iterate_deriv 1
  have hb2 : ContDiff ℝ ∞ (deriv (deriv b)) := by
    simpa [Function.iterate_succ] using hb.iterate_deriv 2
  have key : ∀ (f : ℝ → ℝ) (U : Set ℝ) (c : ℝ), IsOpen U → (∀ y ∈ U, f y = c) →
      ∀ y ∈ U, deriv f y = 0 := by
    intro f U c hU hf y hy
    have : f =ᶠ[𝓝 y] fun _ => c := Filter.eventually_of_mem (hU.mem_nhds hy) hf
    rw [this.deriv_eq]
    simp
  have hU₁ : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
  have hU₂ : IsOpen {y : ℝ | 2 < |y|} := isOpen_lt continuous_const continuous_abs
  have h₁ : ∀ y ∈ {y : ℝ | |y| < 1}, b y = 1 := fun y hy =>
    b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (le_of_lt hy))
  have h₂ : ∀ y ∈ {y : ℝ | 2 < |y|}, b y = 0 := fun y hy =>
    b.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]
      exact (le_of_lt hy))
  have h₁' := key _ _ _ hU₁ h₁
  have h₂' := key _ _ _ hU₂ h₂
  have h₁'' := key _ _ _ hU₁ h₁'
  have h₂'' := key _ _ _ hU₂ h₂'
  have hcs : ∀ f : ℝ → ℝ, (∀ y ∈ {y : ℝ | 2 < |y|}, f y = 0) → HasCompactSupport f := by
    intro f hf
    refine HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun y hy => hf y ?_
    simp only [mem_Icc, not_and_or, not_le] at hy
    change 2 < |y|
    rcases hy with hy | hy
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      exact hy
  obtain ⟨K₁, hK₁⟩ := hb1.continuous.bounded_above_of_compact_support (hcs _ h₂')
  obtain ⟨K₂, hK₂⟩ := hb2.continuous.bounded_above_of_compact_support (hcs _ h₂'')
  refine ⟨b, deriv b, deriv (deriv b), fun y => ?_, fun y => ?_, hb2.continuous,
    fun y => ⟨b.nonneg, b.le_one⟩, fun y hy => ⟨h₁ y hy, h₁' y hy, h₁'' y hy⟩,
    fun y hy => ⟨h₂ y hy, h₂' y hy, h₂'' y hy⟩, max K₁ K₂, fun y => ⟨?_, ?_⟩⟩
  · exact ((hb.differentiable (by simp)) y).hasDerivAt
  · exact ((hb1.differentiable (by simp)) y).hasDerivAt
  · exact (hK₁ y).trans (le_max_left _ _)
  · exact (hK₂ y).trans (le_max_right _ _)

/-- A polynomial of degree at most three times a Gaussian is bounded. -/
private lemma cubic_gauss_le {A κ₀ κ c₀ c₁ c₂ c₃ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ)
    (h₀ : |c₀| ≤ A) (h₁ : |c₁| ≤ A) (h₂ : |c₂| ≤ A) (h₃ : |c₃| ≤ A) (z : ℝ) :
    |(c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3) * exp (-(κ * z ^ 2))| ≤
      A * (2 + 3 / κ₀ + 2 / κ₀ ^ 2) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans h₀
  set u := κ₀ * z ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hE : exp (-(κ * z ^ 2)) ≤ exp (-u) :=
    exp_le_exp.2 (by nlinarith [sq_nonneg z])
  have hE1 : exp (-u) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hEp := exp_pos (-u)
  have h1 : u * exp (-u) ≤ 1 := by
    rw [exp_neg, mul_inv_le_iff₀ (exp_pos u)]
    linarith [add_one_le_exp u]
  have h2 : u ^ 2 * exp (-u) ≤ 2 := by
    rw [exp_neg, mul_inv_le_iff₀ (exp_pos u)]
    nlinarith [quadratic_le_exp_of_nonneg hu0]
  have hz1 : |z| ≤ 1 + z ^ 2 := by nlinarith [abs_nonneg z, sq_abs z]
  have hz3 : |z| ^ 3 ≤ z ^ 2 + z ^ 4 := by
    have h := sq_abs z
    rcases le_total (|z|) 1 with h' | h'
    · nlinarith [abs_nonneg z, sq_nonneg z]
    · nlinarith [abs_nonneg z, sq_nonneg z]
  have hP : |c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3| ≤ A * (2 + 3 * z ^ 2 + z ^ 4) := by
    have e1 : |c₁ * z| ≤ A * (1 + z ^ 2) := by
      rw [abs_mul]; exact mul_le_mul h₁ hz1 (abs_nonneg _) hA
    have e2 : |c₂ * z ^ 2| ≤ A * z ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
      exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg z)
    have e3 : |c₃ * z ^ 3| ≤ A * (z ^ 2 + z ^ 4) := by
      rw [abs_mul, abs_pow]; exact mul_le_mul h₃ hz3 (by positivity) hA
    calc _ ≤ |c₀| + |c₁ * z| + |c₂ * z ^ 2| + |c₃ * z ^ 3| := by
            linarith [abs_add_le (c₀ + c₁ * z + c₂ * z ^ 2) (c₃ * z ^ 3),
              abs_add_le (c₀ + c₁ * z) (c₂ * z ^ 2), abs_add_le c₀ (c₁ * z)]
      _ ≤ A * (2 + 3 * z ^ 2 + z ^ 4) := by nlinarith
  have hzu : z ^ 2 = u / κ₀ := by rw [hu]; field_simp
  calc _ = |c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3| * exp (-(κ * z ^ 2)) := by
          rw [abs_mul, abs_of_pos (exp_pos _)]
    _ ≤ A * (2 + 3 * z ^ 2 + z ^ 4) * exp (-u) :=
          mul_le_mul hP hE (exp_pos _).le (by positivity)
    _ = A * (2 * exp (-u) + 3 / κ₀ * (u * exp (-u)) + 1 / κ₀ ^ 2 * (u ^ 2 * exp (-u))) := by
          rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hzu]
          field_simp
    _ ≤ A * (2 + 3 / κ₀ + 2 / κ₀ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hA
          have : 3 / κ₀ * (u * exp (-u)) ≤ 3 / κ₀ * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have : 1 / κ₀ ^ 2 * (u ^ 2 * exp (-u)) ≤ 1 / κ₀ ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have : 1 / κ₀ ^ 2 * 2 = 2 / κ₀ ^ 2 := by ring
          linarith

/-- Bounds for the Gaussian test functions and their phenotype derivatives. -/
private lemma gauss_bounds {A κ₀ a b c κ θ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (ha : |a| ≤ A)
    (hb : |b| ≤ A) (hc : |c| ≤ A) (hκA : |κ| ≤ A) (hθ : exp θ ≤ A) (z : ℝ) :
    |(a + b * z + c * z ^ 2) * exp (θ - κ * z ^ 2)| ≤
        A * ((2 * A + 2 * A ^ 2) * (2 + 3 / κ₀ + 2 / κ₀ ^ 2)) ∧
      |(b + 2 * c * z - 2 * κ * z * (a + b * z + c * z ^ 2)) * exp (θ - κ * z ^ 2)| ≤
        A * ((2 * A + 2 * A ^ 2) * (2 + 3 / κ₀ + 2 / κ₀ ^ 2)) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  have hA' : A ≤ 2 * A + 2 * A ^ 2 := by nlinarith
  have hsplit : ∀ P : ℝ, P * exp (θ - κ * z ^ 2) = exp θ * (P * exp (-(κ * z ^ 2))) := by
    intro P
    rw [sub_eq_add_neg, exp_add]
    ring
  have hfin : ∀ P : ℝ, |P * exp (-(κ * z ^ 2))| ≤ (2 * A + 2 * A ^ 2) * (2 + 3 / κ₀ + 2 / κ₀ ^ 2) →
      |P * exp (θ - κ * z ^ 2)| ≤ A * ((2 * A + 2 * A ^ 2) * (2 + 3 / κ₀ + 2 / κ₀ ^ 2)) := by
    intro P hP
    rw [hsplit, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul hθ hP (abs_nonneg _) hA
  constructor
  · apply hfin
    have := cubic_gauss_le (c₃ := 0) hκ₀ hκ (ha.trans hA') (hb.trans hA') (hc.trans hA')
      (by simp only [abs_zero]; positivity) z
    simpa using this
  · apply hfin
    have e1 : |2 * c - 2 * κ * a| ≤ 2 * A + 2 * A ^ 2 := by
      have : |2 * κ * a| ≤ 2 * A ^ 2 := by
        rw [abs_mul, abs_mul]; norm_num; nlinarith [abs_nonneg κ, abs_nonneg a]
      have : |2 * c| ≤ 2 * A := by rw [abs_mul]; norm_num; linarith
      linarith [abs_sub (2 * c) (2 * κ * a)]
    have e2 : ∀ w : ℝ, |w| ≤ A → |-(2 * κ * w)| ≤ 2 * A + 2 * A ^ 2 := by
      intro w hw
      rw [abs_neg, abs_mul, abs_mul]; norm_num; nlinarith [abs_nonneg κ, abs_nonneg w]
    have := cubic_gauss_le hκ₀ hκ (hb.trans hA') e1 (e2 b hb) (e2 c hc) z
    convert this using 3
    ring

/-- **Duality identity.** If `m ≥ 0` solves `∂ₜ m = β ∂ₓₓ m + (g - η_C (x - x̄)^2) m` with
integrable time slices of continuous mass, and `ψ = (a + b z + c z^2) exp(θ - κ z^2)`,
`z = x - x̄`, solves the adjoint equation with `κ > 0`, then `∫ m ψ` is constant in time. -/
private lemma conservation {β ηC g xb : ℝ} (hβ : 0 < β)
    {m mt my myy : ℝ → ℝ → ℝ}
    (hm : ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (univ ×ˢ Ioi 0))
    (hmt : ContinuousOn (fun p : ℝ × ℝ => mt p.1 p.2) (univ ×ˢ Ioi 0))
    (hm_t : ∀ y s, 0 < s → HasDerivAt (fun s => m y s) (mt y s) s)
    (hm_y : ∀ y s, 0 < s → HasDerivAt (fun y => m y s) (my y s) y)
    (hm_yy : ∀ y s, 0 < s → HasDerivAt (fun y => my y s) (myy y s) y)
    (hpde : ∀ y s, 0 < s → mt y s = β * myy y s + (g - ηC * (y - xb) ^ 2) * m y s)
    (hm_nn : ∀ y s, 0 < s → 0 ≤ m y s)
    (hm_int : ∀ s, 0 < s → Integrable (fun y => m y s))
    (hM : ContinuousOn (fun s => ∫ y, m y s) (Ioi 0))
    {a b c κ θ : ℝ → ℝ}
    (ha : ∀ s, HasDerivAt a (-(2 * β * c s)) s) (hb : ∀ s, HasDerivAt b (4 * β * κ s * b s) s)
    (hc : ∀ s, HasDerivAt c (8 * β * κ s * c s) s)
    (hκ : ∀ s, HasDerivAt κ (4 * β * κ s ^ 2 - ηC) s)
    (hθ : ∀ s, HasDerivAt θ (2 * β * κ s - g) s)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) (hκpos : ∀ s ∈ Icc s₁ s₂, 0 < κ s) :
    ∫ y, m y s₂ * ((a s₂ + b s₂ * (y - xb) + c s₂ * (y - xb) ^ 2) *
        exp (θ s₂ - κ s₂ * (y - xb) ^ 2)) =
      ∫ y, m y s₁ * ((a s₁ + b s₁ * (y - xb) + c s₁ * (y - xb) ^ 2) *
        exp (θ s₁ - κ s₁ * (y - xb) ^ 2)) := by
  have hca : Continuous a := continuous_iff_continuousAt.2 fun s => (ha s).continuousAt
  have hcb : Continuous b := continuous_iff_continuousAt.2 fun s => (hb s).continuousAt
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun s => (hc s).continuousAt
  have hcκ : Continuous κ := continuous_iff_continuousAt.2 fun s => (hκ s).continuousAt
  have hcθ : Continuous θ := continuous_iff_continuousAt.2 fun s => (hθ s).continuousAt
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ → ℝ, ψ = fun y s =>
      (a s + b s * (y - xb) + c s * (y - xb) ^ 2) * exp (θ s - κ s * (y - xb) ^ 2) := ⟨_, rfl⟩
  obtain ⟨ψt, hψt⟩ : ∃ ψt : ℝ → ℝ → ℝ, ψt = fun y s =>
      (-(2 * β * c s) + 4 * β * κ s * b s * (y - xb) + 8 * β * κ s * c s * (y - xb) ^ 2 +
        (a s + b s * (y - xb) + c s * (y - xb) ^ 2) *
          ((2 * β * κ s - g) - (4 * β * κ s ^ 2 - ηC) * (y - xb) ^ 2)) *
        exp (θ s - κ s * (y - xb) ^ 2) := ⟨_, rfl⟩
  obtain ⟨ψy, hψy⟩ : ∃ ψy : ℝ → ℝ → ℝ, ψy = fun y s =>
      (b s + 2 * c s * (y - xb) - 2 * κ s * (y - xb) *
        (a s + b s * (y - xb) + c s * (y - xb) ^ 2)) * exp (θ s - κ s * (y - xb) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨ψyy, hψyy⟩ : ∃ ψyy : ℝ → ℝ → ℝ, ψyy = fun y s =>
      (2 * c s - 2 * κ s * (a s + b s * (y - xb) + c s * (y - xb) ^ 2) -
          2 * κ s * (y - xb) * (b s + 2 * c s * (y - xb)) +
        (b s + 2 * c s * (y - xb) - 2 * κ s * (y - xb) *
          (a s + b s * (y - xb) + c s * (y - xb) ^ 2)) * (-(2 * κ s * (y - xb)))) *
        exp (θ s - κ s * (y - xb) ^ 2) := ⟨_, rfl⟩
  suffices h : ∫ y, m y s₂ * ψ y s₂ = ∫ y, m y s₁ * ψ y s₁ by subst hψ; exact h
  -- derivatives of the test function
  have hz2 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (y - xb) ^ 2) (2 * (y - xb)) y := by
    intro y
    have h := ((hasDerivAt_id y).sub_const xb).mul ((hasDerivAt_id y).sub_const xb)
    convert h using 1
    · funext y
      simp only [id, Pi.mul_apply]
      ring
    · simp only [id]
      ring
  have hψ_t : ∀ y s, HasDerivAt (fun s => ψ y s) (ψt y s) s := by
    subst hψ hψt
    intro y s
    have h1 := ((ha s).add ((hb s).mul_const (y - xb))).add ((hc s).mul_const ((y - xb) ^ 2))
    have h2 := ((hθ s).sub ((hκ s).mul_const ((y - xb) ^ 2))).exp
    refine (h1.mul h2).congr_deriv ?_
    beta_reduce
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hψ_y : ∀ y s, HasDerivAt (fun y => ψ y s) (ψy y s) y := by
    subst hψ hψy
    intro y s
    have h1 := ((((hasDerivAt_id y).sub_const xb).const_mul (b s)).const_add (a s)).add
      ((hz2 y).const_mul (c s))
    have h2 := (((hz2 y).const_mul (κ s)).const_sub (θ s)).exp
    refine (h1.mul h2).congr_deriv ?_
    beta_reduce
    simp only [id, Pi.add_apply]
    ring
  have hψ_yy : ∀ y s, HasDerivAt (fun y => ψy y s) (ψyy y s) y := by
    subst hψy hψyy
    intro y s
    have hz := (hasDerivAt_id y).sub_const xb
    have hQ := ((hz.const_mul (b s)).const_add (a s)).add ((hz2 y).const_mul (c s))
    have hL := ((hz.const_mul (2 * c s)).const_add (b s)).sub
      ((hz.const_mul (2 * κ s)).mul hQ)
    have h2 := (((hz2 y).const_mul (κ s)).const_sub (θ s)).exp
    refine (hL.mul h2).congr_deriv ?_
    beta_reduce
    simp only [id, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    ring
  have hadj : ∀ y s, ψt y s + β * ψyy y s + (g - ηC * (y - xb) ^ 2) * ψ y s = 0 := by
    subst hψ hψt hψyy
    intro y s
    beta_reduce
    ring
  have hψc : Continuous fun p : ℝ × ℝ => ψ p.1 p.2 := by subst hψ; fun_prop
  have hψtc : Continuous fun p : ℝ × ℝ => ψt p.1 p.2 := by subst hψt; fun_prop
  have hψyc : Continuous fun p : ℝ × ℝ => ψy p.1 p.2 := by subst hψy; fun_prop
  have hslice : ∀ {f : ℝ → ℝ → ℝ}, Continuous (fun p : ℝ × ℝ => f p.1 p.2) →
      ∀ s, Continuous fun y => f y s := fun hf s =>
    hf.comp (continuous_id.prodMk continuous_const)
  -- slices of the solution
  have hmsl : ∀ s, 0 < s → Continuous fun y => m y s := fun s hs =>
    hm.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, hs⟩
  have hmtsl : ∀ s, 0 < s → Continuous fun y => mt y s := fun s hs =>
    hmt.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, hs⟩
  have hmysl : ∀ s, 0 < s → Continuous fun y => my y s := fun s hs =>
    continuous_iff_continuousAt.2 fun y => (hm_yy y s hs).continuousAt
  have hmyysl : ∀ s, 0 < s → Continuous fun y => myy y s := by
    intro s hs
    have h : (fun y => myy y s) = fun y => (mt y s - (g - ηC * (y - xb) ^ 2) * m y s) / β := by
      funext y
      rw [hpde y s hs, add_sub_cancel_right, mul_div_cancel_left₀ _ hβ.ne']
    rw [h]
    exact ((hmtsl s hs).sub ((by fun_prop : Continuous fun y : ℝ => g - ηC * (y - xb) ^ 2).mul
      (hmsl s hs))).div_const β
  have hψyysl : ∀ s, Continuous fun y => ψyy y s := by
    intro s
    subst hψyy
    fun_prop
  -- the cutoff
  obtain ⟨χ, χ₁, χ₂, hχ₁, hχ₂, hχ₂c, hχb, hχin, hχout, K, hK⟩ := exists_cutoff
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun y => (hχ₁ y).continuousAt
  have hχ₁c : Continuous χ₁ := continuous_iff_continuousAt.2 fun y => (hχ₂ y).continuousAt
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0).1
  have hout : ∀ R, 0 < R → ∀ y, y ∉ Icc (-(2 * R)) (2 * R) →
      χ (y / R) = 0 ∧ χ₁ (y / R) = 0 ∧ χ₂ (y / R) = 0 := by
    intro R hR y hy
    apply hχout
    rw [abs_div, abs_of_pos hR, lt_div_iff₀ hR]
    simp only [mem_Icc, not_and_or, not_le] at hy
    rcases hy with hy | hy
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  have hin : ∀ R, 0 < R → ∀ y, |y| < R → χ (y / R) = 1 ∧ χ₁ (y / R) = 0 ∧ χ₂ (y / R) = 0 := by
    intro R hR y hy
    apply hχin
    rw [abs_div, abs_of_pos hR, div_lt_one hR]
    exact hy
  have hev : ∀ y : ℝ, ∀ᶠ R in atTop, 0 < R ∧ |y| < R := fun y =>
    (eventually_gt_atTop 0).and (eventually_gt_atTop |y|)
  have hχR : ∀ R, ∀ y, HasDerivAt (fun y => χ (y / R)) (χ₁ (y / R) / R) y := by
    intro R y
    refine ((hχ₁ (y / R)).comp y ((hasDerivAt_id' y).div_const R)).congr_deriv ?_
    rw [mul_one_div]
  have hχ₁R : ∀ R, ∀ y, HasDerivAt (fun y => χ₁ (y / R) / R) (χ₂ (y / R) / R ^ 2) y := by
    intro R y
    refine (((hχ₂ (y / R)).comp y ((hasDerivAt_id' y).div_const R)).div_const R).congr_deriv ?_
    ring
  -- bounds on the test function
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s₁ s₂)
    (f := fun s => |a s| + |b s| + |c s| + |κ s| + exp (θ s))
    (by fun_prop : Continuous fun s => |a s| + |b s| + |c s| + |κ s| + exp (θ s)).continuousOn
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hs) hcκ.continuousOn
  have hκ₀ : 0 < κ s₀ := hκpos s₀ hs₀
  have hAb : ∀ s ∈ Icc s₁ s₂,
      |a s| ≤ A ∧ |b s| ≤ A ∧ |c s| ≤ A ∧ |κ s| ≤ A ∧ exp (θ s) ≤ A := by
    intro s hs'
    have h := hA s hs'
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    have := abs_nonneg (a s)
    have := abs_nonneg (b s)
    have := abs_nonneg (c s)
    have := abs_nonneg (κ s)
    have := exp_pos (θ s)
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = A * ((2 * A + 2 * A ^ 2) * (2 + 3 / κ s₀ + 2 / κ s₀ ^ 2)) :=
    ⟨_, rfl⟩
  have hψB : ∀ y, ∀ s ∈ Icc s₁ s₂, |ψ y s| ≤ B ∧ |ψy y s| ≤ B := by
    intro y s hs'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hAb s hs'
    subst hψ hψy hBdef
    exact gauss_bounds hκ₀ (isMinOn_iff.1 hmin s hs') h1 h2 h3 h4 h5 (y - xb)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hψB xb s₁ ⟨le_rfl, hs⟩).1
  have hpos : ∀ s ∈ Icc s₁ s₂, 0 < s := fun s hs' => lt_of_lt_of_le hs₁ hs'.1
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hM.mono fun s hs' => (hpos s hs' : s ∈ Ioi 0))
  -- the error term produced by the cutoff
  obtain ⟨err, herr⟩ : ∃ err : ℝ → ℝ → ℝ → ℝ, err = fun R y s =>
      2 * ψy y s * (χ₁ (y / R) / R) + ψ y s * (χ₂ (y / R) / R ^ 2) := ⟨_, rfl⟩
  have herrc : ∀ R s, Continuous fun y => err R y s := by
    intro R s
    have := hslice hψyc s
    have := hslice hψc s
    subst herr
    fun_prop
  have hptb : ∀ R, 1 ≤ R → ∀ s ∈ Icc s₁ s₂, ∀ y,
      ‖β * (m y s * err R y s)‖ ≤ β * (3 * B * K) * m y s := by
    intro R hR s hs' y
    have hR0 : 0 < R := by linarith
    have herrb : |err R y s| ≤ 3 * B * K := by
      obtain ⟨h1, h2⟩ := hψB y s hs'
      have k1 : |χ₁ (y / R) / R| ≤ K := by
        rw [abs_div, abs_of_pos hR0]
        exact (div_le_self (abs_nonneg _) hR).trans (hK _).1
      have k2 : |χ₂ (y / R) / R ^ 2| ≤ K := by
        rw [abs_div, abs_of_pos (pow_pos hR0 2 : (0 : ℝ) < R ^ 2)]
        exact (div_le_self (abs_nonneg _) (one_le_pow₀ hR)).trans (hK _).2
      rw [herr]
      calc |2 * ψy y s * (χ₁ (y / R) / R) + ψ y s * (χ₂ (y / R) / R ^ 2)|
          ≤ |2 * ψy y s * (χ₁ (y / R) / R)| + |ψ y s * (χ₂ (y / R) / R ^ 2)| := abs_add_le _ _
        _ = 2 * |ψy y s| * |χ₁ (y / R) / R| + |ψ y s| * |χ₂ (y / R) / R ^ 2| := by
          rw [abs_mul, abs_mul, abs_mul, abs_two]
        _ ≤ 2 * B * K + B * K := by
          gcongr
        _ = 3 * B * K := by ring
    have hm0 := hm_nn y s (hpos s hs')
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hβ, abs_of_nonneg hm0]
    have := mul_le_mul_of_nonneg_left herrb (mul_nonneg hβ.le hm0)
    linarith
  have hDbound : ∀ R, 1 ≤ R → ∀ s ∈ Icc s₁ s₂,
      |∫ y, β * (m y s * err R y s)| ≤ β * (3 * B * K) * Mb := by
    intro R hR s hs'
    have hs0 := hpos s hs'
    calc |∫ y, β * (m y s * err R y s)| = ‖∫ y, β * (m y s * err R y s)‖ := rfl
      _ ≤ ∫ y, β * (3 * B * K) * m y s :=
          norm_integral_le_of_norm_le ((hm_int s hs0).const_mul _)
            (Eventually.of_forall (hptb R hR s hs'))
      _ = β * (3 * B * K) * ∫ y, m y s := integral_const_mul _ _
      _ ≤ β * (3 * B * K) * Mb := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (le_abs_self _).trans (hMb s hs')
  -- differentiating the localized integrals
  have hDeriv : ∀ R, 0 < R → ∀ s, 0 < s →
      HasDerivAt (fun s => ∫ y, m y s * ψ y s * χ (y / R)) (∫ y, β * (m y s * err R y s)) s := by
    intro R hR s hs
    have hsub : Icc (-(2 * R)) (2 * R) ×ˢ Icc (s / 2) (2 * s) ⊆ univ ×ˢ Ioi 0 :=
      fun p hp => ⟨mem_univ _, by have := hp.2.1; simp only [mem_Ioi]; linarith⟩
    obtain ⟨K₁, hK₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (f := fun p : ℝ × ℝ => mt p.1 p.2 * ψ p.1 p.2 + m p.1 p.2 * ψt p.1 p.2)
      (((hmt.mono hsub).mul hψc.continuousOn).add ((hm.mono hsub).mul hψtc.continuousOn))
    have hnhds : Icc (s / 2) (2 * s) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
    have hF_meas : ∀ᶠ s' in 𝓝 s,
        AEStronglyMeasurable (fun y => m y s' * ψ y s' * χ (y / R)) volume := by
      filter_upwards [Ioi_mem_nhds hs] with s' hs'
      exact (((hmsl s' hs').mul (hslice hψc s')).mul
        (hχc.comp (continuous_id.div_const R))).aestronglyMeasurable
    have hF_int : Integrable (fun y => m y s * ψ y s * χ (y / R)) := by
      have hc : Continuous fun y => m y s * ψ y s * χ (y / R) :=
        ((hmsl s hs).mul (hslice hψc s)).mul (hχc.comp (continuous_id.div_const R))
      refine hc.integrable_of_hasCompactSupport ?_
      exact HasCompactSupport.intro (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun y hy => by
        rw [(hout R hR y hy).1, mul_zero]
    have hF'_meas : AEStronglyMeasurable
        (fun y => (mt y s * ψ y s + m y s * ψt y s) * χ (y / R)) volume :=
      ((((hmtsl s hs).mul (hslice hψc s)).add ((hmsl s hs).mul (hslice hψtc s))).mul
        (hχc.comp (continuous_id.div_const R))).aestronglyMeasurable
    have h_bound : ∀ᵐ y ∂volume, ∀ s' ∈ Icc (s / 2) (2 * s),
        ‖(mt y s' * ψ y s' + m y s' * ψt y s') * χ (y / R)‖ ≤
          indicator (Icc (-(2 * R)) (2 * R)) (fun _ => K₁) y := by
      refine Eventually.of_forall fun y s' hs' => ?_
      by_cases hy : y ∈ Icc (-(2 * R)) (2 * R)
      · rw [indicator_of_mem hy, norm_mul]
        have h1 := hK₁ (y, s') ⟨hy, hs'⟩
        have h2 : ‖χ (y / R)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (hχb _).1]
          exact (hχb _).2
        calc _ ≤ K₁ * 1 := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
          _ = K₁ := mul_one _
      · rw [indicator_of_notMem hy, (hout R hR y hy).1, mul_zero, norm_zero]
    have hb_int : Integrable (indicator (Icc (-(2 * R)) (2 * R)) fun _ => K₁) :=
      (integrableOn_const (s := Icc (-(2 * R)) (2 * R)) (μ := volume) (C := K₁)
        isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
    have h_diff : ∀ᵐ y ∂volume, ∀ s' ∈ Icc (s / 2) (2 * s),
        HasDerivAt (fun s => m y s * ψ y s * χ (y / R))
          ((mt y s' * ψ y s' + m y s' * ψt y s') * χ (y / R)) s' := by
      refine Eventually.of_forall fun y s' hs' => ?_
      have hs'0 : 0 < s' := by linarith [hs'.1]
      exact ((hm_t y s' hs'0).mul (hψ_t y s')).mul_const (χ (y / R))
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds hF_meas hF_int
      hF'_meas h_bound hb_int h_diff
    refine hmain.2.congr_deriv ?_
    -- integrate by parts in the phenotype variable
    obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun y => β * (my y s * ψ y s * χ (y / R) -
        m y s * (ψy y s * χ (y / R) + ψ y s * (χ₁ (y / R) / R))) := ⟨_, rfl⟩
    obtain ⟨G', hG'⟩ : ∃ G' : ℝ → ℝ, G' = fun y => β * (myy y s * ψ y s * χ (y / R) -
        m y s * (ψyy y s * χ (y / R) + 2 * ψy y s * (χ₁ (y / R) / R) +
          ψ y s * (χ₂ (y / R) / R ^ 2))) := ⟨_, rfl⟩
    have hGd : ∀ y, HasDerivAt G (G' y) y := by
      intro y
      subst hG hG'
      have h1 := ((hm_yy y s hs).mul (hψ_y y s)).mul (hχR R y)
      have h2 := (hm_y y s hs).mul (((hψ_yy y s).mul (hχR R y)).add
        ((hψ_y y s).mul (hχ₁R R y)))
      refine ((h1.sub h2).const_mul β).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.add_apply]
      ring
    have hG'int : Integrable G' := by
      have := hslice hψc s
      have := hslice hψyc s
      have := hψyysl s
      have := hmsl s hs
      have := hmyysl s hs
      refine Continuous.integrable_of_hasCompactSupport (by subst hG'; fun_prop) ?_
      refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun y hy => ?_
      obtain ⟨h1, h2, h3⟩ := hout R hR y hy
      subst hG'
      simp [h1, h2, h3]
    have hGint : Integrable G := by
      have := hslice hψc s
      have := hslice hψyc s
      have := hmsl s hs
      have := hmysl s hs
      refine Continuous.integrable_of_hasCompactSupport (by subst hG; fun_prop) ?_
      refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun y hy => ?_
      obtain ⟨h1, h2, h3⟩ := hout R hR y hy
      subst hG
      simp [h1, h2]
    have hEint : Integrable fun y => β * (m y s * err R y s) := by
      have := herrc R s
      have := hmsl s hs
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun y hy => ?_
      obtain ⟨h1, h2, h3⟩ := hout R hR y hy
      simp [herr, h2, h3]
    have h0 : ∫ y, G' y = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hGd hG'int hGint
    have hpt : (fun y => (mt y s * ψ y s + m y s * ψt y s) * χ (y / R)) =
        fun y => G' y + β * (m y s * err R y s) := by
      funext y
      subst hG' herr
      beta_reduce
      linear_combination (ψ y s * χ (y / R)) * hpde y s hs + (m y s * χ (y / R)) * hadj y s
    rw [hpt, integral_add hG'int hEint, h0, zero_add]
  -- letting the cutoff go to infinity
  have hJlim : ∀ s ∈ Icc s₁ s₂, Tendsto (fun R => ∫ y, m y s * ψ y s * χ (y / R)) atTop
      (𝓝 (∫ y, m y s * ψ y s)) := by
    intro s hs'
    have hs0 := hpos s hs'
    refine tendsto_integral_filter_of_dominated_convergence (fun y => B * m y s) ?_ ?_
      ((hm_int s hs0).const_mul B) ?_
    · exact Eventually.of_forall fun R => (((hmsl s hs0).mul (hslice hψc s)).mul
        (hχc.comp (continuous_id.div_const R))).aestronglyMeasurable
    · refine Eventually.of_forall fun R => Eventually.of_forall fun y => ?_
      have hm0 := hm_nn y s hs0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hm0, abs_of_nonneg (hχb _).1]
      have h1 := (hψB y s hs').1
      have h2 := (hχb (y / R)).2
      calc m y s * |ψ y s| * χ (y / R) ≤ m y s * |ψ y s| * 1 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ B * m y s := by nlinarith
    · refine Eventually.of_forall fun y => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [hev y] with R hR
      rw [(hin R hR.1 y hR.2).1, mul_one]
  have hIlim : Tendsto (fun R => ∫ s in s₁..s₂, deriv (fun s => ∫ y, m y s * ψ y s * χ (y / R)) s)
      atTop (𝓝 0) := by
    have hlim : ∀ᵐ s ∂volume, s ∈ uIoc s₁ s₂ → Tendsto
        (fun R => deriv (fun s => ∫ y, m y s * ψ y s * χ (y / R)) s) atTop (𝓝 0) := by
      refine Eventually.of_forall fun s hs' => ?_
      rw [uIoc_of_le hs] at hs'
      have hs'' := Ioc_subset_Icc_self hs'
      have hs0 := hpos s hs''
      have key : Tendsto (fun R => ∫ y, β * (m y s * err R y s)) atTop (𝓝 0) := by
        have h := tendsto_integral_filter_of_dominated_convergence (μ := volume)
          (f := fun _ => (0 : ℝ)) (fun y => β * (3 * B * K) * m y s)
          (Eventually.of_forall fun R => (continuous_const.mul
            ((hmsl s hs0).mul (herrc R s))).aestronglyMeasurable)
          (by
            filter_upwards [eventually_ge_atTop 1] with R hR
            exact Eventually.of_forall (hptb R hR s hs''))
          ((hm_int s hs0).const_mul _)
          (by
            refine Eventually.of_forall fun y => ?_
            apply tendsto_const_nhds.congr'
            filter_upwards [hev y] with R hR
            obtain ⟨_, h2, h3⟩ := hin R hR.1 y hR.2
            simp [herr, h2, h3])
        simpa using h
      refine key.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with R hR
      exact (hDeriv R hR s hs0).deriv.symm
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := s₁) (b := s₂) (f := fun _ => (0 : ℝ)) (fun _ => β * (3 * B * K) * Mb)
      (Eventually.of_forall fun R => (measurable_deriv _).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop 1] with R hR
        refine Eventually.of_forall fun s hs' => ?_
        rw [uIoc_of_le hs] at hs'
        have hs'' := Ioc_subset_Icc_self hs'
        rw [(hDeriv R (by linarith) s (hpos s hs'')).deriv, Real.norm_eq_abs]
        exact hDbound R hR s hs'')
      intervalIntegrable_const hlim
    simpa using h
  have hFTC : ∀ R, 1 ≤ R → (∫ y, m y s₂ * ψ y s₂ * χ (y / R)) -
      ∫ y, m y s₁ * ψ y s₁ * χ (y / R) =
        ∫ s in s₁..s₂, deriv (fun s => ∫ y, m y s * ψ y s * χ (y / R)) s := by
    intro R hR
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs'
      rw [uIcc_of_le hs] at hs'
      exact (hDeriv R (by linarith) s (hpos s hs')).differentiableAt.hasDerivAt
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
      refine Measure.integrableOn_of_bounded (M := β * (3 * B * K) * Mb) (by simp)
        (measurable_deriv _).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs' => ?_)
      have hs'' := Ioc_subset_Icc_self hs'
      rw [(hDeriv R (by linarith) s (hpos s hs'')).deriv, Real.norm_eq_abs]
      exact hDbound R hR s hs''
  have h1 := (hJlim s₂ ⟨hs, le_rfl⟩).sub (hJlim s₁ ⟨le_rfl, hs⟩)
  have h2 : Tendsto (fun R => (∫ y, m y s₂ * ψ y s₂ * χ (y / R)) -
      ∫ y, m y s₁ * ψ y s₁ * χ (y / R)) atTop (𝓝 0) :=
    hIlim.congr' (by
      filter_upwards [eventually_ge_atTop 1] with R hR
      exact (hFTC R hR).symm)
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

/-! ### Explicit solutions of the adjoint equation -/

/-- `q = exp(-8 β k (T - s))`. -/
private noncomputable def qf (β k T s : ℝ) : ℝ := exp (-(8 * β * k) * (T - s))

/-- `P = 1 / (1 + q)`. -/
private noncomputable def Pf (β k T s : ℝ) : ℝ := (1 + qf β k T s)⁻¹

/-- The Gaussian precision `κ = k (2 P - 1) = k tanh(4 β k (T - s))`. -/
private noncomputable def κf (β k T s : ℝ) : ℝ := k * (2 * Pf β k T s - 1)

/-- The Gaussian log-amplitude. -/
private noncomputable def θf (β k g T s : ℝ) : ℝ :=
  (g - 2 * β * k) * (T - s) + (log 2 - log (1 + qf β k T s)) / 2

/-- Linear coefficient of the first-moment test function. -/
private noncomputable def b₁f (β k T s : ℝ) : ℝ := 2 * exp (-(4 * β * k) * (T - s)) * Pf β k T s

/-- Constant coefficient of the second-moment test function. -/
private noncomputable def a₂f (β k T s : ℝ) : ℝ := (2 * Pf β k T s - 1) / (2 * k)

/-- Quadratic coefficient of the second-moment test function. -/
private noncomputable def c₂f (β k T s : ℝ) : ℝ := 4 * qf β k T s * Pf β k T s ^ 2

private lemma qf_pos (β k T s : ℝ) : 0 < qf β k T s := exp_pos _

private lemma Pf_mul (β k T s : ℝ) : Pf β k T s * (1 + qf β k T s) = 1 :=
  inv_mul_cancel₀ (by linarith [qf_pos β k T s])

private lemma Pf_pos (β k T s : ℝ) : 0 < Pf β k T s :=
  inv_pos.2 (by linarith [qf_pos β k T s])

private lemma hasDerivAt_qf (β k T s : ℝ) :
    HasDerivAt (qf β k T) (8 * β * k * qf β k T s) s := by
  have h := (((hasDerivAt_id' s).const_sub T).const_mul (-(8 * β * k))).exp
  refine h.congr_deriv ?_
  unfold qf
  ring

private lemma hasDerivAt_Pf (β k T s : ℝ) :
    HasDerivAt (Pf β k T) (-(8 * β * k * qf β k T s * Pf β k T s ^ 2)) s := by
  have h := ((hasDerivAt_qf β k T s).const_add 1).inv (by linarith [qf_pos β k T s])
  refine h.congr_deriv ?_
  unfold Pf
  field_simp

private lemma hasDerivAt_κf (β k T s : ℝ) :
    HasDerivAt (κf β k T) (4 * β * κf β k T s ^ 2 - 4 * β * k ^ 2) s := by
  have h := (((hasDerivAt_Pf β k T s).const_mul 2).sub_const 1).const_mul k
  refine h.congr_deriv ?_
  unfold κf
  linear_combination (-16 * β * k ^ 2 * Pf β k T s) * Pf_mul β k T s

private lemma hasDerivAt_θf (β k g T s : ℝ) :
    HasDerivAt (θf β k g T) (2 * β * κf β k T s - g) s := by
  have h1 := ((hasDerivAt_id' s).const_sub T).const_mul (g - 2 * β * k)
  have h2 := ((hasDerivAt_qf β k T s).const_add 1).log (by linarith [qf_pos β k T s])
  have h := h1.add ((h2.const_sub (log 2)).div_const 2)
  refine h.congr_deriv ?_
  have e : 8 * β * k * qf β k T s / (1 + qf β k T s) = 8 * β * k * qf β k T s * Pf β k T s := by
    unfold Pf
    rw [div_eq_mul_inv]
  rw [e]
  unfold κf
  linear_combination (-(4 * β * k)) * Pf_mul β k T s

private lemma hasDerivAt_b₁f (β k T s : ℝ) :
    HasDerivAt (b₁f β k T) (4 * β * κf β k T s * b₁f β k T s) s := by
  have h1 := (((hasDerivAt_id' s).const_sub T).const_mul (-(4 * β * k))).exp
  have h := (h1.const_mul 2).mul (hasDerivAt_Pf β k T s)
  refine h.congr_deriv ?_
  unfold b₁f κf
  linear_combination (-(16 * β * k) * exp (-(4 * β * k) * (T - s)) * Pf β k T s) *
    Pf_mul β k T s

private lemma hasDerivAt_a₂f {β k : ℝ} (hk : k ≠ 0) (T s : ℝ) :
    HasDerivAt (a₂f β k T) (-(2 * β * c₂f β k T s)) s := by
  have h := (((hasDerivAt_Pf β k T s).const_mul 2).sub_const 1).div_const (2 * k)
  refine h.congr_deriv ?_
  unfold c₂f
  field_simp
  ring

private lemma hasDerivAt_c₂f (β k T s : ℝ) :
    HasDerivAt (c₂f β k T) (8 * β * κf β k T s * c₂f β k T s) s := by
  have h := ((hasDerivAt_qf β k T s).const_mul 4).mul ((hasDerivAt_Pf β k T s).pow 2)
  refine h.congr_deriv ?_
  unfold c₂f κf
  simp only [Pi.pow_apply]
  linear_combination (-(64 * β * k * qf β k T s * Pf β k T s ^ 2)) * Pf_mul β k T s

private lemma continuous_qf (β k : ℝ) : Continuous fun p : ℝ × ℝ => qf β k p.1 p.2 := by
  unfold qf
  fun_prop

private lemma continuous_Pf (β k : ℝ) : Continuous fun p : ℝ × ℝ => Pf β k p.1 p.2 :=
  (continuous_const.add (continuous_qf β k)).inv₀ fun p =>
    (add_pos one_pos (qf_pos β k p.1 p.2)).ne'

private lemma continuous_κf (β k : ℝ) : Continuous fun p : ℝ × ℝ => κf β k p.1 p.2 := by
  have := continuous_Pf β k
  unfold κf
  fun_prop

private lemma continuous_θf (β k g : ℝ) : Continuous fun p : ℝ × ℝ => θf β k g p.1 p.2 := by
  have h : Continuous fun p : ℝ × ℝ => log (1 + qf β k p.1 p.2) :=
    (continuous_const.add (continuous_qf β k)).log fun p =>
      (add_pos one_pos (qf_pos β k p.1 p.2)).ne'
  unfold θf
  fun_prop

private lemma κf_pos {β k T s : ℝ} (hβ : 0 < β) (hk : 0 < k) (hs : s < T) : 0 < κf β k T s := by
  have hq : qf β k T s < 1 := by
    unfold qf
    have : 0 < 8 * β * k * (T - s) := by
      have := sub_pos.2 hs
      positivity
    calc exp (-(8 * β * k) * (T - s)) < exp 0 := exp_lt_exp.2 (by linarith)
      _ = 1 := exp_zero
  have hP : 1 / 2 < Pf β k T s := by
    unfold Pf
    rw [← one_div, div_lt_div_iff₀ (by norm_num) (by linarith [qf_pos β k T s])]
    linarith
  unfold κf
  nlinarith

private lemma κf_nonneg {β k T s : ℝ} (hβ : 0 < β) (hk : 0 < k) (hs : s ≤ T) :
    0 ≤ κf β k T s := by
  rcases hs.lt_or_eq with hs | hs
  · exact (κf_pos hβ hk hs).le
  · subst hs
    unfold κf Pf qf
    norm_num

private lemma qf_self (β k T : ℝ) : qf β k T T = 1 := by simp [qf]

private lemma Pf_self (β k T : ℝ) : Pf β k T T = 1 / 2 := by
  rw [Pf, qf_self]
  norm_num

private lemma κf_self (β k T : ℝ) : κf β k T T = 0 := by
  rw [κf, Pf_self]
  norm_num

private lemma θf_self (β k g T : ℝ) : θf β k g T T = 0 := by
  rw [θf, qf_self]
  norm_num

/-- The Gaussian test function `(A + B z + C z^2) exp(θ - κ z^2)` with `z = y - x̄`. -/
private noncomputable def testFn (β k g xb : ℝ) (A B Cc : ℝ → ℝ → ℝ) (T s y : ℝ) : ℝ :=
  (A T s + B T s * (y - xb) + Cc T s * (y - xb) ^ 2) *
    exp (θf β k g T s - κf β k T s * (y - xb) ^ 2)

/-! ### Calculus along a solution -/

private lemma solution_calculus {β γ η d C : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hn : IsSolution β γ η d C n₀ n) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => n p.1 s) p.2) (univ ×ˢ Ioi 0) ∧
    (∀ y s, 0 < s → HasDerivAt (fun s => n y s) (deriv (fun s => n y s) s) s) ∧
    (∀ y s, 0 < s → HasDerivAt (fun y => n y s) (deriv (fun y => n y s) y) y) ∧
    (∀ y s, 0 < s → HasDerivAt (fun y => deriv (fun y => n y s) y)
      (iteratedDeriv 2 (fun y => n y s) y) y) := by
  have h := hn.1
  have hU : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hfd : ∀ p ∈ univ ×ˢ Ioi (0 : ℝ),
      HasFDerivAt (fun p : ℝ × ℝ => n p.1 p.2) (fderiv ℝ (fun p : ℝ × ℝ => n p.1 p.2) p) p :=
    fun p hp => ((h.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have ht : ∀ y s, 0 < s → HasDerivAt (fun s => n y s)
      (fderiv ℝ (fun p : ℝ × ℝ => n p.1 p.2) (y, s) (0, 1)) s := by
    intro y s hs
    exact (hfd (y, s) ⟨mem_univ _, hs⟩).comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id' s))
  have hsl : ∀ s, 0 < s → ContDiff ℝ 2 (fun y => n y s) := by
    intro s hs
    rw [contDiff_iff_contDiffAt]
    intro y
    have hmem : (y, s) ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨mem_univ y, hs⟩
    exact (h.contDiffAt (hU.mem_nhds hmem)).comp y
      (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨?_, fun y s hs => (ht y s hs).differentiableAt.hasDerivAt, fun y s hs =>
    ((hsl s hs).differentiable (by norm_num) y).hasDerivAt, fun y s hs => ?_⟩
  · refine ((h.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp => ?_
    exact (ht p.1 p.2 hp.2).deriv
  · have h2 : iteratedDeriv 2 (fun y => n y s) = deriv (deriv fun y => n y s) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    have hd := (hsl s hs).differentiable_iteratedDeriv 1 (by norm_num)
    rw [iteratedDeriv_one] at hd
    exact (hd y).hasDerivAt

/-- Pairing with the initial datum: `∫ n(·, s) ψ(·, s) → ∫ n₀ ψ(·, 0)` as `s → 0⁺` for a
test function `ψ` bounded on `ℝ × [0, s₂]`. -/
private lemma tendsto_integral_mul_zero {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} (h₀ : Integrable n₀)
    (hint : ∀ t, 0 < t → Integrable (fun x => n x t))
    (hL1 : Tendsto (fun t => ∫ x, |n x t - n₀ x|) (𝓝[>] 0) (𝓝 0))
    {ψ : ℝ → ℝ → ℝ} (hψs : ∀ y, Continuous fun s => ψ y s) (hψy : ∀ s, Continuous fun y => ψ y s)
    {s₂ Bd : ℝ} (hs₂ : 0 < s₂) (hψB : ∀ y, ∀ s ∈ Icc 0 s₂, |ψ y s| ≤ Bd) :
    Tendsto (fun s => ∫ y, n y s * ψ y s) (𝓝[>] 0) (𝓝 (∫ y, n₀ y * ψ y 0)) := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 s₂ := Ioc_mem_nhdsGT hs₂
  have h1 : Tendsto (fun s => ∫ y, n₀ y * ψ y s) (𝓝[>] 0) (𝓝 (∫ y, n₀ y * ψ y 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => Bd * |n₀ y|) ?_ ?_
      (h₀.abs.const_mul Bd) ?_
    · exact Eventually.of_forall fun s =>
        h₀.aestronglyMeasurable.mul (hψy s).aestronglyMeasurable
    · filter_upwards [hev] with s hs
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hψB y s (Ioc_subset_Icc_self hs)) (abs_nonneg _)
    · exact Eventually.of_forall fun y =>
        ((((hψs y).tendsto 0).mono_left nhdsWithin_le_nhds).const_mul (n₀ y))
  have h2 : Tendsto (fun s => (∫ y, n y s * ψ y s) - ∫ y, n₀ y * ψ y s) (𝓝[>] 0) (𝓝 0) := by
    have hB : Tendsto (fun t => Bd * ∫ x, |n x t - n₀ x|) (𝓝[>] 0) (𝓝 0) := by
      simpa using hL1.const_mul Bd
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [hev] with s hs
    have hs0 : 0 < s := hs.1
    have hb : ∀ᵐ y ∂volume, ‖ψ y s‖ ≤ Bd :=
      Eventually.of_forall fun y => hψB y s (Ioc_subset_Icc_self hs)
    have hi1 : Integrable fun y => n y s * ψ y s :=
      (hint s hs0).mul_bdd (hψy s).aestronglyMeasurable hb
    have hi2 : Integrable fun y => n₀ y * ψ y s :=
      h₀.mul_bdd (hψy s).aestronglyMeasurable hb
    rw [← integral_sub hi1 hi2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((((hint s hs0).sub h₀).abs).const_mul Bd) ?_
    refine Eventually.of_forall fun y => ?_
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hψB y s (Ioc_subset_Icc_self hs)) (abs_nonneg _)
  simpa using h2.add h1

/-- A uniform bound for the test functions over a compact set of `(T, s)` with `κ > 0`. -/
private lemma testFn_bound_unif {β k g xb : ℝ} {A B Cc : ℝ → ℝ → ℝ}
    (hA : Continuous fun p : ℝ × ℝ => A p.1 p.2) (hB : Continuous fun p : ℝ × ℝ => B p.1 p.2)
    (hC : Continuous fun p : ℝ × ℝ => Cc p.1 p.2) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hne : K.Nonempty) (hκ : ∀ p ∈ K, 0 < κf β k p.1 p.2) :
    ∃ Bd, ∀ p ∈ K, ∀ y, |testFn β k g xb A B Cc p.1 p.2 y| ≤ Bd := by
  have hκc := continuous_κf β k
  have hθc := continuous_θf β k g
  obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => |A p.1 p.2| + |B p.1 p.2| + |Cc p.1 p.2| + |κf β k p.1 p.2| +
      exp (θf β k g p.1 p.2)) (by fun_prop)
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hκc.continuousOn
  refine ⟨_, fun p hp y => (gauss_bounds (hκ p₀ hp₀) (isMinOn_iff.1 hmin p hp)
    (A := A₀) ?_ ?_ ?_ ?_ ?_ (y - xb)).1⟩ <;>
  · have h := hA₀ p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    linarith [abs_nonneg (A p.1 p.2), abs_nonneg (B p.1 p.2), abs_nonneg (Cc p.1 p.2),
      abs_nonneg (κf β k p.1 p.2), exp_pos (θf β k g p.1 p.2)]

/-- A bound for one test function with `κ > 0`. -/
private lemma testFn_bound {β k g xb : ℝ} {A B Cc : ℝ → ℝ → ℝ} {T s : ℝ}
    (hκ : 0 < κf β k T s) : ∃ Bd, ∀ y, |testFn β k g xb A B Cc T s y| ≤ Bd := by
  refine ⟨_, fun y => (gauss_bounds hκ le_rfl (A := |A T s| + |B T s| + |Cc T s| +
    |κf β k T s| + exp (θf β k g T s)) ?_ ?_ ?_ ?_ ?_ (y - xb)).1⟩ <;>
  linarith [abs_nonneg (A T s), abs_nonneg (B T s), abs_nonneg (Cc T s),
    abs_nonneg (κf β k T s), exp_pos (θf β k g T s)]

/-- The ODE system making a test function a solution of the adjoint equation. -/
private def IsFam (β k : ℝ) (A B Cc : ℝ → ℝ → ℝ) : Prop :=
  ∀ T, (∀ s, HasDerivAt (A T) (-(2 * β * Cc T s)) s) ∧
    (∀ s, HasDerivAt (B T) (4 * β * κf β k T s * B T s) s) ∧
    (∀ s, HasDerivAt (Cc T) (8 * β * κf β k T s * Cc T s) s)

/-- **Duality identities.** Along a solution, the time slices paired with the explicit adjoint
solutions are expressed through the initial datum, up to the factor `exp(d ∫ ρ)`. -/
private lemma pre_identities {β γ η d C k : ℝ} (hβ : 0 < β) (hηC : 0 < η + C) (hk : 0 < k)
    (hk2 : 4 * β * k ^ 2 = effectiveGradient η C) {n₀ : ℝ → ℝ} (h₀ : Integrable n₀)
    (hpos : ∀ w : ℝ → ℝ, Continuous w → (∀ y, 0 < w y) → (∃ Bd, ∀ y, w y ≤ Bd) →
      0 < ∫ y, n₀ y * w y)
    {n : ℝ → ℝ → ℝ} (hn : IsSolution β γ η d C n₀ n) :
    ∃ E : ℝ → ℝ, ∃ E₀ : ℝ, 0 < E₀ ∧ (∀ t, 0 < t → 0 < E t) ∧
      (∀ t, 0 < t → HasDerivAt E (d * totalNumber (fun x => n x t) * E t) t) ∧
      ∀ A B Cc : ℝ → ℝ → ℝ, IsFam β k A B Cc → ∀ T s, 0 < s → s < T →
        E s * ∫ y, n y s * testFn β k (effectiveMaxFitness γ η C) (selectedPhenotype η C)
          A B Cc T s y =
        E₀ * ∫ y, n₀ y * testFn β k (effectiveMaxFitness γ η C) (selectedPhenotype η C)
          A B Cc T 0 y := by
  set g := effectiveMaxFitness γ η C with hg
  set xb := selectedPhenotype η C with hxb
  obtain ⟨hntc, hnt, hny, hnyy⟩ := solution_calculus hn
  obtain ⟨hC2, hnn, hint, hρc, hpde, -, hL1⟩ := hn
  -- the factor `E(t) = exp(d ∫₁ᵗ ρ)`
  set ρ : ℝ → ℝ := fun t => totalNumber (fun x => n x t) with hρ
  have hF : ∀ t, 0 < t → HasDerivAt (fun t => ∫ s in (1 : ℝ)..t, ρ s) (ρ t) t := by
    intro t ht
    apply intervalIntegral.integral_hasDerivAt_right
    · refine (hρc.mono fun x hx => ?_).intervalIntegrable
      exact lt_of_lt_of_le (lt_inf_iff.2 ⟨one_pos, ht⟩) hx.1
    · exact hρc.stronglyMeasurableAtFilter isOpen_Ioi t ht
    · exact hρc.continuousAt (Ioi_mem_nhds ht)
  set E : ℝ → ℝ := fun t => exp (d * ∫ s in (1 : ℝ)..t, ρ s) with hEdef
  have hE : ∀ t, 0 < t → HasDerivAt E (d * ρ t * E t) t := by
    intro t ht
    refine (((hF t ht).const_mul d).exp).congr_deriv ?_
    simp only [hEdef]
    ring
  have hEpos : ∀ t, 0 < t → 0 < E t := fun t _ => exp_pos _
  have hEc : ContinuousOn E (Ioi 0) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hEint : ∀ s (ψ : ℝ → ℝ), ∫ y, E s * n y s * ψ y = E s * ∫ y, n y s * ψ y := by
    intro s ψ
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  -- the linear equation solved by `m = E n`
  have hcons : ∀ A B Cc : ℝ → ℝ → ℝ, IsFam β k A B Cc → ∀ T s₁ s₂, 0 < s₁ → s₁ ≤ s₂ →
      s₂ < T → E s₂ * ∫ y, n y s₂ * testFn β k g xb A B Cc T s₂ y =
        E s₁ * ∫ y, n y s₁ * testFn β k g xb A B Cc T s₁ y := by
    intro A B Cc hfam T s₁ s₂ hs₁ hs hs₂
    obtain ⟨hA, hB, hC⟩ := hfam T
    have hsnd : MapsTo (fun p : ℝ × ℝ => p.2) (univ ×ˢ Ioi 0) (Ioi 0) := fun p hp => hp.2
    have hmc : ContinuousOn (fun p : ℝ × ℝ => E p.2 * n p.1 p.2) (univ ×ˢ Ioi 0) :=
      (hEc.comp continuous_snd.continuousOn hsnd).mul hC2.continuousOn
    have hmtc : ContinuousOn (fun p : ℝ × ℝ => E p.2 * (deriv (fun s => n p.1 s) p.2 +
        d * ρ p.2 * n p.1 p.2)) (univ ×ˢ Ioi 0) :=
      (hEc.comp continuous_snd.continuousOn hsnd).mul (hntc.add
        ((continuousOn_const.mul (hρc.comp continuous_snd.continuousOn hsnd)).mul
          hC2.continuousOn))
    have key := conservation (ηC := 4 * β * k ^ 2) (g := g) (xb := xb) hβ
      (m := fun y s => E s * n y s)
      (mt := fun y s => E s * (deriv (fun s => n y s) s + d * ρ s * n y s))
      (my := fun y s => E s * deriv (fun y => n y s) y)
      (myy := fun y s => E s * iteratedDeriv 2 (fun y => n y s) y) hmc hmtc
      (fun y s hs => ((hE s hs).mul (hnt y s hs)).congr_deriv (by ring))
      (fun y s hs => (hny y s hs).const_mul (E s))
      (fun y s hs => (hnyy y s hs).const_mul (E s))
      (fun y s hs => by
        rw [hpde y s hs, fitness_eq hηC.ne', hk2]
        ring)
      (fun y s hs => mul_nonneg (hEpos s hs).le (hnn y s hs))
      (fun s hs => (hint s hs).const_mul (E s))
      ((hEc.mul hρc).congr fun s _ => integral_const_mul _ _)
      hA hB hC (hκ := fun s => hasDerivAt_κf β k T s) (θ := θf β k g T)
      (fun s => hasDerivAt_θf β k g T s) hs₁ hs
      (fun s hs' => κf_pos hβ hk (lt_of_le_of_lt hs'.2 hs₂))
    rw [← hEint, ← hEint]
    exact key
  -- continuity of the test functions
  have hψc : ∀ A B Cc : ℝ → ℝ → ℝ, IsFam β k A B Cc → ∀ T,
      (Continuous (A T) ∧ Continuous (B T) ∧ Continuous (Cc T)) ∧
      (∀ y, Continuous fun s => testFn β k g xb A B Cc T s y) ∧
      (∀ s, Continuous fun y => testFn β k g xb A B Cc T s y) := by
    intro A B Cc hfam T
    obtain ⟨hA, hB, hC⟩ := hfam T
    have hAc : Continuous (A T) := continuous_iff_continuousAt.2 fun s => (hA s).continuousAt
    have hBc : Continuous (B T) := continuous_iff_continuousAt.2 fun s => (hB s).continuousAt
    have hCc : Continuous (Cc T) := continuous_iff_continuousAt.2 fun s => (hC s).continuousAt
    have hκc : Continuous fun s => κf β k T s :=
      (continuous_κf β k).comp (continuous_const.prodMk continuous_id)
    have hθc : Continuous fun s => θf β k g T s :=
      (continuous_θf β k g).comp (continuous_const.prodMk continuous_id)
    refine ⟨⟨hAc, hBc, hCc⟩, fun y => ?_, fun s => ?_⟩ <;> unfold testFn <;> fun_prop
  -- pairing with the initial datum
  have hzero : ∀ A B Cc : ℝ → ℝ → ℝ, IsFam β k A B Cc → ∀ T s₂, 0 < s₂ → s₂ < T →
      Tendsto (fun s => ∫ y, n y s * testFn β k g xb A B Cc T s y) (𝓝[>] 0)
        (𝓝 (∫ y, n₀ y * testFn β k g xb A B Cc T 0 y)) := by
    intro A B Cc hfam T s₂ hs₂ hs₂T
    obtain ⟨⟨hAc, hBc, hCc⟩, hs, hy⟩ := hψc A B Cc hfam T
    obtain ⟨Bd, hBd⟩ := testFn_bound_unif (g := g) (xb := xb) (A := fun _ s => A T s)
      (B := fun _ s => B T s) (Cc := fun _ s => Cc T s) (hAc.comp continuous_snd)
      (hBc.comp continuous_snd) (hCc.comp continuous_snd)
      (isCompact_singleton.prod isCompact_Icc) ⟨(T, 0), rfl, ⟨le_rfl, hs₂.le⟩⟩
      (fun p hp => by
        rw [mem_singleton_iff.1 hp.1]
        exact κf_pos hβ hk (lt_of_le_of_lt hp.2.2 hs₂T))
    exact tendsto_integral_mul_zero h₀ hint hL1 (ψ := fun y s => testFn β k g xb A B Cc T s y)
      hs hy hs₂ fun y s hs' => hBd (T, s) ⟨rfl, hs'⟩ y
  -- the limit of `E` at `0`
  have hfam0 : IsFam β k (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) := fun _ =>
    ⟨fun s => by simpa using hasDerivAt_const s (1 : ℝ),
      fun s => by simpa using hasDerivAt_const s (0 : ℝ),
      fun s => by simpa using hasDerivAt_const s (0 : ℝ)⟩
  set I : ℝ → ℝ := fun s => ∫ y, n y s *
    testFn β k g xb (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) 2 s y with hIdef
  set I₀ := ∫ y, n₀ y * testFn β k g xb (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) 2 0 y
    with hI₀def
  have hI : Tendsto I (𝓝[>] 0) (𝓝 I₀) := hzero _ _ _ hfam0 2 1 one_pos one_lt_two
  have hI₀ : 0 < I₀ := by
    apply hpos
    · exact (hψc _ _ _ hfam0 2).2.2 0
    · intro y
      unfold testFn
      simp only [zero_mul, add_zero]
      positivity
    · obtain ⟨Bd, hBd⟩ := testFn_bound (g := g) (xb := xb) (A := fun _ _ => 1)
        (B := fun _ _ => 0) (Cc := fun _ _ => 0) (κf_pos hβ hk two_pos : 0 < κf β k 2 0)
      exact ⟨Bd, fun y => (le_abs_self _).trans (hBd y)⟩
  have hK : ∀ s ∈ Ioc (0 : ℝ) 1, E 1 * I 1 = E s * I s := fun s hs =>
    hcons _ _ _ hfam0 2 s 1 hs.1 hs.2 one_lt_two
  have hevI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 1 ∧ 0 < I s :=
    Filter.Eventually.and (Ioc_mem_nhdsGT one_pos) (hI.eventually (lt_mem_nhds hI₀))
  obtain ⟨s₀, hs₀, hIs₀⟩ := hevI.exists
  have hKpos : 0 < E 1 * I 1 := by
    rw [hK s₀ hs₀]
    exact mul_pos (hEpos s₀ hs₀.1) hIs₀
  have hE₀ : Tendsto E (𝓝[>] 0) (𝓝 (E 1 * I 1 / I₀)) := by
    refine (tendsto_const_nhds.div hI hI₀.ne').congr' ?_
    filter_upwards [hevI] with s hs
    rw [hK s hs.1]
    exact mul_div_cancel_right₀ _ hs.2.ne'
  refine ⟨E, E 1 * I 1 / I₀, div_pos hKpos hI₀, hEpos, hE, ?_⟩
  intro A B Cc hfam T s hs hsT
  have hlim := hE₀.mul (hzero A B Cc hfam T s hs hsT)
  have hconst : Tendsto (fun s₁ => E s₁ * ∫ y, n y s₁ * testFn β k g xb A B Cc T s₁ y)
      (𝓝[>] 0) (𝓝 (E s * ∫ y, n y s * testFn β k g xb A B Cc T s y)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioc_mem_nhdsGT hs] with s₁ hs₁
      exact hcons A B Cc hfam T s₁ s hs₁.1 hs₁.2 hsT)
  exact tendsto_nhds_unique hconst hlim

/-! ### Passing to the final time -/

private lemma tendsto_seq (T : ℝ) :
    Tendsto (fun j : ℕ => T + 1 / ((j : ℝ) + 1)) atTop (𝓝 T) := by
  simpa using (tendsto_const_nhds (x := T)).add tendsto_one_div_add_atTop_nhds_zero_nat

private lemma seq_mem (T : ℝ) (j : ℕ) : T + 1 / ((j : ℝ) + 1) ∈ Ioc T (T + 1) := by
  have h : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [j.cast_nonneg (α := ℝ)]
  constructor
  · have : 0 < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  · have : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h
    linarith

private lemma continuous_testFn_T {β k g xb : ℝ} {A B Cc : ℝ → ℝ → ℝ}
    (hA : Continuous fun p : ℝ × ℝ => A p.1 p.2) (hB : Continuous fun p : ℝ × ℝ => B p.1 p.2)
    (hC : Continuous fun p : ℝ × ℝ => Cc p.1 p.2) (s y : ℝ) :
    Continuous fun T => testFn β k g xb A B Cc T s y := by
  have h1 : Continuous fun T => A T s := hA.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun T => B T s := hB.comp (continuous_id.prodMk continuous_const)
  have h3 : Continuous fun T => Cc T s := hC.comp (continuous_id.prodMk continuous_const)
  have h4 : Continuous fun T => κf β k T s :=
    (continuous_κf β k).comp (continuous_id.prodMk continuous_const)
  have h5 : Continuous fun T => θf β k g T s :=
    (continuous_θf β k g).comp (continuous_id.prodMk continuous_const)
  unfold testFn
  fun_prop

private lemma continuous_testFn_y {β k g xb : ℝ} {A B Cc : ℝ → ℝ → ℝ} (T s : ℝ) :
    Continuous fun y => testFn β k g xb A B Cc T s y := by
  unfold testFn
  fun_prop

private lemma testFn_self {β k g xb : ℝ} {A B Cc : ℝ → ℝ → ℝ} (T y : ℝ) :
    testFn β k g xb A B Cc T T y = A T T + B T T * (y - xb) + Cc T T * (y - xb) ^ 2 := by
  unfold testFn
  rw [θf_self, κf_self]
  simp

private lemma tendsto_rhs {β k g xb : ℝ} (hβ : 0 < β) (hk : 0 < k) {A B Cc : ℝ → ℝ → ℝ}
    (hA : Continuous fun p : ℝ × ℝ => A p.1 p.2) (hB : Continuous fun p : ℝ × ℝ => B p.1 p.2)
    (hC : Continuous fun p : ℝ × ℝ => Cc p.1 p.2) {n₀ : ℝ → ℝ} (h₀ : Integrable n₀) {T : ℝ}
    (hT : 0 < T) :
    Tendsto (fun j : ℕ => ∫ y, n₀ y * testFn β k g xb A B Cc (T + 1 / ((j : ℝ) + 1)) 0 y)
      atTop (𝓝 (∫ y, n₀ y * testFn β k g xb A B Cc T 0 y)) := by
  obtain ⟨Bd, hBd⟩ := testFn_bound_unif (g := g) (xb := xb) (K := Icc T (T + 1) ×ˢ {0}) hA hB
    hC (isCompact_Icc.prod isCompact_singleton) ⟨(T, 0), ⟨le_rfl, by linarith⟩, rfl⟩
    (fun p hp => by
      rw [mem_singleton_iff.1 hp.2]
      exact κf_pos hβ hk (by linarith [hp.1.1]))
  refine tendsto_integral_filter_of_dominated_convergence (fun y => Bd * |n₀ y|)
    (Eventually.of_forall fun j => h₀.aestronglyMeasurable.mul
      (continuous_testFn_y _ _).aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun y => ?_) (h₀.abs.const_mul Bd)
    (Eventually.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hBd (_, 0) ⟨Ioc_subset_Icc_self (seq_mem T j), rfl⟩ y) (abs_nonneg _)
  · exact (((continuous_testFn_T hA hB hC 0 y).tendsto T).comp (tendsto_seq T)).const_mul (n₀ y)

private lemma tendsto_lhs {β k g xb : ℝ} (hβ : 0 < β) (hk : 0 < k) {A B Cc : ℝ → ℝ → ℝ}
    (hA : Continuous fun p : ℝ × ℝ => A p.1 p.2) (hB : Continuous fun p : ℝ × ℝ => B p.1 p.2)
    (hC : Continuous fun p : ℝ × ℝ => Cc p.1 p.2) {f : ℝ → ℝ} (hf : Integrable f)
    (hf2 : Integrable fun y => f y * (y - xb) ^ 2) (T : ℝ) :
    Tendsto (fun j : ℕ => ∫ y, f y * testFn β k g xb A B Cc (T + 1 / ((j : ℝ) + 1)) T y)
      atTop (𝓝 (∫ y, f y * (A T T + B T T * (y - xb) + Cc T T * (y - xb) ^ 2))) := by
  have h1 : Continuous fun p => A p T := hA.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun p => B p T := hB.comp (continuous_id.prodMk continuous_const)
  have h3 : Continuous fun p => Cc p T := hC.comp (continuous_id.prodMk continuous_const)
  have h5 : Continuous fun p => θf β k g p T :=
    (continuous_θf β k g).comp (continuous_id.prodMk continuous_const)
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc T (T + 1))
    (f := fun p => |A p T| + |B p T| + |Cc p T| + exp (θf β k g p T))
    (by fun_prop : Continuous fun p => |A p T| + |B p T| + |Cc p T| +
      exp (θf β k g p T)).continuousOn
  have hbd : ∀ p ∈ Icc T (T + 1), ∀ y,
      |testFn β k g xb A B Cc p T y| ≤ 2 * A₀ ^ 2 * (1 + (y - xb) ^ 2) := by
    intro p hp y
    have h := hA₀ p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    have hκ0 : 0 ≤ κf β k p T := κf_nonneg hβ hk hp.1
    have ha := abs_nonneg (A p T)
    have hb := abs_nonneg (B p T)
    have hc := abs_nonneg (Cc p T)
    have hθ := exp_pos (θf β k g p T)
    have hz1 : |y - xb| ≤ 1 + (y - xb) ^ 2 := by
      nlinarith [abs_nonneg (y - xb), sq_abs (y - xb)]
    have he : exp (θf β k g p T - κf β k p T * (y - xb) ^ 2) ≤ exp (θf β k g p T) :=
      exp_le_exp.2 (by nlinarith [sq_nonneg (y - xb)])
    have hq : |A p T + B p T * (y - xb) + Cc p T * (y - xb) ^ 2| ≤
        A₀ * (2 + 2 * (y - xb) ^ 2) := by
      have e1 : |B p T * (y - xb)| ≤ A₀ * (1 + (y - xb) ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul (by linarith) hz1 (abs_nonneg _) (by linarith)
      have e2 : |Cc p T * (y - xb) ^ 2| ≤ A₀ * (y - xb) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (y - xb))]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      calc _ ≤ |A p T| + |B p T * (y - xb)| + |Cc p T * (y - xb) ^ 2| := by
            linarith [abs_add_le (A p T + B p T * (y - xb)) (Cc p T * (y - xb) ^ 2),
              abs_add_le (A p T) (B p T * (y - xb))]
        _ ≤ A₀ * (2 + 2 * (y - xb) ^ 2) := by linarith
    unfold testFn
    rw [abs_mul, abs_of_pos (exp_pos _)]
    calc _ ≤ A₀ * (2 + 2 * (y - xb) ^ 2) * exp (θf β k g p T) :=
          mul_le_mul hq he (exp_pos _).le (by nlinarith [sq_nonneg (y - xb)])
      _ ≤ A₀ * (2 + 2 * (y - xb) ^ 2) * A₀ :=
          mul_le_mul_of_nonneg_left (by linarith) (by nlinarith [sq_nonneg (y - xb)])
      _ = 2 * A₀ ^ 2 * (1 + (y - xb) ^ 2) := by ring
  have hlim := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := fun (j : ℕ) y => f y * testFn β k g xb A B Cc (T + 1 / ((j : ℝ) + 1)) T y)
    (f := fun y => f y * testFn β k g xb A B Cc T T y)
    (fun y => 2 * A₀ ^ 2 * (|f y| + |f y * (y - xb) ^ 2|))
    (Eventually.of_forall fun j => hf.aestronglyMeasurable.mul
      (continuous_testFn_y (β := β) (k := k) (g := g) (xb := xb) (A := A) (B := B) (Cc := Cc)
        (T + 1 / ((j : ℝ) + 1)) T).aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul (f y), abs_of_nonneg (sq_nonneg (y - xb))]
      have := hbd _ (Ioc_subset_Icc_self (seq_mem T j)) y
      have := abs_nonneg (f y)
      nlinarith)
    ((hf.abs.add hf2.abs).const_mul _)
    (Eventually.of_forall fun y =>
      (((continuous_testFn_T hA hB hC T y).tendsto T).comp (tendsto_seq T)).const_mul (f y))
  simpa only [testFn_self] using hlim

private lemma isFam_zero (β k : ℝ) : IsFam β k (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) :=
  fun _ => ⟨fun s => by simpa using hasDerivAt_const s (1 : ℝ),
    fun s => by simpa using hasDerivAt_const s (0 : ℝ),
    fun s => by simpa using hasDerivAt_const s (0 : ℝ)⟩

private lemma isFam_one (β k : ℝ) : IsFam β k (fun _ _ => 0) (b₁f β k) (fun _ _ => 0) :=
  fun T => ⟨fun s => by simpa using hasDerivAt_const s (0 : ℝ), fun s => hasDerivAt_b₁f β k T s,
    fun s => by simpa using hasDerivAt_const s (0 : ℝ)⟩

private lemma isFam_two {β k : ℝ} (hk : k ≠ 0) : IsFam β k (a₂f β k) (fun _ _ => 0) (c₂f β k) :=
  fun T => ⟨fun s => hasDerivAt_a₂f hk T s, fun s => by simpa using hasDerivAt_const s (0 : ℝ),
    fun s => hasDerivAt_c₂f β k T s⟩

private lemma continuous_b₁f (β k : ℝ) : Continuous fun p : ℝ × ℝ => b₁f β k p.1 p.2 := by
  have := continuous_Pf β k
  unfold b₁f
  fun_prop

private lemma continuous_a₂f (β k : ℝ) : Continuous fun p : ℝ × ℝ => a₂f β k p.1 p.2 := by
  have := continuous_Pf β k
  unfold a₂f
  fun_prop

private lemma continuous_c₂f (β k : ℝ) : Continuous fun p : ℝ × ℝ => c₂f β k p.1 p.2 := by
  have := continuous_Pf β k
  have := continuous_qf β k
  unfold c₂f
  fun_prop

private lemma b₁f_self (β k T : ℝ) : b₁f β k T T = 1 := by
  rw [b₁f, Pf_self]
  norm_num

private lemma a₂f_self (β k T : ℝ) : a₂f β k T T = 0 := by
  rw [a₂f, Pf_self]
  norm_num

private lemma c₂f_self (β k T : ℝ) : c₂f β k T T = 1 := by
  rw [c₂f, Pf_self, qf_self]
  norm_num

/-- **Moment identities.** The total number, first and second centred moments of a solution at
time `T > 0` are explicit Gaussian integrals of the initial datum, up to the factor
`E(T) / E₀ = exp(d ∫ ρ)`. -/
private lemma moment_identities {β γ η d C k : ℝ} (hβ : 0 < β) (hηC : 0 < η + C) (hk : 0 < k)
    (hk2 : 4 * β * k ^ 2 = effectiveGradient η C) {n₀ : ℝ → ℝ} (h₀ : Integrable n₀)
    (hpos : ∀ w : ℝ → ℝ, Continuous w → (∀ y, 0 < w y) → (∃ Bd, ∀ y, w y ≤ Bd) →
      0 < ∫ y, n₀ y * w y)
    {n : ℝ → ℝ → ℝ} (hn : IsSolution β γ η d C n₀ n) :
    ∃ E : ℝ → ℝ, ∃ E₀ : ℝ, 0 < E₀ ∧ (∀ t, 0 < t → 0 < E t) ∧
      (∀ t, 0 < t → HasDerivAt E (d * totalNumber (fun x => n x t) * E t) t) ∧
      ∀ T, 0 < T → Integrable (fun y => n y T * (y - selectedPhenotype η C) ^ 2) ∧
        E T * ∫ y, n y T = E₀ * ∫ y, n₀ y * testFn β k (effectiveMaxFitness γ η C)
          (selectedPhenotype η C) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) T 0 y ∧
        E T * ∫ y, n y T * (y - selectedPhenotype η C) =
          E₀ * ∫ y, n₀ y * testFn β k (effectiveMaxFitness γ η C)
            (selectedPhenotype η C) (fun _ _ => 0) (b₁f β k) (fun _ _ => 0) T 0 y ∧
        E T * ∫ y, n y T * (y - selectedPhenotype η C) ^ 2 =
          E₀ * ∫ y, n₀ y * testFn β k (effectiveMaxFitness γ η C)
            (selectedPhenotype η C) (a₂f β k) (fun _ _ => 0) (c₂f β k) T 0 y := by
  set g := effectiveMaxFitness γ η C with hg
  set xb := selectedPhenotype η C with hxb
  obtain ⟨E, E₀, hE₀, hEpos, hE, hpre⟩ := pre_identities hβ hηC hk hk2 h₀ hpos hn
  refine ⟨E, E₀, hE₀, hEpos, hE, fun T hT => ?_⟩
  have hint : Integrable (fun y => n y T) := hn.2.2.1 T hT
  have hnn : ∀ y, 0 ≤ n y T := fun y => hn.2.1 y T hT
  have hslice : ∀ A B Cc : ℝ → ℝ → ℝ, IsFam β k A B Cc →
      Continuous (fun p : ℝ × ℝ => A p.1 p.2) → Continuous (fun p : ℝ × ℝ => B p.1 p.2) →
      Continuous (fun p : ℝ × ℝ => Cc p.1 p.2) → Integrable (fun y => n y T * (y - xb) ^ 2) →
      E T * ∫ y, n y T * (A T T + B T T * (y - xb) + Cc T T * (y - xb) ^ 2) =
        E₀ * ∫ y, n₀ y * testFn β k g xb A B Cc T 0 y := by
    intro A B Cc hfam hA hB hC hint2
    have h1 := (tendsto_lhs (g := g) hβ hk hA hB hC hint hint2 T).const_mul (E T)
    have h2 := (tendsto_rhs (g := g) (xb := xb) hβ hk hA hB hC h₀ hT).const_mul E₀
    refine tendsto_nhds_unique h1 (h2.congr fun j => ?_)
    exact (hpre A B Cc hfam _ T hT (seq_mem T j).1).symm
  -- integrability of the second moment, by Fatou's lemma
  have hint2 : Integrable (fun y => n y T * (y - xb) ^ 2) := by
    obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ → ℝ, G = fun (j : ℕ) y => n y T *
        testFn β k g xb (a₂f β k) (fun _ _ => 0) (c₂f β k) (T + 1 / ((j : ℝ) + 1)) T y :=
      ⟨_, rfl⟩
    have hGnn : ∀ j y, 0 ≤ G j y := by
      intro j y
      have hκ := κf_nonneg (k := k) (β := β) hβ hk (seq_mem T j).1.le
      have ha : 0 ≤ a₂f β k (T + 1 / ((j : ℝ) + 1)) T := by
        unfold κf at hκ
        unfold a₂f
        apply div_nonneg _ (by positivity)
        nlinarith
      have hc : 0 ≤ c₂f β k (T + 1 / ((j : ℝ) + 1)) T := by
        have := qf_pos β k (T + 1 / ((j : ℝ) + 1)) T
        unfold c₂f
        positivity
      rw [hG]
      unfold testFn
      exact mul_nonneg (hnn y) (mul_nonneg (by nlinarith [sq_nonneg (y - xb)]) (exp_pos _).le)
    have hGint : ∀ j, Integrable (G j) := by
      intro j
      obtain ⟨Bd, hBd⟩ := testFn_bound (g := g) (xb := xb) (A := a₂f β k)
        (B := fun _ _ => 0) (Cc := c₂f β k)
        (κf_pos hβ hk (seq_mem T j).1 : 0 < κf β k (T + 1 / ((j : ℝ) + 1)) T)
      rw [hG]
      exact hint.mul_bdd (continuous_testFn_y _ _).aestronglyMeasurable
        (Eventually.of_forall hBd)
    have hGlim : Tendsto (fun j => ∫ y, G j y) atTop
        (𝓝 (E₀ * (∫ y, n₀ y * testFn β k g xb (a₂f β k) (fun _ _ => 0) (c₂f β k) T 0 y) /
          E T)) := by
      have h2 := ((tendsto_rhs (g := g) (xb := xb) (B := fun _ _ => 0) hβ hk
        (continuous_a₂f β k) continuous_const
        (continuous_c₂f β k) h₀ hT).const_mul E₀).div_const (E T)
      refine h2.congr fun j => ?_
      rw [← hpre _ _ _ (isFam_two hk.ne') _ T hT (seq_mem T j).1,
        mul_div_cancel_left₀ _ (hEpos T hT).ne', hG]
    refine integrable_of_tendsto (G := G) ?_ (fun j => (hGint j).aestronglyMeasurable) ?_
    · refine Eventually.of_forall fun y => ?_
      have h := (((continuous_testFn_T (β := β) (k := k) (g := g) (xb := xb)
        (B := fun _ _ => 0) (continuous_a₂f β k) continuous_const (continuous_c₂f β k)
          T y).tendsto T).comp (tendsto_seq T)).const_mul (n y T)
      rw [testFn_self, a₂f_self, c₂f_self] at h
      rw [hG]
      simpa using h
    · have hl : (fun j => ∫⁻ y, ‖G j y‖ₑ) = fun j => ENNReal.ofReal (∫ y, G j y) := by
        funext j
        rw [lintegral_eNorm_of_nonneg (hGnn j),
          ofReal_integral_eq_lintegral_ofReal (hGint j) (Eventually.of_forall (hGnn j))]
      rw [hl, (ENNReal.tendsto_ofReal hGlim).liminf_eq]
      exact ENNReal.ofReal_ne_top
  refine ⟨hint2, ?_, ?_, ?_⟩
  · have h := hslice _ _ _ (isFam_zero β k) continuous_const continuous_const continuous_const
      hint2
    simpa using h
  · have h := hslice _ _ _ (isFam_one β k) continuous_const (continuous_b₁f β k)
      continuous_const hint2
    rw [b₁f_self] at h
    simpa using h
  · have h := hslice _ _ _ (isFam_two hk.ne') (continuous_a₂f β k) continuous_const
      (continuous_c₂f β k) hint2
    rw [a₂f_self, c₂f_self] at h
    simpa using h

/-! ### Long-time asymptotics of the total number -/

private lemma tendsto_conv {lam h Hb : ℝ} (hlam : 0 < lam) {H : ℝ → ℝ}
    (hHc : ContinuousOn H (Ioi 0)) (hHb : ∀ t, 0 < t → 0 ≤ H t ∧ H t ≤ Hb)
    (hH : Tendsto H atTop (𝓝 h)) :
    Tendsto (fun T => ∫ s in (1 : ℝ)..T, exp (lam * (s - T)) * H s) atTop (𝓝 (h / lam)) := by
  have hsub : ∀ T, 1 ≤ T → ∫ s in (1 : ℝ)..T, exp (lam * (s - T)) * H s =
      ∫ u in Ioi (0 : ℝ), indicator (Iic (T - 1)) (fun u => exp (-lam * u) * H (T - u)) u := by
    intro T hT
    have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := T - 1)
      (fun s => exp (lam * (s - T)) * H s) T
    rw [sub_sub_cancel, sub_zero] at h1
    rw [← h1, intervalIntegral.integral_of_le (by linarith),
      setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    congr 2
    ring
  have hHb0 : 0 ≤ Hb := (hHb 1 one_pos).1.trans (hHb 1 one_pos).2
  have hlim : Tendsto (fun T => ∫ u in Ioi (0 : ℝ),
      indicator (Iic (T - 1)) (fun u => exp (-lam * u) * H (T - u)) u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), exp (-lam * u) * h)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => Hb * exp (-lam * u)) ?_ ?_
      ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).const_mul Hb) ?_
    · refine Eventually.of_forall fun T => ?_
      rw [aestronglyMeasurable_indicator_iff measurableSet_Iic]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iic
      refine (Continuous.continuousOn (by fun_prop)).mul (hHc.comp
        (by fun_prop : Continuous fun u => T - u).continuousOn fun u hu => ?_)
      simp only [mem_Ioi, mem_Iic] at hu ⊢
      linarith
    · refine Eventually.of_forall fun T => ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      by_cases hu' : u ∈ Iic (T - 1)
      · rw [indicator_of_mem hu', Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm]
        simp only [mem_Iic] at hu'
        simp only [mem_Ioi] at hu
        have := hHb (T - u) (by linarith)
        rw [abs_of_nonneg this.1]
        exact mul_le_mul_of_nonneg_right this.2 (exp_pos _).le
      · rw [indicator_of_notMem hu', norm_zero]
        positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u _ => ?_)
      have h2 : Tendsto (fun T => H (T - u)) atTop (𝓝 h) :=
        (hH.comp (tendsto_atTop_add_const_right atTop (-u) tendsto_id)).congr fun T => by
          simp [sub_eq_add_neg]
      refine (h2.const_mul (exp (-lam * u))).congr' ?_
      filter_upwards [eventually_ge_atTop (u + 1)] with T hT
      rw [indicator_of_mem (by simp only [mem_Iic]; linarith)]
  have hval : ∫ u in Ioi (0 : ℝ), exp (-lam * u) * h = h / lam := by
    rw [integral_mul_const, integral_exp_mul_Ioi (by linarith) 0, mul_zero, exp_zero,
      neg_div_neg_eq, one_div, inv_mul_eq_div]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact (hsub T hT).symm

private lemma tendsto_ratio {lam h Hb c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hh : 0 < h)
    {H : ℝ → ℝ} (hHc : ContinuousOn H (Ioi 0)) (hHb : ∀ t, 0 < t → 0 ≤ H t ∧ H t ≤ Hb)
    (hH : Tendsto H atTop (𝓝 h)) :
    (lam ≤ 0 → Tendsto (fun T => exp (lam * T) * H T /
      (c + d * ∫ s in (1 : ℝ)..T, exp (lam * s) * H s)) atTop (𝓝 0)) ∧
    (0 < lam → Tendsto (fun T => exp (lam * T) * H T /
      (c + d * ∫ s in (1 : ℝ)..T, exp (lam * s) * H s)) atTop (𝓝 (lam / d))) := by
  have hsub1 : ∀ T : ℝ, 1 ≤ T → uIcc 1 T ⊆ Ioi 0 := fun T hT x hx => by
    rw [uIcc_of_le hT] at hx
    exact lt_of_lt_of_le one_pos hx.1
  have hintH : ∀ T : ℝ, 1 ≤ T → IntervalIntegrable H volume 1 T := fun T hT =>
    (hHc.mono (hsub1 T hT)).intervalIntegrable
  have hintE : ∀ T : ℝ, 1 ≤ T → IntervalIntegrable (fun s => exp (lam * s) * H s) volume 1 T :=
    fun T hT =>
      ((Continuous.continuousOn (by fun_prop)).mul (hHc.mono (hsub1 T hT))).intervalIntegrable
  have hJnn : ∀ T : ℝ, 1 ≤ T → 0 ≤ ∫ s in (1 : ℝ)..T, exp (lam * s) * H s := fun T hT =>
    intervalIntegral.integral_nonneg hT fun s hs =>
      mul_nonneg (exp_pos _).le (hHb s (lt_of_lt_of_le one_pos hs.1)).1
  have hRnn : ∀ T : ℝ, 1 ≤ T → 0 ≤ exp (lam * T) * H T /
      (c + d * ∫ s in (1 : ℝ)..T, exp (lam * s) * H s) := fun T hT =>
    div_nonneg (mul_nonneg (exp_pos _).le (hHb T (by linarith)).1)
      (by have := hJnn T hT; positivity)
  constructor
  · intro hlam
    obtain ⟨S, hS⟩ := eventually_atTop.1 (hH.eventually (lt_mem_nhds (half_lt_self hh)))
    set S' := max S 1 with hS'
    have hS'1 : 1 ≤ S' := le_max_right _ _
    have hlow : ∀ T, S' ≤ T → h / 2 * (T - S') ≤ ∫ s in (1 : ℝ)..T, H s := by
      intro T hT
      rw [← intervalIntegral.integral_add_adjacent_intervals (hintH S' hS'1)
        ((hHc.mono fun x hx => by
          rw [uIcc_of_le hT] at hx
          exact lt_of_lt_of_le (lt_of_lt_of_le one_pos hS'1) hx.1).intervalIntegrable)]
      have h1 : 0 ≤ ∫ s in (1 : ℝ)..S', H s := intervalIntegral.integral_nonneg hS'1
        fun s hs => (hHb s (lt_of_lt_of_le one_pos hs.1)).1
      have h2 : ∫ s in S'..T, h / 2 ≤ ∫ s in S'..T, H s := by
        refine intervalIntegral.integral_mono_on hT intervalIntegrable_const
          ((hHc.mono fun x hx => by
            rw [uIcc_of_le hT] at hx
            exact lt_of_lt_of_le (lt_of_lt_of_le one_pos hS'1) hx.1).intervalIntegrable)
          fun s hs => (hS s (le_trans (le_max_left _ _) hs.1)).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      nlinarith
    have hlin : Tendsto (fun T : ℝ => h / 2 * (T - S')) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_atTop_add_const_right atTop (-S') tendsto_id).congr fun T => by
          simp [sub_eq_add_neg])
    have hdiv : Tendsto (fun T => ∫ s in (1 : ℝ)..T, H s) atTop atTop :=
      tendsto_atTop_mono' atTop (by
        filter_upwards [eventually_ge_atTop S'] with T hT
        exact hlow T hT) hlin
    have hup : Tendsto (fun T => Hb / (d * ∫ s in (1 : ℝ)..T, H s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hdiv.const_mul_atTop hd)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with T hT
      exact hRnn T hT
    · filter_upwards [eventually_ge_atTop 1, hdiv.eventually_gt_atTop 0] with T hT hI
      have hJ : exp (lam * T) * ∫ s in (1 : ℝ)..T, H s ≤
          ∫ s in (1 : ℝ)..T, exp (lam * s) * H s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hT ((hintH T hT).const_mul _) (hintE T hT)
          fun s hs => ?_
        exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by nlinarith [hs.2]))
          (hHb s (lt_of_lt_of_le one_pos hs.1)).1
      have hHT := hHb T (by linarith)
      have hE := exp_pos (lam * T)
      calc exp (lam * T) * H T / (c + d * ∫ s in (1 : ℝ)..T, exp (lam * s) * H s)
          ≤ exp (lam * T) * H T / (d * (exp (lam * T) * ∫ s in (1 : ℝ)..T, H s)) := by
            apply div_le_div_of_nonneg_left (mul_nonneg hE.le hHT.1) (mul_pos hd (mul_pos hE hI))
            nlinarith
        _ = H T / (d * ∫ s in (1 : ℝ)..T, H s) := by
            field_simp
        _ ≤ Hb / (d * ∫ s in (1 : ℝ)..T, H s) :=
            div_le_div_of_nonneg_right hHT.2 (by positivity)
  · intro hlam
    have hL := tendsto_conv hlam hHc hHb hH
    have hden : Tendsto (fun T => c * exp (-(lam * T)) +
        d * ∫ s in (1 : ℝ)..T, exp (lam * (s - T)) * H s) atTop (𝓝 (c * 0 + d * (h / lam))) :=
      ((tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith :
        -lam < 0))).congr (fun T => by simp only [Function.comp_apply, id, neg_mul])
        |>.const_mul c).add (hL.const_mul d)
    have hlim := hH.div hden (by positivity)
    have hval : h / (c * 0 + d * (h / lam)) = lam / d := by
      rw [mul_zero, zero_add]
      field_simp
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hJ : ∫ s in (1 : ℝ)..T, exp (lam * (s - T)) * H s =
        exp (-(lam * T)) * ∫ s in (1 : ℝ)..T, exp (lam * s) * H s := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext s
      rw [← mul_assoc, ← exp_add]
      ring_nf
    simp only [Pi.div_apply]
    rw [hJ, exp_neg]
    have hE := exp_pos (lam * T)
    have := hJnn T hT
    field_simp

/-! ### Limits of the explicit coefficients -/

private lemma tendsto_qf (β k : ℝ) (hβk : 0 < β * k) :
    Tendsto (fun T => qf β k T 0) atTop (𝓝 0) := by
  unfold qf
  simp only [sub_zero]
  exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

private lemma tendsto_Pf (β k : ℝ) (hβk : 0 < β * k) :
    Tendsto (fun T => Pf β k T 0) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_qf β k hβk)
  rw [add_zero] at h
  simpa [Pf] using h.inv₀ one_ne_zero

private lemma tendsto_κf (β k : ℝ) (hβk : 0 < β * k) :
    Tendsto (fun T => κf β k T 0) atTop (𝓝 k) := by
  have h := (((tendsto_Pf β k hβk).const_mul 2).sub_const 1).const_mul k
  rw [show k * (2 * 1 - 1) = k by ring] at h
  exact h

private lemma tendsto_b₁f (β k : ℝ) (hβk : 0 < β * k) :
    Tendsto (fun T => b₁f β k T 0) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T => exp (-(4 * β * k) * (T - 0))) atTop (𝓝 0) := by
    simp only [sub_zero]
    exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have h := (h1.const_mul 2).mul (tendsto_Pf β k hβk)
  simpa [b₁f] using h

private lemma tendsto_a₂f (β k : ℝ) (hβk : 0 < β * k) :
    Tendsto (fun T => a₂f β k T 0) atTop (𝓝 (1 / (2 * k))) := by
  have h := (((tendsto_Pf β k hβk).const_mul 2).sub_const 1).div_const (2 * k)
  norm_num at h
  simpa [a₂f] using h

private lemma tendsto_c₂f (β k : ℝ) (hβk : 0 < β * k) :
    Tendsto (fun T => c₂f β k T 0) atTop (𝓝 0) := by
  have h := ((tendsto_qf β k hβk).const_mul 4).mul ((tendsto_Pf β k hβk).pow 2)
  simpa [c₂f] using h

private lemma κf_mono {β k T : ℝ} (hβ : 0 < β) (hk : 0 < k) (hT : 1 ≤ T) :
    κf β k 1 0 ≤ κf β k T 0 := by
  have hq : qf β k T 0 ≤ qf β k 1 0 := by
    unfold qf
    exact exp_le_exp.2 (by nlinarith [mul_pos hβ hk])
  have hP : Pf β k 1 0 ≤ Pf β k T 0 := by
    unfold Pf
    exact inv_anti₀ (by linarith [qf_pos β k T 0]) (by linarith)
  unfold κf
  nlinarith

private lemma Pf_le_one (β k T s : ℝ) : Pf β k T s ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [qf_pos β k T s])

/-- Limit of the normalized pairings `∫ n₀ (a + b z + c z^2) exp(-κ z^2)` at `s = 0`. -/
private lemma tendsto_pairing {β k xb : ℝ} (hβ : 0 < β) (hk : 0 < k) {n₀ : ℝ → ℝ}
    (h₀ : Integrable n₀) {a b c : ℝ → ℝ} {a' b' c' M : ℝ} (ha : Tendsto a atTop (𝓝 a'))
    (hb : Tendsto b atTop (𝓝 b')) (hc : Tendsto c atTop (𝓝 c'))
    (hM : ∀ T, 1 ≤ T → |a T| ≤ M ∧ |b T| ≤ M ∧ |c T| ≤ M) :
    Tendsto (fun T => ∫ y, n₀ y * ((a T + b T * (y - xb) + c T * (y - xb) ^ 2) *
        exp (-(κf β k T 0 * (y - xb) ^ 2)))) atTop
      (𝓝 (∫ y, n₀ y * ((a' + b' * (y - xb) + c' * (y - xb) ^ 2) *
        exp (-(k * (y - xb) ^ 2))))) := by
  have hκ₁ : 0 < κf β k 1 0 := κf_pos hβ hk one_pos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 le_rfl).1
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => |n₀ y| * (M * (2 + 3 / κf β k 1 0 + 2 / κf β k 1 0 ^ 2))) ?_ ?_
    (h₀.abs.mul_const _) ?_
  · exact Eventually.of_forall fun T => h₀.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun y => (a T + b T * (y - xb) + c T * (y - xb) ^ 2) *
        exp (-(κf β k T 0 * (y - xb) ^ 2))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with T hT
    refine Eventually.of_forall fun y => ?_
    obtain ⟨h1, h2, h3⟩ := hM T hT
    have key := cubic_gauss_le (c₃ := 0) hκ₁ (κf_mono hβ hk hT) h1 h2 h3
      (by rw [abs_zero]; exact hM0) (y - xb)
    rw [show a T + b T * (y - xb) + c T * (y - xb) ^ 2 + 0 * (y - xb) ^ 3 =
      a T + b T * (y - xb) + c T * (y - xb) ^ 2 by ring] at key
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left key (abs_nonneg _)
  · refine Eventually.of_forall fun y => ?_
    have hκ := tendsto_κf β k (mul_pos hβ hk)
    exact (((ha.add (hb.mul_const (y - xb))).add (hc.mul_const ((y - xb) ^ 2))).mul
      ((hκ.mul_const ((y - xb) ^ 2)).neg.rexp)).const_mul (n₀ y)

/-- Positivity of pairings of the initial datum with positive bounded weights. -/
private lemma integral_pos_of_pos {n₀ : ℝ → ℝ} (h₀ : Integrable n₀) (h₀nn : ∀ᵐ x, 0 ≤ n₀ x)
    {Ω : Set ℝ} (hΩ : IsCompact Ω) (hΩpos : 0 < volume Ω)
    (h₀pos : ∀ᵐ x ∂volume.restrict Ω, 0 < n₀ x) (w : ℝ → ℝ) (hw : Continuous w)
    (hwpos : ∀ y, 0 < w y) (hwb : ∃ Bd, ∀ y, w y ≤ Bd) : 0 < ∫ y, n₀ y * w y := by
  obtain ⟨Bd, hBd⟩ := hwb
  have hint : Integrable fun y => n₀ y * w y :=
    h₀.mul_bdd hw.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (hwpos y)]
      exact hBd y)
  rw [integral_pos_iff_support_of_nonneg_ae
    (h₀nn.mono fun x hx => mul_nonneg hx (hwpos x).le) hint]
  have hae := (ae_restrict_iff' hΩ.isClosed.measurableSet).1 h₀pos
  refine hΩpos.trans_le (measure_mono_ae ?_)
  filter_upwards [hae] with x hx hxΩ
  exact (mul_pos (hx hxΩ) (hwpos x)).ne'

/-- **Long-time behaviour of the phenotype-structured model under a constant cytotoxic dose.**
Let `β > 0`, `γ > 0`, `η > 0`, `d > 0` and `C ≥ 0`. Let `n₀ : ℝ → ℝ` be integrable and
essentially bounded (`MemLp n₀ 1` and `MemLp n₀ ⊤`), with `n₀ ≥ 0` almost everywhere, and let
`Ω ⊆ ℝ` be a compact set of positive Lebesgue measure on which `n₀ > 0` almost everywhere. Let
`n` be a solution of the model with initial datum `n₀` in the sense of `IsSolution β γ η d C n₀`,
and write `ρ(t)`, `μ(t)` and `σ²(t)` for the total number, mean phenotype and phenotypic variance
of `x ↦ n(x, t)`. With `γ_C = γ - η C / (η + C)` and `η_C = η + C`:

* if `γ_C ≤ (β η_C)^{1/2}`, then `ρ(t) → 0` as `t → ∞`;
* if `γ_C > (β η_C)^{1/2}`, then, as `t → ∞`, `ρ(t) → ρ̄_C = (γ_C - (β η_C)^{1/2}) / d`,
  `μ(t) → x̄_C = C / (η + C)` and `σ²(t) → (β / η_C)^{1/2}`.

Source: T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell
populations through the mathematical lens of phenotype-structured equations", *Biology Direct*
11 (2016), 43, Results and discussion, Theorem 1, Eqs. (9)–(12) (the case `C = 0`), and
Theorem 2, Eqs. (13)–(18) (the case `C > 0`); Appendix 1, Lemma 2, Eq. (23); model and data,
Methods, Eqs. (1)–(7). https://doi.org/10.1186/s13062-016-0143-4 -/
public theorem tendsto_of_isSolution {β γ η d C : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hη : 0 < η) (hd : 0 < d) (hC : 0 ≤ C) {n₀ : ℝ → ℝ} (h₀ : MemLp n₀ 1) (h₀' : MemLp n₀ ⊤)
    (h₀nn : ∀ᵐ x, 0 ≤ n₀ x) {Ω : Set ℝ} (hΩ : IsCompact Ω) (hΩpos : 0 < volume Ω)
    (h₀pos : ∀ᵐ x ∂volume.restrict Ω, 0 < n₀ x) {n : ℝ → ℝ → ℝ}
    (hn : IsSolution β γ η d C n₀ n) :
    (effectiveMaxFitness γ η C ≤ √(β * effectiveGradient η C) →
      Tendsto (fun t => totalNumber (fun x => n x t)) atTop (𝓝 0)) ∧
    (√(β * effectiveGradient η C) < effectiveMaxFitness γ η C →
      Tendsto (fun t => totalNumber (fun x => n x t)) atTop
          (𝓝 (equilibriumSize β γ η d C)) ∧
        Tendsto (fun t => meanPhenotype (fun x => n x t)) atTop (𝓝 (selectedPhenotype η C)) ∧
        Tendsto (fun t => phenotypeVariance (fun x => n x t)) atTop
          (𝓝 (equilibriumVariance β η C)))
    := by
  -- the positivity of `γ` and the boundedness of `n₀` are not needed
  have _ : 0 < γ := hγ
  have _ : MemLp n₀ ⊤ := h₀'
  have hηC : 0 < η + C := by linarith
  have h₀i : Integrable n₀ := memLp_one_iff_integrable.1 h₀
  set ηC := effectiveGradient η C with hηCdef
  have hηC' : 0 < ηC := hηC
  set g := effectiveMaxFitness γ η C with hg
  set xb := selectedPhenotype η C with hxb
  set k := √(β * ηC) / (2 * β) with hkdef
  have hsq : 0 < √(β * ηC) := Real.sqrt_pos.2 (mul_pos hβ hηC')
  have hk : 0 < k := div_pos hsq (by positivity)
  have h2βk : 2 * β * k = √(β * ηC) := by
    rw [hkdef]
    field_simp
  have hk2 : 4 * β * k ^ 2 = ηC := by
    have h1 : (2 * β * k) ^ 2 = β * ηC := by rw [h2βk, sq_sqrt (mul_pos hβ hηC').le]
    apply mul_left_cancel₀ hβ.ne'
    linear_combination h1
  have hβk : 0 < β * k := mul_pos hβ hk
  have hposw := integral_pos_of_pos h₀i h₀nn hΩ hΩpos h₀pos
  obtain ⟨E, E₀, hE₀, hEpos, hE, hmom⟩ := moment_identities hβ hηC hk hk2 h₀i hposw hn
  obtain ⟨Y, hY⟩ : ∃ Y : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ, Y = fun a b c T =>
      ∫ y, n₀ y * ((a T + b T * (y - xb) + c T * (y - xb) ^ 2) *
        exp (-(κf β k T 0 * (y - xb) ^ 2))) := ⟨_, rfl⟩
  have hXY : ∀ (A B Cc : ℝ → ℝ → ℝ) T, ∫ y, n₀ y * testFn β k g xb A B Cc T 0 y =
      exp (θf β k g T 0) * Y (fun T => A T 0) (fun T => B T 0) (fun T => Cc T 0) T := by
    intro A B Cc T
    rw [hY, ← integral_const_mul]
    congr 1
    funext y
    unfold testFn
    rw [sub_eq_add_neg (θf β k g T 0), exp_add]
    ring
  set Y₀ := Y (fun _ => 1) (fun _ => 0) (fun _ => 0) with hY₀
  set Y₁ := Y (fun _ => 0) (fun T => b₁f β k T 0) (fun _ => 0) with hY₁
  set Y₂ := Y (fun T => a₂f β k T 0) (fun _ => 0) (fun T => c₂f β k T 0) with hY₂
  -- the moment identities in normalized form
  have hm : ∀ T, 0 < T → Integrable (fun y => n y T * (y - xb) ^ 2) ∧
      E T * ∫ y, n y T = E₀ * (exp (θf β k g T 0) * Y₀ T) ∧
      E T * ∫ y, n y T * (y - xb) = E₀ * (exp (θf β k g T 0) * Y₁ T) ∧
      E T * ∫ y, n y T * (y - xb) ^ 2 = E₀ * (exp (θf β k g T 0) * Y₂ T) := by
    intro T hT
    obtain ⟨h1, h2, h3, h4⟩ := hmom T hT
    rw [hXY] at h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hint : ∀ T, 0 < T → Integrable (fun y => n y T) := hn.2.2.1
  have hρc : ContinuousOn (fun t => ∫ y, n y t) (Ioi 0) := hn.2.2.2.1
  have hEc : ContinuousOn E (Ioi 0) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  -- the normalized pairings and their limits
  set Z := ∫ y, n₀ y * exp (-(k * (y - xb) ^ 2)) with hZdef
  have hZ : 0 < Z := hposw _ (by fun_prop) (fun y => exp_pos _)
    ⟨1, fun y => exp_le_one_iff.2 (by nlinarith [sq_nonneg (y - xb)])⟩
  have hY₀pos : ∀ T, 0 < T → 0 < Y₀ T := by
    intro T hT
    have hκ := κf_nonneg (β := β) (k := k) hβ hk hT.le
    simp only [hY₀, hY, zero_mul, add_zero, one_mul]
    exact hposw _ (by fun_prop) (fun y => exp_pos _)
      ⟨1, fun y => exp_le_one_iff.2 (by nlinarith [sq_nonneg (y - xb)])⟩
  have hY₀lim : Tendsto Y₀ atTop (𝓝 Z) := by
    have h := tendsto_pairing (xb := xb) hβ hk h₀i (a := fun _ => 1) (b := fun _ => 0)
      (c := fun _ => 0) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds (M := 1)
      (fun T _ => by norm_num)
    have hL : ∫ y, n₀ y * ((1 + 0 * (y - xb) + 0 * (y - xb) ^ 2) *
        exp (-(k * (y - xb) ^ 2))) = Z := by
      rw [hZdef]
      congr 1
      funext y
      ring
    rw [hL] at h
    rw [hY₀, hY]
    exact h
  have hY₁lim : Tendsto Y₁ atTop (𝓝 0) := by
    have hb : ∀ T : ℝ, 1 ≤ T → |b₁f β k T 0| ≤ 2 := by
      intro T hT
      have hP := Pf_pos β k T 0
      have hP1 := Pf_le_one β k T 0
      have he : exp (-(4 * β * k) * (T - 0)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      have he0 := exp_pos (-(4 * β * k) * (T - 0))
      have hpos : 0 < b₁f β k T 0 := by
        unfold b₁f
        positivity
      rw [abs_of_pos hpos]
      unfold b₁f
      nlinarith
    have h := tendsto_pairing (xb := xb) hβ hk h₀i (a := fun _ => 0)
      (b := fun T => b₁f β k T 0) (c := fun _ => 0) tendsto_const_nhds (tendsto_b₁f β k hβk)
      tendsto_const_nhds (M := 2) (fun T hT => ⟨by norm_num, hb T hT, by norm_num⟩)
    have hL : ∫ y, n₀ y * ((0 + 0 * (y - xb) + 0 * (y - xb) ^ 2) *
        exp (-(k * (y - xb) ^ 2))) = 0 := by simp
    rw [hL] at h
    rw [hY₁, hY]
    exact h
  have hY₂lim : Tendsto Y₂ atTop (𝓝 (1 / (2 * k) * Z)) := by
    have hb : ∀ T : ℝ, 1 ≤ T → |a₂f β k T 0| ≤ 1 / (2 * k) + 4 ∧
        |c₂f β k T 0| ≤ 1 / (2 * k) + 4 := by
      intro T hT
      have hP := Pf_pos β k T 0
      have hP1 := Pf_le_one β k T 0
      have hκ := κf_nonneg (β := β) (k := k) hβ hk (by linarith : (0 : ℝ) ≤ T)
      have hq : qf β k T 0 ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      have hq0 := qf_pos β k T 0
      have h2k : 0 < 1 / (2 * k) := by positivity
      constructor
      · have h2P : 0 ≤ 2 * Pf β k T 0 - 1 := by
          unfold κf at hκ
          nlinarith
        have ha0 : 0 ≤ a₂f β k T 0 := div_nonneg h2P (by positivity)
        rw [abs_of_nonneg ha0]
        unfold a₂f
        have : (2 * Pf β k T 0 - 1) / (2 * k) ≤ 1 / (2 * k) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      · have hc0 : 0 ≤ c₂f β k T 0 := by
          unfold c₂f
          positivity
        rw [abs_of_nonneg hc0]
        unfold c₂f
        have : Pf β k T 0 ^ 2 ≤ 1 := by nlinarith
        nlinarith
    have h := tendsto_pairing (xb := xb) hβ hk h₀i (a := fun T => a₂f β k T 0)
      (b := fun _ => 0) (c := fun T => c₂f β k T 0) (tendsto_a₂f β k hβk) tendsto_const_nhds
      (tendsto_c₂f β k hβk) (M := 1 / (2 * k) + 4)
      (fun T hT => ⟨(hb T hT).1, by simp only [abs_zero]; positivity, (hb T hT).2⟩)
    have hL : ∫ y, n₀ y * ((1 / (2 * k) + 0 * (y - xb) + 0 * (y - xb) ^ 2) *
        exp (-(k * (y - xb) ^ 2))) = 1 / (2 * k) * Z := by
      rw [hZdef, ← integral_const_mul]
      congr 1
      funext y
      ring
    rw [hL] at h
    rw [hY₂, hY]
    exact h
  have hr₁ : Tendsto (fun T => Y₁ T / Y₀ T) atTop (𝓝 0) := by
    have h := hY₁lim.div hY₀lim hZ.ne'
    rw [zero_div] at h
    exact h
  have hr₂ : Tendsto (fun T => Y₂ T / Y₀ T) atTop (𝓝 (1 / (2 * k))) := by
    have h := hY₂lim.div hY₀lim hZ.ne'
    rwa [mul_div_assoc, div_self hZ.ne', mul_one] at h
  -- moments of the solution through the normalized pairings
  have hmom' : ∀ T, 0 < T → 0 < ∫ y, n y T ∧
      (∫ y, n y T * (y - xb)) = Y₁ T / Y₀ T * ∫ y, n y T ∧
      (∫ y, n y T * (y - xb) ^ 2) = Y₂ T / Y₀ T * ∫ y, n y T := by
    intro T hT
    obtain ⟨-, h0, h1, h2⟩ := hm T hT
    have hET := hEpos T hT
    have hY0 := hY₀pos T hT
    have hexp := exp_pos (θf β k g T 0)
    have hN0 : ∫ y, n y T = E₀ * (exp (θf β k g T 0) * Y₀ T) / E T :=
      eq_div_of_mul_eq hET.ne' (by rw [mul_comm]; exact h0)
    have hN1 : ∫ y, n y T * (y - xb) = E₀ * (exp (θf β k g T 0) * Y₁ T) / E T :=
      eq_div_of_mul_eq hET.ne' (by rw [mul_comm]; exact h1)
    have hN2 : ∫ y, n y T * (y - xb) ^ 2 = E₀ * (exp (θf β k g T 0) * Y₂ T) / E T :=
      eq_div_of_mul_eq hET.ne' (by rw [mul_comm]; exact h2)
    refine ⟨by rw [hN0]; positivity, ?_, ?_⟩
    · rw [hN0, hN1]
      field_simp
    · rw [hN0, hN2]
      field_simp
  have hint1 : ∀ T, 0 < T → Integrable (fun y => n y T * (y - xb)) := by
    intro T hT
    refine Integrable.mono' ((hint T hT).abs.add (hm T hT).1.abs)
      ((hint T hT).aestronglyMeasurable.mul (by fun_prop : Continuous fun y : ℝ =>
        y - xb).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (y - xb))]
    have hn0 := abs_nonneg (n y T)
    have hz : |y - xb| ≤ 1 + (y - xb) ^ 2 := by
      nlinarith [abs_nonneg (y - xb), sq_abs (y - xb)]
    nlinarith [mul_le_mul_of_nonneg_left hz hn0]
  have hmean : ∀ T, 0 < T → meanPhenotype (fun x => n x T) = Y₁ T / Y₀ T + xb := by
    intro T hT
    obtain ⟨hN, h1, -⟩ := hmom' T hT
    unfold meanPhenotype totalNumber
    beta_reduce
    have e : (fun x => x * n x T) = fun x => n x T * (x - xb) + xb * n x T := by
      funext x
      ring
    rw [e, integral_add (hint1 T hT) ((hint T hT).const_mul xb), integral_const_mul, h1]
    field_simp
  have hvar : ∀ T, 0 < T →
      phenotypeVariance (fun x => n x T) = Y₂ T / Y₀ T - (Y₁ T / Y₀ T) ^ 2 := by
    intro T hT
    obtain ⟨hN, h1, h2⟩ := hmom' T hT
    unfold phenotypeVariance
    rw [hmean T hT]
    unfold totalNumber
    beta_reduce
    have i1 : Integrable fun x => n x T * (x - xb) ^ 2 + 2 * xb * (n x T * (x - xb)) :=
      (hm T hT).1.add ((hint1 T hT).const_mul _)
    have i2 : Integrable fun x => 2 * xb * (n x T * (x - xb)) := (hint1 T hT).const_mul _
    have e : (fun x => x ^ 2 * n x T) = fun x => n x T * (x - xb) ^ 2 +
        2 * xb * (n x T * (x - xb)) + xb ^ 2 * n x T := by
      funext x
      ring
    rw [e, integral_add i1 ((hint T hT).const_mul _), integral_add (hm T hT).1 i2,
      integral_const_mul, integral_const_mul, h1, h2]
    have hY0 := (hY₀pos T hT).ne'
    have hN' := hN.ne'
    field_simp
    ring
  -- the total number
  set lam := g - 2 * β * k with hlam
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ,
      H = fun T => E₀ * exp ((log 2 - log (1 + qf β k T 0)) / 2) * Y₀ T := ⟨_, rfl⟩
  have hθ : ∀ T, exp (θf β k g T 0) =
      exp (lam * T) * exp ((log 2 - log (1 + qf β k T 0)) / 2) := by
    intro T
    rw [θf, ← exp_add]
    congr 1
    ring
  have hρH : ∀ T, 0 < T → E T * ∫ y, n y T = exp (lam * T) * H T := by
    intro T hT
    rw [(hm T hT).2.1, hθ, hH]
    ring
  have hHc : ContinuousOn H (Ioi 0) := by
    refine ((hEc.mul hρc).mul (Continuous.continuousOn (by fun_prop :
      Continuous fun T => exp (-(lam * T))))).congr fun T hT => ?_
    simp only [Pi.mul_apply]
    rw [hρH T hT, mul_comm (exp (lam * T)) (H T), mul_assoc, ← exp_add, add_neg_cancel,
      exp_zero, mul_one]
  have hHb : ∀ T, 0 < T → 0 ≤ H T ∧ H T ≤ E₀ * exp (log 2 / 2) * ∫ y, |n₀ y| := by
    intro T hT
    have hY0 := hY₀pos T hT
    have hlog : 0 ≤ log (1 + qf β k T 0) := Real.log_nonneg (by linarith [qf_pos β k T 0])
    have hexp : exp ((log 2 - log (1 + qf β k T 0)) / 2) ≤ exp (log 2 / 2) :=
      exp_le_exp.2 (by linarith)
    have hYle : Y₀ T ≤ ∫ y, |n₀ y| := by
      have hκ := κf_nonneg (β := β) (k := k) hβ hk hT.le
      have he1 : ∀ y, exp (-(κf β k T 0 * (y - xb) ^ 2)) ≤ 1 := fun y =>
        exp_le_one_iff.2 (by nlinarith [sq_nonneg (y - xb)])
      simp only [hY₀, hY, zero_mul, add_zero, one_mul]
      refine integral_mono (h₀i.mul_bdd (by fun_prop : Continuous fun y =>
        exp (-(κf β k T 0 * (y - xb) ^ 2))).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
            exact he1 y)) h₀i.abs fun y => ?_
      calc n₀ y * exp (-(κf β k T 0 * (y - xb) ^ 2))
          ≤ |n₀ y| * exp (-(κf β k T 0 * (y - xb) ^ 2)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le
        _ ≤ |n₀ y| := mul_le_of_le_one_right (abs_nonneg _) (he1 y)
    simp only [hH]
    refine ⟨(mul_pos (mul_pos hE₀ (exp_pos _)) hY0).le, ?_⟩
    calc E₀ * exp ((log 2 - log (1 + qf β k T 0)) / 2) * Y₀ T
        ≤ E₀ * exp (log 2 / 2) * Y₀ T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hE₀.le) hY0.le
      _ ≤ E₀ * exp (log 2 / 2) * ∫ y, |n₀ y| :=
          mul_le_mul_of_nonneg_left hYle (mul_pos hE₀ (exp_pos _)).le
  have hHlim : Tendsto H atTop (𝓝 (E₀ * exp ((log 2 - log (1 + 0)) / 2) * Z)) := by
    rw [hH]
    exact (tendsto_const_nhds.mul (((tendsto_const_nhds.sub ((tendsto_const_nhds.add
      (tendsto_qf β k hβk)).log (by norm_num))).div_const 2).rexp)).mul hY₀lim
  have hh : 0 < E₀ * exp ((log 2 - log (1 + 0)) / 2) * Z :=
    mul_pos (mul_pos hE₀ (exp_pos _)) hZ
  have hEformula : ∀ T, 1 ≤ T → E T = E 1 + d * ∫ s in (1 : ℝ)..T, exp (lam * s) * H s := by
    intro T hT
    have hsub : uIcc 1 T ⊆ Ioi 0 := fun x hx => by
      rw [uIcc_of_le hT] at hx
      exact lt_of_lt_of_le one_pos hx.1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := E)
      (f' := fun s => d * (∫ y, n y s) * E s) (fun s hs => hE s (hsub hs))
      (((continuousOn_const.mul hρc).mul hEc).mono hsub).intervalIntegrable
    have hcongr : ∫ s in (1 : ℝ)..T, d * (∫ y, n y s) * E s =
        d * ∫ s in (1 : ℝ)..T, exp (lam * s) * H s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [mul_assoc, mul_comm (∫ y, n y s), hρH s (hsub hs)]
    linarith
  have hρformula : ∀ T, 1 ≤ T → ∫ y, n y T =
      exp (lam * T) * H T / (E 1 + d * ∫ s in (1 : ℝ)..T, exp (lam * s) * H s) := by
    intro T hT
    rw [← hEformula T hT]
    exact eq_div_of_mul_eq (hEpos T (by linarith)).ne'
      (by rw [mul_comm]; exact hρH T (by linarith))
  have hratio := tendsto_ratio (lam := lam) (c := E 1) (hEpos 1 one_pos) hd hh hHc hHb hHlim
  have hρev : ∀ᶠ T in atTop, exp (lam * T) * H T /
      (E 1 + d * ∫ s in (1 : ℝ)..T, exp (lam * s) * H s) = totalNumber (fun x => n x T) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact (hρformula T hT).symm
  have hlamiff : lam ≤ 0 ↔ g ≤ √(β * ηC) := by
    rw [hlam, h2βk]
    constructor <;> intro h <;> linarith
  refine ⟨fun hle => (hratio.1 (hlamiff.2 hle)).congr' hρev, fun hlt => ⟨?_, ?_, ?_⟩⟩
  · have hlam0 : 0 < lam := by
      rw [hlam, h2βk]
      linarith
    have hsize : equilibriumSize β γ η d C = lam / d := by
      unfold equilibriumSize
      rw [hlam, h2βk]
    rw [hsize]
    exact (hratio.2 hlam0).congr' hρev
  · have h := hr₁.add_const xb
    rw [zero_add] at h
    exact h.congr' (by
      filter_upwards [eventually_gt_atTop 0] with T hT
      exact (hmean T hT).symm)
  · have h := hr₂.sub (hr₁.pow 2)
    have hv : equilibriumVariance β η C = 1 / (2 * k) - 0 ^ 2 := by
      unfold equilibriumVariance
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero,
        show β / ηC = (1 / (2 * k)) ^ 2 by
          rw [← hk2]
          field_simp
          norm_num]
      exact Real.sqrt_sq (by positivity)
    rw [hv]
    exact h.congr' (by
      filter_upwards [eventually_gt_atTop 0] with T hT
      exact (hvar T hT).symm)

end WantedExt.Biology.CancerGenomics.CytotoxicPhenotypeEquilibriumWanted
