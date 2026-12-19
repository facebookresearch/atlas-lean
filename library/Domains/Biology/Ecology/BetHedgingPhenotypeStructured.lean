/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # Competing phenotype-structured populations in fluctuating environments

Two populations $H$ and $L$ (Ardaševa, Gatenby, Anderson, Byrne, Maini and Lorenzi) with phenotype
densities $n_i(x, t)$ over $x \in \mathbb{R}$ grow at the net proliferation rate
$p(x, S(t)) = \gamma\big(g(S(t)) - (x - \varphi(S(t)))^2\big)$ set by a nutrient level $S(t) \ge 0$,
compete through their total mass at rate $d$, and diffuse in phenotype at the rates
$\beta_H > \beta_L > 0$ of spontaneous phenotypic variation. Gaussian profiles solve the model when
their mass, mean and inverse variance solve a system of ordinary differential equations, and the
analysis of that system gives the long-run behaviour. In a constant environment the less variable
population $L$ excludes $H$, or both die out. In a periodic environment both die out when the
long-run fitness cost $\Lambda_i$ of each is at least $\frac{\gamma}{T}\int_0^T g$, and a
population whose cost is the smaller one and below that bound excludes the other.

## Main results

- `fitness_landscape`: the fittest phenotype $\varphi(S) = 1/(1+S)$ lies in $(0, 1]$, decreases in
  $S$ from $\varphi(0) = 1$, and maximizes $p(\cdot, S)$, with maximum $\gamma g(S)$.
- `gaussian_solves`: the Gaussian profile with mass $\rho_i$, mean $\mu_i$ and inverse variance
  $v_i$ solves the model when $(\rho_i, \mu_i, v_i)$ solve the reduced system, and its mass is
  $\rho_i$.
- `inverseVariance_tendsto`: the variance $1/v_i$ tends to $\sqrt{\beta_i/\gamma}$ exponentially
  fast.
- `constant_environment`: for a constant nutrient level, $\rho_H \to 0$, and $\rho_L$ dies out when
  $\sqrt{\gamma\beta_L} \ge \gamma\bar g$ and otherwise tends to
  $(\gamma\bar g - \sqrt{\gamma\beta_L})/d$, with $\mu_L \to \bar\varphi$ and
  $\sigma_L^2 \to \sqrt{\beta_L/\gamma}$.
- `periodic_mean`: for a periodic nutrient level, the mean approaches the unique periodic solution
  $u_i$ of $u' = 2\sqrt{\gamma\beta_i}\,(\varphi - u)$, whose average is that of $\varphi$.
- `periodic_threshold`: both populations die out when
  $\min_i \Lambda_i \ge \frac{\gamma}{T}\int_0^T g$; when one $\Lambda_i$ is the smaller and below
  that bound, its population approaches a periodic mass $w_i$ with average
  $\frac{1}{d}\big(\frac{\gamma}{T}\int_0^T g - \Lambda_i\big)$ and the other dies out.

## Notes

The reduced system is stated for the masses, means and inverse variances (`IsReducedPopulation`),
and `gaussian_solves` shows that the Gaussian profiles they define solve the model. Not stated here:
that every solution of the model with Gaussian initial data has this Gaussian form, which needs
uniqueness for the model. The proofs apply variation of constants for linear equations with
asymptotically periodic coefficients to the means, to the ratio of the masses and to the reciprocal
mass; continuity of the nutrient level is enough where the source assumes Lipschitz continuity.

## References

- A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini and T. Lorenzi,
  "Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating
  environments", J. Math. Biol. 80(3) (2020), 775–807, https://doi.org/10.1007/s00285-019-01441-5,
  read as the Europe PMC full text (PMCID PMC7028828): Section 2 ((1)–(12)), Proposition 1, Theorem
  3, Lemmas 1 and 2, and Theorem 4.
-/

@[expose] public section

namespace Domains.Biology.Ecology.BetHedgingPhenotypeStructured

open Filter Topology MeasureTheory Real Set

-- The fittest phenotype `φ(S) = 1 / (1 + S)` at the nutrient level `S`.
@[nolint docBlame]
noncomputable def fittest (S : ℝ) : ℝ := 1 / (1 + S)

-- The rescaled maximal fitness `g(S) = S / (1 + S) + 1 / (1 + S) ^ 2` at the nutrient level `S`.
@[nolint docBlame]
noncomputable def maxFitness (S : ℝ) : ℝ := S / (1 + S) + 1 / (1 + S) ^ 2

-- The Gaussian profile of mass `ρ`, mean `μ` and inverse variance `v`.
@[nolint docBlame]
noncomputable def gaussianProfile (ρ μ v x : ℝ) : ℝ :=
  ρ * √(v / (2 * π)) * exp (-(v * (x - μ) ^ 2) / 2)

/-- **The quadratic fitness landscape of the nutrient model.** For a maximal proliferation rate
$\gamma > 0$ and a nutrient level $S \ge 0$, let $\varphi(S) = \frac{1}{1+S}$,
$g(S) = \frac{S}{1+S} + \frac{1}{(1+S)^2}$ and, for a phenotype $x \in \mathbb{R}$,
$p(x, S) = \gamma\big(g(S) - (x - \varphi(S))^2\big)$, the net proliferation rate. Then
$0 < \varphi(S) \le 1$, $\varphi(0) = 1$, and $\varphi$ is strictly decreasing on $[0, \infty)$.
Moreover $p(x, S) \le \gamma g(S)$ for every $x$, with equality exactly when $x = \varphi(S)$:
$\varphi(S)$ is the fittest phenotype and $\gamma g(S)$ the maximal fitness.

Source: A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini and T. Lorenzi,
"Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating
environments", J. Math. Biol. 80(3) (2020), 775–807, Section 2, (7)–(11), which is stated there for
nutrient levels $S \ge 0$ and the case $\zeta = \gamma$ of (10); the strict positivity of $\varphi$,
the equality case and the proofs are derived here. -/
theorem fitness_landscape {γ : ℝ} (hγ : 0 < γ) :
    (∀ S, 0 ≤ S → 0 < fittest S ∧ fittest S ≤ 1) ∧ fittest 0 = 1 ∧ StrictAntiOn fittest (Ici 0) ∧
      ∀ S x, γ * (maxFitness S - (x - fittest S) ^ 2) ≤ γ * maxFitness S ∧
        (γ * (maxFitness S - (x - fittest S) ^ 2) = γ * maxFitness S ↔ x = fittest S) := by
  refine ⟨fun S hS => ⟨?_, ?_⟩, by simp [fittest], fun a ha b hb hab => ?_, fun S x => ⟨?_, ?_⟩⟩
  · unfold fittest; positivity
  · unfold fittest; rw [div_le_one (by linarith)]; linarith
  · unfold fittest
    exact one_div_lt_one_div_of_lt (by linarith [mem_Ici.1 ha]) (by linarith)
  · nlinarith [sq_nonneg (x - fittest S)]
  · constructor
    · intro h
      have : (x - fittest S) ^ 2 = 0 := by
        have h2 : γ * (x - fittest S) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.1 h2).resolve_left hγ.ne'
      exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
    · rintro rfl; simp

/-! ### The inverse variance -/

-- A function with zero derivative on `[a, ∞)` is constant there.
private theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a : ℝ} (hf : ∀ t, a ≤ t → HasDerivAt f 0 t)
    {t : ℝ} (ht : a ≤ t) : f t = f a :=
  constant_of_has_deriv_right_zero
    (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hf x hx.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

-- The inverse variance stays above `min v₀ k / 2`, with `k = √(γ / β)`.
private theorem v_lower {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) {v : ℝ → ℝ}
    (hv : ∀ t, 0 ≤ t → HasDerivAt v (2 * (γ - β * v t ^ 2)) t) (hv0 : 0 < v 0) {t : ℝ}
    (ht : 0 ≤ t) : min (v 0) √(γ / β) / 2 ≤ v t := by
  set m := min (v 0) √(γ / β) / 2
  have hk : 0 < √(γ / β) := Real.sqrt_pos.2 (div_pos hγ hβ)
  have hm0 : 0 < m := by positivity
  have hmk : m < √(γ / β) := by
    have := min_le_right (v 0) √(γ / β); simp only [m]; linarith
  have hmsq : β * m ^ 2 < γ := by
    have h1 : m ^ 2 < γ / β := by
      have := Real.sq_sqrt (div_pos hγ hβ).le
      nlinarith
    rwa [lt_div_iff₀ hβ, mul_comm] at h1
  have key := image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := t) (f := fun s => -v s)
    (f' := fun s => -(2 * (γ - β * v s ^ 2))) (B := fun _ => -m) (B' := fun _ => 0)
    (fun s hs => (hv s hs.1).neg.continuousAt.continuousWithinAt)
    (fun s hs => (hv s hs.1).neg.hasDerivWithinAt)
    (by simp only [m]; have := min_le_left (v 0) √(γ / β); linarith)
    continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
    (fun s _ hs => by
      have : v s = m := by linarith
      rw [this]; linarith)
  have := key ⟨ht, le_rfl⟩
  linarith

-- `v - k` decays like `exp (-2 √(γ β) t)`.
private theorem v_sub_le {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) {v : ℝ → ℝ}
    (hv : ∀ t, 0 ≤ t → HasDerivAt v (2 * (γ - β * v t ^ 2)) t) (hv0 : 0 < v 0) {t : ℝ}
    (ht : 0 ≤ t) : |v t - √(γ / β)| ≤ |v 0 - √(γ / β)| * exp (-(2 * √(γ * β) * t)) := by
  set k := √(γ / β) with hk_def
  have hk : 0 < k := Real.sqrt_pos.2 (div_pos hγ hβ)
  have hkk : β * k ^ 2 = γ := by
    rw [hk_def, Real.sq_sqrt (div_pos hγ hβ).le]; field_simp
  have hbk : β * k = √(γ * β) := by
    rw [hk_def, ← Real.sqrt_sq hβ.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ.le]
    congr 1; field_simp
  set vc : ℝ → ℝ := fun r => v (max r 0)
  have hvc : Continuous vc := by
    have hcont : ContinuousOn v (Ici 0) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
    exact hcont.comp_continuous (continuous_id.max continuous_const) fun r => le_max_right r 0
  set F : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, (vc r + k)
  have hF : ∀ s, HasDerivAt F (vc s + k) s := fun s =>
    ((hvc.add continuous_const).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hh : ∀ s, 0 ≤ s → HasDerivAt (fun r => (v r - k) * exp (2 * β * F r)) 0 s := by
    intro s hs
    have := ((hv s hs).sub_const k).mul (((hF s).const_mul (2 * β)).exp)
    convert this using 1
    simp only [vc, max_eq_left hs]
    linear_combination (2 * exp (2 * β * F s)) * hkk
  have h1 := eq_of_hasDerivAt_zero hh ht
  simp only [F, intervalIntegral.integral_same, mul_zero, exp_zero, mul_one] at h1
  have hFt : k * t ≤ F t := by
    have : ∫ r in (0 : ℝ)..t, k ≤ ∫ r in (0 : ℝ)..t, (vc r + k) :=
      intervalIntegral.integral_mono_on ht intervalIntegrable_const
        ((hvc.add continuous_const).intervalIntegrable _ _) fun r hr => by
          have := v_lower hγ hβ hv hv0 hr.1
          have : 0 < min (v 0) k / 2 := by positivity
          simp only [vc, max_eq_left hr.1]; linarith
    simpa [mul_comm] using this
  have h2 : v t - k = (v 0 - k) * exp (-(2 * β * F t)) := by
    rw [← h1, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [h2, abs_mul, abs_of_pos (exp_pos _)]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (abs_nonneg _)
  rw [← hbk]
  nlinarith

/-- **The phenotypic variance converges exponentially fast.** Let $\gamma, \beta > 0$ be a maximal
proliferation rate and a rate of spontaneous phenotypic variation, and let
$v : \mathbb{R} \to \mathbb{R}$ satisfy $v(0) > 0$ and $v'(t) = 2(\gamma - \beta v(t)^2)$ for every
$t \ge 0$, the equation of the inverse variance $v = 1/\sigma^2$ of a Gaussian phenotype
distribution. Then $v(t) > 0$ for every $t \ge 0$, and the variance $\sigma^2(t) = 1/v(t)$ tends to
$\sqrt{\beta/\gamma}$ exponentially fast: there is a constant $C$ with
$|1/v(t) - \sqrt{\beta/\gamma}| \le C e^{-2\sqrt{\gamma\beta}\,t}$ for every $t \ge 0$.

Source: A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini and T. Lorenzi,
"Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating
environments", J. Math. Biol. 80(3) (2020), 775–807, proof of Theorem 3, Step 1, (29) and (30),
which is stated there for the inverse variances of the Gaussian solutions; the bound and the proof
are derived here. -/
theorem inverseVariance_tendsto {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) {v : ℝ → ℝ}
    (hv : ∀ t, 0 ≤ t → HasDerivAt v (2 * (γ - β * v t ^ 2)) t) (hv0 : 0 < v 0) :
    (∀ t, 0 ≤ t → 0 < v t) ∧
      ∃ C, ∀ t, 0 ≤ t → |1 / v t - √(β / γ)| ≤ C * exp (-(2 * √(γ * β) * t)) := by
  set k := √(γ / β) with hk_def
  have hk : 0 < k := Real.sqrt_pos.2 (div_pos hγ hβ)
  set m := min (v 0) k / 2
  have hm : 0 < m := by positivity
  have hpos : ∀ t, 0 ≤ t → 0 < v t := fun t ht => lt_of_lt_of_le hm (v_lower hγ hβ hv hv0 ht)
  have hinv : √(β / γ) = 1 / k := by
    rw [hk_def, one_div, ← Real.sqrt_inv, inv_div]
  refine ⟨hpos, |v 0 - k| / (m * k), fun t ht => ?_⟩
  have hvt := hpos t ht
  have hlow := v_lower hγ hβ hv hv0 ht
  rw [hinv, div_sub_div _ _ hvt.ne' hk.ne', one_mul, mul_one, abs_div, abs_of_pos (mul_pos hvt hk),
    abs_sub_comm]
  calc |v t - k| / (v t * k) ≤ |v 0 - k| * exp (-(2 * √(γ * β) * t)) / (m * k) := by
        apply div_le_div₀ (by positivity) (v_sub_le hγ hβ hv hv0 ht) (by positivity)
        exact mul_le_mul_of_nonneg_right hlow hk.le
    _ = |v 0 - k| / (m * k) * exp (-(2 * √(γ * β) * t)) := by ring

/-! ### The Gaussian profiles -/

-- The Gaussian profile is `ρ` times Mathlib's Gaussian density of mean `μ` and variance `1 / v`.
private theorem gaussianProfile_eq {ρ μ v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussianProfile ρ μ v x = ρ * ProbabilityTheory.gaussianPDFReal μ (v⁻¹).toNNReal x := by
  unfold gaussianProfile ProbabilityTheory.gaussianPDFReal
  rw [Real.coe_toNNReal _ (inv_pos.2 hv).le, mul_assoc]
  congr 2
  · rw [← Real.sqrt_inv]; congr 1; field_simp
  · congr 1; field_simp

private theorem integral_gaussianProfile {ρ μ v : ℝ} (hv : 0 < v) :
    ∫ x, gaussianProfile ρ μ v x = ρ := by
  simp_rw [gaussianProfile_eq hv]
  rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one, mul_one]
  simp only [ne_eq, Real.toNNReal_eq_zero, not_le]
  exact inv_pos.2 hv

private theorem hasDerivAt_gaussianProfile_x (ρ μ v y : ℝ) :
    HasDerivAt (fun x => gaussianProfile ρ μ v x)
      (gaussianProfile ρ μ v y * (-(v * (y - μ)))) y := by
  unfold gaussianProfile
  have h1 : HasDerivAt (fun x => -(v * (x - μ) ^ 2) / 2) (-(v * (2 * (y - μ))) / 2) y := by
    have := (((hasDerivAt_id y).sub_const μ).pow 2).const_mul v |>.neg |>.div_const 2
    convert this using 1 <;> simp [id]
  have := h1.exp.const_mul (ρ * √(v / (2 * π)))
  convert this using 1
  ring

private theorem deriv_gaussianProfile_x (ρ μ v : ℝ) :
    deriv (fun x => gaussianProfile ρ μ v x) =
      fun y => gaussianProfile ρ μ v y * (-(v * (y - μ))) :=
  funext fun y => (hasDerivAt_gaussianProfile_x ρ μ v y).deriv

private theorem deriv_deriv_gaussianProfile_x (ρ μ v x : ℝ) :
    deriv (deriv fun y => gaussianProfile ρ μ v y) x =
      gaussianProfile ρ μ v x * (v ^ 2 * (x - μ) ^ 2 - v) := by
  rw [deriv_gaussianProfile_x]
  have h2 : HasDerivAt (fun y => -(v * (y - μ))) (-(v * 1)) x :=
    (((hasDerivAt_id' x).sub_const μ).const_mul v).neg
  have := (hasDerivAt_gaussianProfile_x ρ μ v x).mul h2
  exact this.deriv.trans (by ring)

private theorem hasDerivAt_gaussianProfile_t {ρ μ v : ℝ → ℝ} {ρ' μ' v' t : ℝ} (x : ℝ)
    (hvt : 0 < v t) (hρ : HasDerivAt ρ ρ' t) (hμ : HasDerivAt μ μ' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => gaussianProfile (ρ s) (μ s) (v s) x)
      (gaussianProfile (ρ t) (μ t) (v t) x * (v' / (2 * v t) - v' * (x - μ t) ^ 2 / 2 +
        v t * μ' * (x - μ t)) + ρ' * √(v t / (2 * π)) * exp (-(v t * (x - μ t) ^ 2) / 2)) t := by
  unfold gaussianProfile
  have hq : 0 < v t / (2 * π) := by positivity
  have hs := (hv.div_const (2 * π)).sqrt hq.ne'
  have he : HasDerivAt (fun s => -(v s * (x - μ s) ^ 2) / 2)
      (-(v' * (x - μ t) ^ 2 + v t * (2 * (x - μ t) * -μ')) / 2) t := by
    have := ((hv.mul ((hμ.const_sub x).pow 2)).neg).div_const 2
    convert this using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    ring
  have := (hρ.mul hs).mul he.exp
  convert this using 1
  have hsq : √(v t / (2 * π)) ^ 2 = v t / (2 * π) := Real.sq_sqrt hq.le
  have hsp : 0 < √(v t / (2 * π)) := Real.sqrt_pos.2 hq
  have key : v' / (2 * π) / (2 * √(v t / (2 * π))) = √(v t / (2 * π)) * (v' / (2 * v t)) := by
    set q := √(v t / (2 * π)) with hq_def
    have hv_eq : v t = 2 * π * q ^ 2 := by rw [hsq]; field_simp
    have hπ := Real.pi_pos
    rw [hv_eq]
    field_simp
  simp only [Pi.mul_apply]
  rw [key]
  ring

/-- **Gaussian profiles solve the phenotype-structured model.** Let $\gamma, d, \beta_1$ be reals
and $S : \mathbb{R} \to \mathbb{R}$ a nutrient level, with $\varphi(t) = \frac{1}{1+S(t)}$ and
$g(t) = \frac{S(t)}{1+S(t)} + \frac{1}{(1+S(t))^2}$. For reals $\rho, \mu$ and $v > 0$, let
$G_{\rho,\mu,v}(x) = \rho\sqrt{v/(2\pi)}\,e^{-v(x-\mu)^2/2}$, the Gaussian profile of mass $\rho$,
mean $\mu$ and inverse variance $v$. Let $\rho_1, \mu_1, v_1, \rho_2, \mu_2, v_2$ be real functions
and $t$ a time with $v_1(t), v_2(t) > 0$ at which $\rho_1, \mu_1, v_1$ are differentiable, with

$$v_1' = 2(\gamma - \beta_1 v_1^2), \qquad \mu_1' = \frac{2\gamma}{v_1}(\varphi - \mu_1), \qquad
\rho_1' = \Big(\gamma g - \frac{\gamma}{v_1} - \gamma(\mu_1 - \varphi)^2 -
d(\rho_1 + \rho_2)\Big)\rho_1$$

at $t$, and write $n_i(x, s) = G_{\rho_i(s), \mu_i(s), v_i(s)}(x)$ for $i \in \{1, 2\}$. Then
$\int_{\mathbb{R}} n_1(x, t)\,dx = \rho_1(t)$, and for every $x \in \mathbb{R}$ the function $n_1$
satisfies at $(x, t)$ the equation

$$\partial_t n_1 = \beta_1 \partial_{xx} n_1 + \Big(\gamma\big(g(t) - (x - \varphi(t))^2\big) -
d\Big(\int_{\mathbb{R}} n_1(y, t)\,dy + \int_{\mathbb{R}} n_2(y, t)\,dy\Big)\Big) n_1$$

of population $1$ in the model with two populations competing through their total mass.

Source: A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini and T. Lorenzi,
"Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating
environments", J. Math. Biol. 80(3) (2020), 775–807, Proposition 1, (13)–(17), which is stated there
for the model (3) with (5), (7) and (11) and the Gaussian initial data (12). -/
theorem gaussian_solves {γ d β₁ : ℝ} {S : ℝ → ℝ} {ρ₁ μ₁ v₁ ρ₂ μ₂ v₂ : ℝ → ℝ} {t : ℝ}
    (hv₁ : 0 < v₁ t) (hv₂ : 0 < v₂ t)
    (hρ₁ : HasDerivAt ρ₁ ((γ * maxFitness (S t) - γ / v₁ t - γ * (μ₁ t - fittest (S t)) ^ 2 -
      d * (ρ₁ t + ρ₂ t)) * ρ₁ t) t)
    (hμ₁ : HasDerivAt μ₁ (2 * γ / v₁ t * (fittest (S t) - μ₁ t)) t)
    (hv₁' : HasDerivAt v₁ (2 * (γ - β₁ * v₁ t ^ 2)) t) (x : ℝ) :
    (∫ y, gaussianProfile (ρ₁ t) (μ₁ t) (v₁ t) y) = ρ₁ t ∧
    HasDerivAt (fun s => gaussianProfile (ρ₁ s) (μ₁ s) (v₁ s) x)
      (β₁ * deriv (deriv fun y => gaussianProfile (ρ₁ t) (μ₁ t) (v₁ t) y) x +
        (γ * (maxFitness (S t) - (x - fittest (S t)) ^ 2) -
          d * ((∫ y, gaussianProfile (ρ₁ t) (μ₁ t) (v₁ t) y) +
            ∫ y, gaussianProfile (ρ₂ t) (μ₂ t) (v₂ t) y)) *
          gaussianProfile (ρ₁ t) (μ₁ t) (v₁ t) x) t := by
  refine ⟨integral_gaussianProfile hv₁, ?_⟩
  rw [integral_gaussianProfile hv₁, integral_gaussianProfile hv₂, deriv_deriv_gaussianProfile_x]
  have := hasDerivAt_gaussianProfile_t x hv₁ hρ₁ hμ₁ hv₁'
  convert this using 1
  unfold gaussianProfile
  field_simp
  ring

/-! ### Linear equations with periodic coefficients -/

section Linear

variable {A B : ℝ → ℝ} {T : ℝ}

-- The integral of a continuous `T`-periodic `A` grows like its mean, up to a bounded error.
private theorem integral_sub_mean_bound (hA : Continuous A) (hAp : Function.Periodic A T)
    (hT : 0 < T) :
    ∃ M, 0 ≤ M ∧ ∀ s t, |(∫ r in s..t, A r) - (∫ r in (0 : ℝ)..T, A r) / T * (t - s)| ≤ M := by
  set I := ∫ r in (0 : ℝ)..T, A r
  set P : ℝ → ℝ := fun t => (∫ r in (0 : ℝ)..t, A r) - I / T * t
  have hint : ∀ a b, IntervalIntegrable A volume a b := fun a b => hA.intervalIntegrable a b
  have hPc : Continuous P := by
    have : Continuous fun t => ∫ r in (0 : ℝ)..t, A r :=
      continuous_iff_continuousAt.2 fun x =>
        (hA.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
    exact this.sub (continuous_const.mul continuous_id)
  have hPp : Function.Periodic P T := by
    intro t
    simp only [P]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t (t + T)),
      hAp.intervalIntegral_add_eq t 0, zero_add]
    field_simp
    ring
  obtain ⟨C, hC⟩ := (hPp.isBounded_of_continuous hT.ne' hPc).exists_norm_le
  refine ⟨2 * C, by linarith [le_trans (norm_nonneg _) (hC (P 0) ⟨0, rfl⟩)], fun s t => ?_⟩
  have e : (∫ r in s..t, A r) - I / T * (t - s) = P t - P s := by
    simp only [P]
    rw [← intervalIntegral.integral_interval_sub_left (hint 0 t) (hint 0 s)]
    ring
  rw [e]
  have h1 := hC (P t) ⟨t, rfl⟩
  have h2 := hC (P s) ⟨s, rfl⟩
  rw [Real.norm_eq_abs] at h1 h2
  calc |P t - P s| ≤ |P t| + |P s| := abs_sub _ _
    _ ≤ 2 * C := by linarith

-- The `T`-periodic solution of `z' = -A z + B`, when `A` has a positive integral over a period.
private theorem exists_periodic_solution (hA : Continuous A) (hAp : Function.Periodic A T)
    (hB : Continuous B) (hBp : Function.Periodic B T) (hT : 0 < T)
    (hI : 0 < ∫ r in (0 : ℝ)..T, A r) :
    ∃ z : ℝ → ℝ, Function.Periodic z T ∧ (∀ t, HasDerivAt z (-A t * z t + B t) t) ∧
      ((∀ t, 0 < B t) → ∀ t, 0 < z t) := by
  set I := ∫ r in (0 : ℝ)..T, A r
  set p : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, A r
  have hp : ∀ t, HasDerivAt p (A t) t := fun t => (hA.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have hint : ∀ a b, IntervalIntegrable A volume a b := fun a b => hA.intervalIntegrable a b
  have hpT : ∀ t, p (t + T) = p t + I := by
    intro t
    simp only [p]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t (t + T)),
      hAp.intervalIntegral_add_eq t 0, zero_add]
  set g : ℝ → ℝ := fun s => exp (p s) * B s
  have hgc : Continuous g := (Real.continuous_exp.comp hpc).mul hB
  set K : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  have hK : ∀ t, HasDerivAt K (g t) t := fun t => (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hKT : ∀ t, K (t + T) = K T + exp I * K t := by
    intro t
    have hgint : ∀ a b, IntervalIntegrable g volume a b := fun a b => hgc.intervalIntegrable a b
    simp only [K]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgint 0 T) (hgint T (t + T))]
    congr 1
    have hshift : ∫ x in T..t + T, g x = ∫ x in (0 : ℝ)..t, g (x + T) := by
      rw [intervalIntegral.integral_comp_add_right]; simp
    rw [hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [g]
    rw [hpT, exp_add, hBp]
    ring
  have hE : 0 < exp I - 1 := by linarith [Real.add_one_lt_exp hI.ne']
  set C₀ := K T / (exp I - 1)
  set z : ℝ → ℝ := fun t => exp (-p t) * (C₀ + K t)
  refine ⟨z, fun t => ?_, fun t => ?_, fun hBpos t => ?_⟩
  · simp only [z]
    rw [hpT, hKT, neg_add, exp_add]
    have : C₀ + (K T + exp I * K t) = exp I * (C₀ + K t) := by
      simp only [C₀]; field_simp; ring
    rw [this, ← mul_assoc, mul_assoc (exp (-p t)), ← exp_add, neg_add_cancel, exp_zero, mul_one]
  · have := ((hp t).neg.exp).mul ((hK t).const_add C₀)
    convert this using 1
    simp only [z, g, Pi.neg_apply]
    rw [show exp (-p t) * (exp (p t) * B t) = B t by rw [← mul_assoc, ← exp_add, neg_add_cancel,
      exp_zero, one_mul]]
    ring
  · have hzp : Function.Periodic z T := by
      intro t
      simp only [z]
      rw [hpT, hKT, neg_add, exp_add]
      have : C₀ + (K T + exp I * K t) = exp I * (C₀ + K t) := by
        simp only [C₀]; field_simp; ring
      rw [this, ← mul_assoc, mul_assoc (exp (-p t)), ← exp_add, neg_add_cancel, exp_zero, mul_one]
    obtain ⟨y, hy, hyz⟩ := hzp.exists_mem_Ico₀ hT t
    rw [hyz]
    have hKT0 : 0 < K T := intervalIntegral.intervalIntegral_pos_of_pos_on
      (hgc.intervalIntegrable _ _) (fun s _ => mul_pos (exp_pos _) (hBpos s)) hT
    have hKy : 0 ≤ K y := intervalIntegral.integral_nonneg hy.1 fun s _ =>
      (mul_pos (exp_pos _) (hBpos s)).le
    have hC₀ : 0 < C₀ := div_pos hKT0 hE
    simp only [z]
    positivity

-- Two `T`-periodic solutions of `z' = -A z + B` coincide.
private theorem periodic_solution_unique (hA : Continuous A) (hAp : Function.Periodic A T)
    (hI : 0 < ∫ r in (0 : ℝ)..T, A r) {z₁ z₂ : ℝ → ℝ}
    (h₁p : Function.Periodic z₁ T) (h₂p : Function.Periodic z₂ T)
    (h₁ : ∀ t, HasDerivAt z₁ (-A t * z₁ t + B t) t)
    (h₂ : ∀ t, HasDerivAt z₂ (-A t * z₂ t + B t) t) :
    z₁ = z₂ := by
  set p : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, A r
  have hp : ∀ t, HasDerivAt p (A t) t := fun t => (hA.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hint : ∀ a b, IntervalIntegrable A volume a b := fun a b => hA.intervalIntegrable a b
  have hpT : ∀ t, p (t + T) = p t + ∫ r in (0 : ℝ)..T, A r := by
    intro t
    simp only [p]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t (t + T)),
      hAp.intervalIntegral_add_eq t 0, zero_add]
  -- `(z₁ - z₂) exp p` is constant
  have hc : ∀ t, HasDerivAt (fun s => (z₁ s - z₂ s) * exp (p s)) 0 t := by
    intro t
    have := ((h₁ t).sub (h₂ t)).mul (hp t).exp
    convert this using 1
    simp only [Pi.sub_apply]
    ring
  have hconst : ∀ t, (z₁ t - z₂ t) * exp (p t) = (z₁ 0 - z₂ 0) * exp (p 0) := by
    intro t
    have := is_const_of_deriv_eq_zero (f := fun s => (z₁ s - z₂ s) * exp (p s))
      (fun s => (hc s).differentiableAt) (fun s => (hc s).deriv) t 0
    exact this
  have h0 : z₁ 0 - z₂ 0 = 0 := by
    have hT' := hconst T
    have hpT0 := hpT 0
    rw [zero_add] at hpT0
    rw [show T = 0 + T by ring, h₁p 0, h₂p 0, ← show T = 0 + T by ring, hpT0, exp_add] at hT'
    have hne : exp (∫ r in (0 : ℝ)..T, A r) ≠ 1 := by
      intro h; have := exp_eq_one_iff _ |>.1 h; linarith
    have : (z₁ 0 - z₂ 0) * exp (p 0) * (exp (∫ r in (0 : ℝ)..T, A r) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (exp_pos _).ne'
    · exact absurd (sub_eq_zero.1 h) hne
  funext t
  have := hconst t
  rw [h0, zero_mul] at this
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h (exp_pos _).ne'

-- Variation of constants for `e' = -a e + h` from `s₁`: the solution is the decayed initial value
-- plus the decayed forcing.
private theorem voc_eq {a h e : ℝ → ℝ} (ha : Continuous a) (hh : Continuous h) {s₁ : ℝ}
    (he : ∀ t, s₁ ≤ t → HasDerivAt e (-a t * e t + h t) t) {t : ℝ} (ht : s₁ ≤ t) :
    e t = exp (-∫ r in s₁..t, a r) * e s₁ +
      ∫ s in s₁..t, exp (-∫ r in s..t, a r) * h s := by
  set G : ℝ → ℝ := fun t => ∫ r in s₁..t, a r
  have hG : ∀ t, HasDerivAt G (a t) t := fun t => (ha.integral_hasStrictDerivAt s₁ t).hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hG t).continuousAt
  have hfc : Continuous fun s => h s * exp (G s) := hh.mul (Real.continuous_exp.comp hGc)
  have hu : ∀ t, s₁ ≤ t →
      HasDerivAt (fun r => e r * exp (G r) - ∫ s in s₁..r, h s * exp (G s)) 0 t := by
    intro t ht
    have := ((he t ht).mul (hG t).exp).sub (hfc.integral_hasStrictDerivAt s₁ t).hasDerivAt
    convert this using 1
    ring
  have h1 := eq_of_hasDerivAt_zero hu ht
  have hG0 : G s₁ = 0 := intervalIntegral.integral_same
  rw [hG0, exp_zero, mul_one, intervalIntegral.integral_same, sub_zero] at h1
  have hint : ∀ s, ∫ r in s..t, a r = G t - G s := fun s => by
    simp only [G]; rw [intervalIntegral.integral_interval_sub_left (ha.intervalIntegrable _ _)
      (ha.intervalIntegrable _ _)]
  have hGt : G t = ∫ r in s₁..t, a r := rfl
  rw [← hGt]
  simp_rw [hint]
  have h1' : e s₁ + ∫ s in s₁..t, h s * exp (G s) = e t * exp (G t) := by linarith
  have : e t = exp (-G t) * (e s₁ + ∫ s in s₁..t, h s * exp (G s)) := by
    rw [h1', mul_comm (e t), ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  rw [this, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [neg_sub, sub_eq_add_neg, exp_add]
  ring

-- The bound `|e t| ≤ K exp (-c (t - s₁)) |e s₁| + K H / c` when the decay factors are at most
-- `K exp (-c (t - s))` and the forcing is at most `H`.
private theorem voc_bound {a h e : ℝ → ℝ} (ha : Continuous a) (hh : Continuous h) {s₁ c K H : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K)
    (he : ∀ t, s₁ ≤ t → HasDerivAt e (-a t * e t + h t) t)
    (hdecay : ∀ s t, s₁ ≤ s → s ≤ t → exp (-∫ r in s..t, a r) ≤ K * exp (-(c * (t - s))))
    (hH : ∀ s, s₁ ≤ s → |h s| ≤ H) {t : ℝ} (ht : s₁ ≤ t) :
    |e t| ≤ K * exp (-(c * (t - s₁))) * |e s₁| + K * H / c := by
  rw [voc_eq ha hh he ht]
  have hcont : Continuous fun s => exp (-∫ r in s..t, a r) * h s := by
    have : Continuous fun s => ∫ r in s..t, a r := by
      have h2 : (fun s => ∫ r in s..t, a r) = fun s => -∫ r in t..s, a r := by
        funext s; exact intervalIntegral.integral_symm _ _
      rw [h2]
      exact (continuous_iff_continuousAt.2 fun x =>
        (ha.integral_hasStrictDerivAt t x).hasDerivAt.continuousAt).neg
    exact (Real.continuous_exp.comp this.neg).mul hh
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) (hH s₁ le_rfl)
  calc |exp (-∫ r in s₁..t, a r) * e s₁ + ∫ s in s₁..t, exp (-∫ r in s..t, a r) * h s|
      ≤ |exp (-∫ r in s₁..t, a r) * e s₁| + |∫ s in s₁..t, exp (-∫ r in s..t, a r) * h s| :=
        abs_add_le _ _
    _ ≤ K * exp (-(c * (t - s₁))) * |e s₁| + ∫ s in s₁..t, K * H * exp (-(c * (t - s))) := by
        gcongr
        · rw [abs_mul, abs_of_pos (exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hdecay s₁ t le_rfl ht) (abs_nonneg _)
        · refine le_trans (intervalIntegral.abs_integral_le_integral_abs ht) ?_
          refine intervalIntegral.integral_mono_on ht (hcont.abs.intervalIntegrable _ _)
            ((by fun_prop : Continuous fun s => K * H * exp (-(c * (t - s)))).intervalIntegrable
              _ _) fun s hs => ?_
          rw [abs_mul, abs_of_pos (exp_pos _)]
          calc exp (-∫ r in s..t, a r) * |h s| ≤ K * exp (-(c * (t - s))) * H :=
                mul_le_mul (hdecay s t hs.1 hs.2) (hH s hs.1) (abs_nonneg _) (by positivity)
            _ = K * H * exp (-(c * (t - s))) := by ring
    _ ≤ K * exp (-(c * (t - s₁))) * |e s₁| + K * H / c := by
        gcongr
        have hF : ∀ s ∈ uIcc s₁ t, HasDerivAt (fun s => K * H * exp (-(c * (t - s))) / c)
            (K * H * exp (-(c * (t - s)))) s := by
          intro s _
          have h0 : HasDerivAt (fun s => -(c * (t - s))) c s := by
            have := (((hasDerivAt_id' s).const_sub t).const_mul c).neg
            convert this using 1; ring
          have := (h0.exp.const_mul (K * H)).div_const c
          convert this using 1
          field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          ((by fun_prop : Continuous fun s => K * H * exp (-(c * (t - s)))).intervalIntegrable _ _)]
        simp only [sub_self, mul_zero, neg_zero, exp_zero, mul_one]
        have : 0 ≤ K * H * exp (-(c * (t - s₁))) / c := by positivity
        linarith

-- The lower bound `e t ≥ exp (-∫ₛ₁ᵗ a) e s₁ + d ∫ₛ₁ᵗ exp (-∫ₛᵗ a) ds` when `e' ≥ -a e + d`.
private theorem voc_lower' {a e e' : ℝ → ℝ} (ha : Continuous a) {s₁ d : ℝ}
    (he : ∀ t, s₁ ≤ t → HasDerivAt e (e' t) t) (he' : ∀ t, s₁ ≤ t → -a t * e t + d ≤ e' t)
    {t : ℝ} (ht : s₁ ≤ t) :
    exp (-∫ r in s₁..t, a r) * e s₁ + d * ∫ s in s₁..t, exp (-∫ r in s..t, a r) ≤ e t := by
  set G : ℝ → ℝ := fun t => ∫ r in s₁..t, a r
  have hG : ∀ t, HasDerivAt G (a t) t := fun t => (ha.integral_hasStrictDerivAt s₁ t).hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hG t).continuousAt
  have hfc : Continuous fun s => d * exp (G s) :=
    continuous_const.mul (Real.continuous_exp.comp hGc)
  set u : ℝ → ℝ := fun r => e r * exp (G r) - ∫ s in s₁..r, d * exp (G s)
  have hu : ∀ r, s₁ ≤ r → HasDerivAt u (e' r * exp (G r) + e r * (exp (G r) * a r) -
      d * exp (G r)) r := fun r hr =>
    ((he r hr).mul (hG r).exp).sub (hfc.integral_hasStrictDerivAt s₁ r).hasDerivAt
  have hmono : MonotoneOn u (Ici s₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx => (hu x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hu x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    have := he' x hx'
    have hpos := exp_pos (G x)
    nlinarith
  have h1 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hG0 : G s₁ = 0 := intervalIntegral.integral_same
  have hu0 : u s₁ = e s₁ := by
    simp only [u]; rw [hG0, exp_zero, mul_one, intervalIntegral.integral_same, sub_zero]
  rw [hu0] at h1
  simp only [u] at h1
  have hint : ∀ s, ∫ r in s..t, a r = G t - G s := fun s => by
    simp only [G]; rw [intervalIntegral.integral_interval_sub_left (ha.intervalIntegrable _ _)
      (ha.intervalIntegrable _ _)]
  have hGt : G t = ∫ r in s₁..t, a r := rfl
  rw [← hGt]
  simp_rw [hint]
  have heq : d * ∫ s in s₁..t, exp (-(G t - G s)) = exp (-G t) * ∫ s in s₁..t, d * exp (G s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [neg_sub, sub_eq_add_neg, exp_add]
    ring
  rw [heq]
  have hEt := exp_pos (-G t)
  have : exp (-G t) * (e t * exp (G t)) = e t := by
    rw [mul_comm (e t), ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  nlinarith

private theorem voc_lower {a e e' : ℝ → ℝ} (ha : Continuous a) {s₁ d : ℝ}
    (he : ∀ t, s₁ ≤ t → HasDerivAt e (e' t) t) (he' : ∀ t, s₁ ≤ t → -a t * e t + d ≤ e' t)
    (he0 : 0 ≤ e s₁) {t : ℝ} (ht : s₁ ≤ t) :
    d * ∫ s in s₁..t, exp (-∫ r in s..t, a r) ≤ e t := by
  have := voc_lower' ha he he' ht
  have : 0 ≤ exp (-∫ r in s₁..t, a r) * e s₁ := mul_nonneg (exp_pos _).le he0
  linarith

-- `∫ₛ₁ᵗ exp (-c (t - s)) ds = (1 - exp (-c (t - s₁))) / c`.
private theorem integral_exp_decay {c s₁ t : ℝ} (hc : c ≠ 0) :
    ∫ s in s₁..t, exp (-(c * (t - s))) = (1 - exp (-(c * (t - s₁)))) / c := by
  have hF : ∀ s ∈ uIcc s₁ t, HasDerivAt (fun s => exp (-(c * (t - s))) / c)
      (exp (-(c * (t - s)))) s := by
    intro s _
    have h0 : HasDerivAt (fun s => -(c * (t - s))) c s := by
      have := (((hasDerivAt_id' s).const_sub t).const_mul c).neg
      convert this using 1; ring
    have := h0.exp.div_const c
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun s => exp (-(c * (t - s)))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, neg_zero, exp_zero]
  ring

-- A solution of `z' = -(A + δ) z + B + η` with `δ, η → 0` approaches the periodic solution `zs`
-- of `z' = -A z + B`, when `A` has a positive integral over a period.
private theorem tendsto_sub_periodic (hA : Continuous A) (hAp : Function.Periodic A T)
    (hT : 0 < T) (hI : 0 < ∫ r in (0 : ℝ)..T, A r) {zs : ℝ → ℝ} (hzsp : Function.Periodic zs T)
    (hzs : ∀ t, HasDerivAt zs (-A t * zs t + B t) t) {δ η z : ℝ → ℝ} (hδc : Continuous δ)
    (hηc : Continuous η) (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (-(A t + δ t) * z t + B t + η t) t) :
    Tendsto (fun t => z t - zs t) atTop (𝓝 0) := by
  set abar := (∫ r in (0 : ℝ)..T, A r) / T
  have habar : 0 < abar := div_pos hI hT
  obtain ⟨M, hM0, hM⟩ := integral_sub_mean_bound hA hAp hT
  set K := exp M
  have hK : 0 < K := exp_pos _
  have hzsc : Continuous zs := continuous_iff_continuousAt.2 fun t => (hzs t).continuousAt
  obtain ⟨Z, hZ⟩ := (hzsp.isBounded_of_continuous hT.ne' hzsc).exists_norm_le
  set h : ℝ → ℝ := fun t => η t - δ t * zs t
  have hhc : Continuous h := hηc.sub (hδc.mul hzsc)
  have hh : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => δ t * zs t) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 : Tendsto (fun x => ‖δ x‖ * Z) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hδ).mul_const Z
      refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h2
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hZ _ ⟨t, rfl⟩) (norm_nonneg _)
    simpa [h] using hη.sub h1
  have hac : Continuous fun t => A t + δ t := hA.add hδc
  have he : ∀ t, 0 ≤ t → HasDerivAt (fun t => z t - zs t)
      (-(A t + δ t) * (z t - zs t) + h t) t := by
    intro t ht
    have := (hz t ht).sub (hzs t)
    convert this using 1
    simp only [h]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  set H := ε * abar / (8 * K)
  have hH : 0 < H := by positivity
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1
    ((hδ.eventually (Metric.ball_mem_nhds 0 (half_pos habar))).and
      (hh.eventually (Metric.ball_mem_nhds 0 hH)))
  set s₂ := max s₁ 0
  have hδb : ∀ s, s₂ ≤ s → |δ s| ≤ abar / 2 := fun s hs => by
    have := (hs₁ s (le_trans (le_max_left _ _) hs)).1
    rw [Real.dist_eq, sub_zero] at this; exact this.le
  have hhb : ∀ s, s₂ ≤ s → |h s| ≤ H := fun s hs => by
    have := (hs₁ s (le_trans (le_max_left _ _) hs)).2
    rw [Real.dist_eq, sub_zero] at this; exact this.le
  have hdecay : ∀ s t, s₂ ≤ s → s ≤ t →
      exp (-∫ r in s..t, (A r + δ r)) ≤ K * exp (-(abar / 2 * (t - s))) := by
    intro s t hs hst
    have h1 := hM s t
    have h2 : -(abar / 2) * (t - s) ≤ ∫ r in s..t, δ r := by
      have := intervalIntegral.integral_mono_on hst
        (continuous_const.intervalIntegrable (μ := volume) s t)
        (hδc.intervalIntegrable (μ := volume) s t) fun r hr =>
          (abs_le.1 (hδb r (le_trans hs hr.1))).1
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hδc.intervalIntegrable _ _)]
    rw [← exp_add]
    apply exp_le_exp.2
    have := (abs_le.1 h1).1
    nlinarith
  have hbound : ∀ t, s₂ ≤ t → |z t - zs t| ≤
      K * exp (-(abar / 2 * (t - s₂))) * |z s₂ - zs s₂| + K * H / (abar / 2) := fun t ht =>
    voc_bound hac hhc (half_pos habar) hK.le (fun t ht' => he t (le_trans (le_max_right _ _) ht'))
      hdecay hhb ht
  have hlim : Tendsto (fun t => K * exp (-(abar / 2 * (t - s₂))) * |z s₂ - zs s₂|) atTop (𝓝 0) := by
    have : Tendsto (fun t => -(abar / 2 * (t - s₂))) atTop atBot := by
      refine tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (half_pos habar) ?_)
      exact tendsto_atTop_add_const_right _ _ tendsto_id
    have := (Real.tendsto_exp_atBot.comp this).const_mul K |>.mul_const |z s₂ - zs s₂|
    simpa using this
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max N s₂, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h1 := hbound t (le_trans (le_max_right _ _) ht)
  have h2 := hN t (le_trans (le_max_left _ _) ht)
  have h3 : K * H / (abar / 2) = ε / 4 := by
    simp only [H]; field_simp; ring
  linarith

-- A positive solution of `y' ≥ -(A + δ) y + d`, with `δ → 0` and `d > 0`, tends to infinity
-- when `A` has a nonpositive integral over a period.
private theorem tendsto_atTop_of_integral_nonpos (hA : Continuous A) (hAp : Function.Periodic A T)
    (hT : 0 < T) (hI : ∫ r in (0 : ℝ)..T, A r ≤ 0) {δ y y' : ℝ → ℝ} (hδc : Continuous δ)
    (hδ : Tendsto δ atTop (𝓝 0)) {d : ℝ} (hd : 0 < d) (hy : ∀ t, 0 ≤ t → HasDerivAt y (y' t) t)
    (hy' : ∀ t, 0 ≤ t → -(A t + δ t) * y t + d ≤ y' t) (hy0 : ∀ t, 0 ≤ t → 0 < y t) :
    Tendsto y atTop atTop := by
  set abar := (∫ r in (0 : ℝ)..T, A r) / T
  have habar : abar ≤ 0 := div_nonpos_of_nonpos_of_nonneg hI hT.le
  obtain ⟨M, hM0, hM⟩ := integral_sub_mean_bound hA hAp hT
  rw [tendsto_atTop]
  intro b
  set b' := max b 1
  have hb' : 0 < b' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε₀ := d * exp (-M) / (2 * b')
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hδ.eventually (Metric.ball_mem_nhds 0 hε₀))
  set s₂ := max s₁ 0
  have hδb : ∀ s, s₂ ≤ s → |δ s| ≤ ε₀ := fun s hs => by
    have := hs₁ s (le_trans (le_max_left _ _) hs)
    rw [Real.dist_eq, sub_zero] at this; exact this.le
  have hac : Continuous fun t => A t + δ t := hA.add hδc
  have hlow : ∀ t, s₂ ≤ t → d * exp (-M) * ((1 - exp (-(ε₀ * (t - s₂)))) / ε₀) ≤ y t := by
    intro t ht
    have h1 := voc_lower hac (fun t ht' => hy t (le_trans (le_max_right _ _) ht'))
      (fun t ht' => hy' t (le_trans (le_max_right _ _) ht'))
      (hy0 s₂ (le_max_right _ _)).le ht
    refine le_trans ?_ h1
    rw [← integral_exp_decay hε₀.ne', mul_assoc, ← intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hd.le
    refine intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous fun s => exp (-M) * exp (-(ε₀ * (t - s)))).intervalIntegrable _ _)
      ((Real.continuous_exp.comp (by
        have : Continuous fun s => ∫ r in s..t, (A r + δ r) := by
          have h2 : (fun s => ∫ r in s..t, (A r + δ r)) = fun s => -∫ r in t..s, (A r + δ r) := by
            funext s; exact intervalIntegral.integral_symm _ _
          rw [h2]
          exact (continuous_iff_continuousAt.2 fun x =>
            (hac.integral_hasStrictDerivAt t x).hasDerivAt.continuousAt).neg
        exact this.neg)).intervalIntegrable _ _) fun s hs => ?_
    rw [← exp_add]
    apply exp_le_exp.2
    have h3 := (abs_le.1 (hM s t)).2
    have h4 : ∫ r in s..t, δ r ≤ ε₀ * (t - s) := by
      have := intervalIntegral.integral_mono_on hs.2 (hδc.intervalIntegrable (μ := volume) s t)
        (continuous_const.intervalIntegrable (μ := volume) s t) fun r hr =>
          (abs_le.1 (hδb r (le_trans hs.1 hr.1))).2
      simpa [mul_comm] using this
    rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hδc.intervalIntegrable _ _)]
    have : abar * (t - s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg habar (by linarith [hs.2])
    linarith
  have hlim : Tendsto (fun t => exp (-(ε₀ * (t - s₂)))) atTop (𝓝 0) := by
    have : Tendsto (fun t => -(ε₀ * (t - s₂))) atTop atBot := by
      refine tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hε₀ ?_)
      exact tendsto_atTop_add_const_right _ _ tendsto_id
    exact Real.tendsto_exp_atBot.comp this
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (one_half_pos (α := ℝ))))
  refine eventually_atTop.2 ⟨max N s₂, fun t ht => ?_⟩
  have h1 := hlow t (le_trans (le_max_right _ _) ht)
  have h2 := hN t (le_trans (le_max_left _ _) ht)
  have h3 : d * exp (-M) * ((1 - exp (-(ε₀ * (t - s₂)))) / ε₀) =
      2 * b' * (1 - exp (-(ε₀ * (t - s₂)))) := by
    simp only [ε₀]; field_simp
  have : b ≤ b' := le_max_left _ _
  nlinarith

end Linear

/-! ### The two populations -/

-- One population of the reduced system on `[0, ∞)`: inverse variance `v`, mean `μ` and mass `ρ` in
-- the environment `S`, where `R` is the total mass of the two populations.
@[nolint docBlame]
def IsReducedPopulation (γ d β : ℝ) (S R ρ μ v : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt v (2 * (γ - β * v t ^ 2)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt μ (2 * γ / v t * (fittest (S t) - μ t)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt ρ ((γ * maxFitness (S t) - γ / v t - γ * (μ t - fittest (S t)) ^ 2 -
      d * R t) * ρ t) t) ∧
    0 < v 0 ∧ 0 < ρ 0

private theorem continuous_clamp {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → ContinuousAt f t) :
    Continuous fun t => f (max t 0) := by
  have hcont : ContinuousOn f (Ici 0) := fun x hx => (hf x hx).continuousWithinAt
  exact hcont.comp_continuous (continuous_id.max continuous_const) fun r => le_max_right r 0

private theorem continuous_fittest {S : ℝ → ℝ} (hS : Continuous S) (hS0 : ∀ t, 0 ≤ S t) :
    Continuous fun t => fittest (S t) := by
  unfold fittest
  exact continuous_const.div (continuous_const.add hS) fun t => by linarith [hS0 t]

private theorem continuous_maxFitness {S : ℝ → ℝ} (hS : Continuous S) (hS0 : ∀ t, 0 ≤ S t) :
    Continuous fun t => maxFitness (S t) := by
  unfold maxFitness
  have h1 : ∀ t, 1 + S t ≠ 0 := fun t => by linarith [hS0 t]
  exact (hS.div (continuous_const.add hS) h1).add
    (continuous_const.div ((continuous_const.add hS).pow 2) fun t => pow_ne_zero _ (h1 t))

private theorem maxFitness_le_one {S : ℝ} (hS : 0 ≤ S) : maxFitness S ≤ 1 := by
  unfold maxFitness
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity)]
  nlinarith

-- The growth rate of a population: `γ g - γ / v - γ (μ - φ)²`.
private noncomputable def fitness (γ : ℝ) (S μ v : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ * maxFitness (S t) - γ / v t - γ * (μ t - fittest (S t)) ^ 2

private theorem isReduced_v_pos {γ d β : ℝ} {S R ρ μ v : ℝ → ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (h : IsReducedPopulation γ d β S R ρ μ v) {t : ℝ} (ht : 0 ≤ t) : 0 < v t :=
  (inverseVariance_tendsto hγ hβ h.1 h.2.2.2.1).1 t ht

-- The clamped growth rate `t ↦ fitness (max t 0) - d R (max t 0)` is continuous.
private theorem continuous_growth {γ d β : ℝ} {S R ρ μ v : ℝ → ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hS : Continuous S) (hS0 : ∀ t, 0 ≤ S t) (h : IsReducedPopulation γ d β S R ρ μ v)
    (hR : ∀ t, 0 ≤ t → ContinuousAt R t) :
    Continuous fun t => fitness γ S μ v (max t 0) - d * R (max t 0) := by
  have hv := continuous_clamp fun t ht => (h.1 t ht).continuousAt
  have hμ := continuous_clamp fun t ht => (h.2.1 t ht).continuousAt
  have hRc := continuous_clamp hR
  have hvpos : ∀ t, v (max t 0) ≠ 0 := fun t => (isReduced_v_pos hγ hβ h (le_max_right t 0)).ne'
  have hφ : Continuous fun t => fittest (S (max t 0)) :=
    (continuous_fittest hS hS0).comp (continuous_id.max (continuous_const (y := (0 : ℝ))))
  have hg : Continuous fun t => maxFitness (S (max t 0)) :=
    (continuous_maxFitness hS hS0).comp (continuous_id.max (continuous_const (y := (0 : ℝ))))
  unfold fitness
  exact ((((continuous_const.mul hg).sub (continuous_const.div hv hvpos)).sub
    (continuous_const.mul ((hμ.sub hφ).pow 2)))).sub (continuous_const.mul hRc)

-- The mass stays positive.
private theorem isReduced_rho_pos {γ d β : ℝ} {S R ρ μ v : ℝ → ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hS : Continuous S) (hS0 : ∀ t, 0 ≤ S t) (h : IsReducedPopulation γ d β S R ρ μ v)
    (hR : ∀ t, 0 ≤ t → ContinuousAt R t) {t : ℝ} (ht : 0 ≤ t) : 0 < ρ t := by
  have hG := continuous_growth hγ hβ hS hS0 h hR
  have hρ : ∀ t, 0 ≤ t → HasDerivAt ρ (-(-(fitness γ S μ v (max t 0) - d * R (max t 0))) * ρ t +
      (fun _ => (0 : ℝ)) t) t := by
    intro t ht
    have := h.2.2.1 t ht
    convert this using 1
    simp only [max_eq_left ht, fitness]
    ring
  have := voc_eq hG.neg continuous_const hρ ht
  rw [this]
  simp only [intervalIntegral.integral_zero, mul_zero, add_zero]
  exact mul_pos (exp_pos _) h.2.2.2.2

-- The reciprocal mass satisfies `(1 / ρ)' = -(fitness - d R) / ρ`.
private theorem isReduced_inv_hasDerivAt {γ d β : ℝ} {S R ρ μ v : ℝ → ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hS : Continuous S) (hS0 : ∀ t, 0 ≤ S t) (h : IsReducedPopulation γ d β S R ρ μ v)
    (hR : ∀ t, 0 ≤ t → ContinuousAt R t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (ρ s)⁻¹) (-(fitness γ S μ v t - d * R t) * (ρ t)⁻¹) t := by
  have hρ := isReduced_rho_pos hγ hβ hS hS0 h hR ht
  have := (h.2.2.1 t ht).inv hρ.ne'
  convert this using 1
  simp only [fitness]
  field_simp

-- The mass stays below `ρ 0 + γ / d` when the other population is nonnegative.
private theorem isReduced_rho_le {γ d β : ℝ} {S R ρ μ v : ℝ → ℝ} (hγ : 0 < γ) (hd : 0 < d)
    (hβ : 0 < β) (hS : Continuous S) (hS0 : ∀ t, 0 ≤ S t) (h : IsReducedPopulation γ d β S R ρ μ v)
    (hR : ∀ t, 0 ≤ t → ContinuousAt R t) (hRρ : ∀ t, 0 ≤ t → ρ t ≤ R t) {t : ℝ} (ht : 0 ≤ t) :
    ρ t ≤ ρ 0 + γ / d := by
  have hρ : ∀ t, 0 ≤ t → 0 < ρ t := fun t ht => isReduced_rho_pos hγ hβ hS hS0 h hR ht
  have hlow := voc_lower' (a := fun _ => γ) (d := d) (s₁ := 0) continuous_const
    (fun t ht => isReduced_inv_hasDerivAt hγ hβ hS hS0 h hR ht) (fun t ht => by
      have hv := isReduced_v_pos hγ hβ h ht
      have hF : fitness γ S μ v t ≤ γ := by
        simp only [fitness]
        have h1 := maxFitness_le_one (hS0 t)
        have h2 : 0 ≤ γ / v t := div_nonneg hγ.le hv.le
        have h3 : 0 ≤ γ * (μ t - fittest (S t)) ^ 2 := by positivity
        nlinarith
      have hy := inv_pos.2 (hρ t ht)
      have hRy : 1 ≤ R t * (ρ t)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (hρ t ht)]; exact hRρ t ht
      nlinarith) ht
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlow
  have hint : ∫ s in (0 : ℝ)..t, exp (-((t - s) * γ)) = (1 - exp (-(γ * (t - 0)))) / γ := by
    rw [← integral_exp_decay hγ.ne']
    congr 1; funext s; ring_nf
  rw [hint] at hlow
  simp only [sub_zero] at hlow
  set E := exp (-(t * γ)) with hE
  have hE' : exp (-(γ * t)) = E := by rw [hE, mul_comm]
  rw [hE'] at hlow
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hρ0 := hρ 0 le_rfl
  have hρt := hρ t ht
  -- `1 / ρ t ≥ E / ρ 0 + (d / γ) (1 - E) ≥ min (1 / ρ 0) (d / γ)`
  set m := min (ρ 0)⁻¹ (d / γ)
  have hm : 0 < m := lt_min (inv_pos.2 hρ0) (div_pos hd hγ)
  have hym : m ≤ (ρ t)⁻¹ := by
    have h1 : m ≤ (ρ 0)⁻¹ := min_le_left _ _
    have h2 : m ≤ d / γ := min_le_right _ _
    have : d * ((1 - E) / γ) = d / γ * (1 - E) := by ring
    nlinarith
  have : ρ t ≤ m⁻¹ := by
    rw [le_inv_comm₀ hρt hm]; exact hym
  have hm' : m⁻¹ ≤ ρ 0 + γ / d := by
    rcases min_choice (ρ 0)⁻¹ (d / γ) with hc | hc
    · rw [show m = (ρ 0)⁻¹ from hc, inv_inv]; have := div_pos hγ hd; linarith
    · rw [show m = d / γ from hc, inv_div]; linarith
  linarith

-- `1 / v → √(β / γ)`.
private theorem inv_v_tendsto {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) {v : ℝ → ℝ}
    (hv : ∀ t, 0 ≤ t → HasDerivAt v (2 * (γ - β * v t ^ 2)) t) (hv0 : 0 < v 0) :
    Tendsto (fun t => 1 / v t) atTop (𝓝 √(β / γ)) := by
  obtain ⟨-, C, hC⟩ := inverseVariance_tendsto hγ hβ hv hv0
  have hc : 0 < 2 * √(γ * β) := by positivity
  have hexp : Tendsto (fun t => C * exp (-(2 * √(γ * β) * t))) atTop (𝓝 0) := by
    have : Tendsto (fun t => -(2 * √(γ * β) * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hexp
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs]
  exact hC t ht

private theorem tendsto_clamp {f : ℝ → ℝ} {l : ℝ} (hf : Tendsto f atTop (𝓝 l)) :
    Tendsto (fun t => f (max t 0)) atTop (𝓝 l) := by
  refine hf.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [max_eq_left ht]

private theorem gamma_mul_sqrt {γ β : ℝ} (hγ : 0 < γ) :
    γ * √(β / γ) = √(γ * β) := by
  rw [← Real.sqrt_sq hγ.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hγ.le]
  congr 1
  field_simp

-- The mean approaches a `T`-periodic solution `u` of `u' = 2 √(γ β) (φ - u)`.
private theorem mean_tendsto {γ d β T : ℝ} {S R ρ μ v : ℝ → ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hT : 0 < T) (hS : Continuous S) (hS0 : ∀ t, 0 ≤ S t) (hSp : Function.Periodic S T)
    (h : IsReducedPopulation γ d β S R ρ μ v) {u : ℝ → ℝ} (hup : Function.Periodic u T)
    (hu : ∀ t, HasDerivAt u (2 * √(γ * β) * (fittest (S t) - u t)) t) :
    Tendsto (fun t => μ t - u t) atTop (𝓝 0) := by
  set a := 2 * √(γ * β)
  have ha : 0 < a := by positivity
  have hφ := continuous_fittest hS hS0
  have hv := continuous_clamp fun t ht => (h.1 t ht).continuousAt
  have hvpos : ∀ t, v (max t 0) ≠ 0 := fun t => (isReduced_v_pos hγ hβ h (le_max_right t 0)).ne'
  set δ : ℝ → ℝ := fun t => 2 * γ / v (max t 0) - a
  have hδc : Continuous δ := (continuous_const.div hv hvpos).sub continuous_const
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 := (tendsto_clamp (inv_v_tendsto hγ hβ h.1 h.2.2.2.1)).const_mul (2 * γ)
    have h2 : 2 * γ * √(β / γ) = a := by
      simp only [a]; rw [mul_assoc, gamma_mul_sqrt hγ]
    rw [h2] at h1
    have := h1.sub_const a
    simp only [sub_self] at this
    refine this.congr fun t => ?_
    simp only [δ]; ring
  have hη : Tendsto (fun t => δ t * fittest (S t)) atTop (𝓝 0) := by
    obtain ⟨Φ, hΦ⟩ := ((hSp.comp fittest).isBounded_of_continuous hT.ne' hφ).exists_norm_le
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun x => ‖δ x‖ * Φ) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hδ).mul_const Φ
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h2
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hΦ _ ⟨t, rfl⟩) (norm_nonneg _)
  refine tendsto_sub_periodic (A := fun _ => a) (B := fun t => a * fittest (S t)) continuous_const
    (fun _ => rfl) hT
    (by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; positivity) hup
    (fun t => by convert hu t using 1; ring) hδc
    (hδc.mul hφ) hδ hη fun t ht => ?_
  have := h.2.1 t ht
  convert this using 1
  simp only [δ, Pi.mul_apply, max_eq_left ht]
  ring

-- The limiting growth rate `γ g - √(γ β) - γ (u - φ)²` of a population whose mean tracks `u`.
private noncomputable def limGrowth (γ β : ℝ) (S u : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ * maxFitness (S t) - √(γ * β) - γ * (u t - fittest (S t)) ^ 2

private theorem continuous_limGrowth {γ β : ℝ} {S u : ℝ → ℝ} (hS : Continuous S)
    (hS0 : ∀ t, 0 ≤ S t) (hu : Continuous u) : Continuous (limGrowth γ β S u) := by
  unfold limGrowth
  exact ((continuous_const.mul (continuous_maxFitness hS hS0)).sub continuous_const).sub
    (continuous_const.mul ((hu.sub (continuous_fittest hS hS0)).pow 2))

private theorem periodic_limGrowth {γ β T : ℝ} {S u : ℝ → ℝ} (hSp : Function.Periodic S T)
    (hup : Function.Periodic u T) : Function.Periodic (limGrowth γ β S u) T := by
  intro t
  simp only [limGrowth, hSp t, hup t]

-- The growth rate approaches its limit.
private theorem fitness_sub_tendsto {γ d β T : ℝ} {S R ρ μ v : ℝ → ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hT : 0 < T) (hS : Continuous S) (hS0 : ∀ t, 0 ≤ S t) (hSp : Function.Periodic S T)
    (h : IsReducedPopulation γ d β S R ρ μ v) {u : ℝ → ℝ} (huc : Continuous u)
    (hup : Function.Periodic u T) (hμ : Tendsto (fun t => μ t - u t) atTop (𝓝 0)) :
    Tendsto (fun t => fitness γ S μ v t - limGrowth γ β S u t) atTop (𝓝 0) := by
  have hφ := continuous_fittest hS hS0
  obtain ⟨Φ, hΦ⟩ := ((hup.sub (hSp.comp fittest)).isBounded_of_continuous hT.ne'
    (huc.sub hφ)).exists_norm_le
  have h1 : Tendsto (fun t => 1 / v t - √(β / γ)) atTop (𝓝 0) := by
    simpa using (inv_v_tendsto hγ hβ h.1 h.2.2.2.1).sub_const √(β / γ)
  have h2 : Tendsto (fun t => (μ t - u t) * (u t - fittest (S t))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun x => ‖μ x - u x‖ * Φ) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hμ).mul_const Φ
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h3
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hΦ _ ⟨t, by simp⟩) (norm_nonneg _)
  have h4 := ((h1.const_mul γ).add ((hμ.pow 2).add (h2.const_mul 2) |>.const_mul γ)).neg
  simp only [mul_zero, add_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hv := isReduced_v_pos hγ hβ h ht
  simp only [fitness, limGrowth]
  rw [← gamma_mul_sqrt hγ]
  field_simp
  ring

private theorem continuous_fitness_clamp {γ d β : ℝ} {S R ρ μ v : ℝ → ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hS : Continuous S) (hS0 : ∀ t, 0 ≤ S t) (h : IsReducedPopulation γ d β S R ρ μ v) :
    Continuous fun t => fitness γ S μ v (max t 0) := by
  have hv := continuous_clamp fun t ht => (h.1 t ht).continuousAt
  have hμ := continuous_clamp fun t ht => (h.2.1 t ht).continuousAt
  have hvpos : ∀ t, v (max t 0) ≠ 0 := fun t => (isReduced_v_pos hγ hβ h (le_max_right t 0)).ne'
  have hφ : Continuous fun t => fittest (S (max t 0)) :=
    (continuous_fittest hS hS0).comp (continuous_id.max (continuous_const (y := (0 : ℝ))))
  have hg : Continuous fun t => maxFitness (S (max t 0)) :=
    (continuous_maxFitness hS hS0).comp (continuous_id.max (continuous_const (y := (0 : ℝ))))
  unfold fitness
  exact ((continuous_const.mul hg).sub (continuous_const.div hv hvpos)).sub
    (continuous_const.mul ((hμ.sub hφ).pow 2))

-- The standing hypotheses on a pair of populations, `ρ` and the other one `ρ'`, with total mass
-- `R`.
private structure PairHyp (γ d β β' : ℝ) (S R ρ μ v ρ' μ' v' : ℝ → ℝ) : Prop where
  hγ : 0 < γ
  hd : 0 < d
  hβ : 0 < β
  hβ' : 0 < β'
  hS : Continuous S
  hS0 : ∀ t, 0 ≤ S t
  hR : ∀ t, R t = ρ t + ρ' t
  h : IsReducedPopulation γ d β S R ρ μ v
  h' : IsReducedPopulation γ d β' S R ρ' μ' v'

section PairHyp

variable {γ d β β' : ℝ} {S R ρ μ v ρ' μ' v' : ℝ → ℝ}

private theorem pairSwap (H : PairHyp γ d β β' S R ρ μ v ρ' μ' v') :
    PairHyp γ d β' β S R ρ' μ' v' ρ μ v :=
  ⟨H.hγ, H.hd, H.hβ', H.hβ, H.hS, H.hS0, fun t => by rw [H.hR t, add_comm], H.h', H.h⟩

private theorem pairContR (H : PairHyp γ d β β' S R ρ μ v ρ' μ' v') :
    ∀ t, 0 ≤ t → ContinuousAt R t := by
  intro t ht
  have : R = fun t => ρ t + ρ' t := funext H.hR
  rw [this]
  exact (H.h.2.2.1 t ht).continuousAt.add (H.h'.2.2.1 t ht).continuousAt

private theorem pairPos (H : PairHyp γ d β β' S R ρ μ v ρ' μ' v') {t : ℝ} (ht : 0 ≤ t) :
    0 < ρ t :=
  isReduced_rho_pos H.hγ H.hβ H.hS H.hS0 H.h (pairContR H) ht

private theorem pairLe (H : PairHyp γ d β β' S R ρ μ v ρ' μ' v') {t : ℝ} (ht : 0 ≤ t) :
    ρ t ≤ ρ 0 + γ / d :=
  isReduced_rho_le H.hγ H.hd H.hβ H.hS H.hS0 H.h (pairContR H)
    (fun t ht => by rw [H.hR t]; linarith [pairPos (pairSwap H) ht]) ht

-- `(1 / ρ)' = -(fitness - d ρ') (1 / ρ) + d`.
private theorem pairInv (H : PairHyp γ d β β' S R ρ μ v ρ' μ' v') {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (ρ s)⁻¹) (-(fitness γ S μ v t - d * ρ' t) * (ρ t)⁻¹ + d) t := by
  have := isReduced_inv_hasDerivAt H.hγ H.hβ H.hS H.hS0 H.h (pairContR H) ht
  convert this using 1
  rw [H.hR t]
  have := pairPos H ht
  field_simp
  ring

end PairHyp

-- A population whose limiting growth rate has a nonpositive integral over a period dies out.
private theorem extinction {γ d β β' T : ℝ} {S R ρ μ v ρ' μ' v' : ℝ → ℝ}
    (H : PairHyp γ d β β' S R ρ μ v ρ' μ' v') (hT : 0 < T) (hSp : Function.Periodic S T)
    {u : ℝ → ℝ} (huc : Continuous u) (hup : Function.Periodic u T)
    (hμ : Tendsto (fun t => μ t - u t) atTop (𝓝 0))
    (hI : ∫ r in (0 : ℝ)..T, limGrowth γ β S u r ≤ 0) :
    Tendsto ρ atTop (𝓝 0) := by
  set Q := limGrowth γ β S u
  have hQc : Continuous Q := continuous_limGrowth H.hS H.hS0 huc
  set δ : ℝ → ℝ := fun t => fitness γ S μ v (max t 0) - Q t
  have hδc : Continuous δ := (continuous_fitness_clamp H.hγ H.hβ H.hS H.hS0 H.h).sub hQc
  have hδ : Tendsto δ atTop (𝓝 0) := by
    refine (fitness_sub_tendsto H.hγ H.hβ hT H.hS H.hS0 hSp H.h huc hup hμ).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [δ, Q, max_eq_left ht]
  have hy := tendsto_atTop_of_integral_nonpos hQc (periodic_limGrowth hSp hup) hT hI hδc hδ H.hd
    (fun t ht => pairInv H ht) (fun t ht => by
      have h1 := pairPos (pairSwap H) ht
      have h2 := inv_pos.2 (pairPos H ht)
      simp only [δ, max_eq_left ht]
      nlinarith [mul_pos (mul_pos H.hd h1) h2]) (fun t ht => inv_pos.2 (pairPos H ht))
  have := hy.inv_tendsto_atTop
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp

-- The population with the larger limiting growth rate over a period excludes the other one.
private theorem exclusion {γ d β β' T : ℝ} {S R ρ μ v ρ' μ' v' : ℝ → ℝ}
    (H : PairHyp γ d β β' S R ρ μ v ρ' μ' v') (hT : 0 < T) (hSp : Function.Periodic S T)
    {u u' : ℝ → ℝ} (huc : Continuous u) (hup : Function.Periodic u T)
    (hu'c : Continuous u') (hu'p : Function.Periodic u' T)
    (hμ : Tendsto (fun t => μ t - u t) atTop (𝓝 0))
    (hμ' : Tendsto (fun t => μ' t - u' t) atTop (𝓝 0))
    (hI : 0 < ∫ r in (0 : ℝ)..T, (limGrowth γ β S u r - limGrowth γ β' S u' r)) :
    Tendsto ρ' atTop (𝓝 0) := by
  set Q := limGrowth γ β S u
  set Q' := limGrowth γ β' S u'
  have hQc : Continuous Q := continuous_limGrowth H.hS H.hS0 huc
  have hQ'c : Continuous Q' := continuous_limGrowth H.hS H.hS0 hu'c
  set δ : ℝ → ℝ := fun t => (fitness γ S μ v (max t 0) - Q t) - (fitness γ S μ' v' (max t 0) - Q' t)
  have hδc : Continuous δ :=
    ((continuous_fitness_clamp H.hγ H.hβ H.hS H.hS0 H.h).sub hQc).sub
      ((continuous_fitness_clamp H.hγ H.hβ' H.hS H.hS0 H.h').sub hQ'c)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 := (fitness_sub_tendsto H.hγ H.hβ hT H.hS H.hS0 hSp H.h huc hup hμ).sub
      (fitness_sub_tendsto H.hγ H.hβ' hT H.hS H.hS0 hSp H.h' hu'c hu'p hμ')
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [δ, Q, Q', max_eq_left ht]
  -- the ratio `r = ρ' / ρ`
  have hr : ∀ t, 0 ≤ t → HasDerivAt (fun s => ρ' s * (ρ s)⁻¹)
      (-((Q t - Q' t) + δ t) * (ρ' t * (ρ t)⁻¹) + (fun _ => (0 : ℝ)) t +
        (fun _ => (0 : ℝ)) t) t := by
    intro t ht
    have h1 := H.h'.2.2.1 t ht
    have h2 := isReduced_inv_hasDerivAt H.hγ H.hβ H.hS H.hS0 H.h (pairContR H) ht
    have := h1.mul h2
    convert this using 1
    simp only [δ, max_eq_left ht, fitness]
    ring
  have hlim := tendsto_sub_periodic (A := fun t => Q t - Q' t) (B := fun _ => 0) (hQc.sub hQ'c)
    (fun t => by simp only [Q, Q', periodic_limGrowth hSp hup t, periodic_limGrowth hSp hu'p t])
    hT hI (zs := fun _ => 0) (fun _ => rfl) (fun t => by simpa using hasDerivAt_const t (0 : ℝ))
    hδc continuous_const hδ tendsto_const_nhds hr
  simp only [sub_zero] at hlim
  have hB := fun t (ht : 0 ≤ t) => pairLe H ht
  refine squeeze_zero' ?_ ?_ (hlim.mul_const (ρ 0 + γ / d) |>.trans (by rw [zero_mul]))
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (pairPos (pairSwap H) ht).le
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have h1 := pairPos H ht
    have h2 := pairPos (pairSwap H) ht
    calc ρ' t = ρ' t * (ρ t)⁻¹ * ρ t := by field_simp
      _ ≤ ρ' t * (ρ t)⁻¹ * (ρ 0 + γ / d) := mul_le_mul_of_nonneg_left (hB t ht) (by positivity)

-- A continuous, periodic, positive function has a positive lower bound.
private theorem periodic_pos_lower {z : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hzc : Continuous z)
    (hzp : Function.Periodic z T) (hz : ∀ t, 0 < z t) : ∃ m, 0 < m ∧ ∀ t, m ≤ z t := by
  have hK := hzp.compact_of_continuous hT.ne' hzc
  obtain ⟨m, ⟨⟨t₀, rfl⟩, hmin⟩⟩ := hK.exists_isLeast (range_nonempty z)
  exact ⟨z t₀, hz t₀, fun t => hmin ⟨t, rfl⟩⟩

-- When the other population dies out and the limiting growth rate has a positive integral over a
-- period, the mass approaches `1 / zs`, for the periodic solution `zs` of `z' = -Q z + d`.
private theorem survival {γ d β β' T : ℝ} {S R ρ μ v ρ' μ' v' : ℝ → ℝ}
    (H : PairHyp γ d β β' S R ρ μ v ρ' μ' v') (hT : 0 < T) (hSp : Function.Periodic S T)
    {u : ℝ → ℝ} (huc : Continuous u) (hup : Function.Periodic u T)
    (hμ : Tendsto (fun t => μ t - u t) atTop (𝓝 0)) (hρ' : Tendsto ρ' atTop (𝓝 0))
    (hI : 0 < ∫ r in (0 : ℝ)..T, limGrowth γ β S u r) {zs : ℝ → ℝ}
    (hzsp : Function.Periodic zs T) (hzs : ∀ t, HasDerivAt zs (-limGrowth γ β S u t * zs t + d) t)
    (hzs0 : ∀ t, 0 < zs t) :
    Tendsto (fun t => ρ t - (zs t)⁻¹) atTop (𝓝 0) := by
  set Q := limGrowth γ β S u
  have hQc : Continuous Q := continuous_limGrowth H.hS H.hS0 huc
  have hρ'c := continuous_clamp fun t ht => (H.h'.2.2.1 t ht).continuousAt
  set δ : ℝ → ℝ := fun t => fitness γ S μ v (max t 0) - Q t - d * ρ' (max t 0)
  have hδc : Continuous δ :=
    ((continuous_fitness_clamp H.hγ H.hβ H.hS H.hS0 H.h).sub hQc).sub (continuous_const.mul hρ'c)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 := (fitness_sub_tendsto H.hγ H.hβ hT H.hS H.hS0 hSp H.h huc hup hμ).sub
      ((tendsto_clamp hρ').const_mul d)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [δ, Q, max_eq_left ht]
  have hlim := tendsto_sub_periodic (A := Q) (B := fun _ => d) hQc (periodic_limGrowth hSp hup) hT
    hI hzsp hzs hδc continuous_const hδ tendsto_const_nhds (z := fun s => (ρ s)⁻¹) fun t ht => by
      have := pairInv H ht
      convert this using 1
      simp only [δ, max_eq_left ht]
      ring
  have hzsc : Continuous zs := continuous_iff_continuousAt.2 fun t => (hzs t).continuousAt
  obtain ⟨m, hm, hzm⟩ := periodic_pos_lower hT hzsc hzsp hzs0
  set B := ρ 0 + γ / d
  have hlim' := (tendsto_zero_iff_norm_tendsto_zero.1 hlim).mul_const (B / m)
  rw [zero_mul] at hlim'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim'
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h1 := pairPos H ht
  have h2 := pairLe H ht
  have h3 := hzs0 t
  have h4 := hzm t
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have e : ρ t - (zs t)⁻¹ = -((ρ t)⁻¹ - zs t) * (ρ t / zs t) := by field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (div_pos h1 h3)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [div_le_div_iff₀ h3 hm]
  calc ρ t * m ≤ B * m := mul_le_mul_of_nonneg_right h2 hm.le
    _ ≤ B * zs t := mul_le_mul_of_nonneg_left h4 (le_trans h1.le h2)

/-! ### The constant environment -/

/-- **Persistence and extinction in a constant environment.** Let $\gamma, d > 0$ be the maximal
proliferation rate and the competition rate, $0 < \beta_L < \beta_H$ the rates of spontaneous
phenotypic variation of two populations $H$ and $L$, and $\bar S \ge 0$ a constant nutrient level,
with $\bar\varphi = \frac{1}{1+\bar S}$ and
$\bar g = \frac{\bar S}{1+\bar S} + \frac{1}{(1+\bar S)^2}$. For $i \in \{H, L\}$ let
$\rho_i, \mu_i, v_i$ be real functions with $v_i(0) > 0$, $\rho_i(0) > 0$ and, for every $t \ge 0$,

$$v_i' = 2(\gamma - \beta_i v_i^2), \qquad \mu_i' = \frac{2\gamma}{v_i}(\bar\varphi - \mu_i), \qquad
\rho_i' = \Big(\gamma\bar g - \frac{\gamma}{v_i} - \gamma(\mu_i - \bar\varphi)^2 -
d(\rho_H + \rho_L)\Big)\rho_i,$$

the equations of the mass $\rho_i$, the mean $\mu_i$ and the inverse variance $v_i = 1/\sigma_i^2$
of a Gaussian phenotype distribution. Then $\rho_H(t) \to 0$ as $t \to \infty$. If
$\sqrt{\gamma\beta_L} \ge \gamma\bar g$, then $\rho_L(t) \to 0$. If
$\sqrt{\gamma\beta_L} < \gamma\bar g$, then

$$\rho_L(t) \to \frac{\gamma\bar g - \sqrt{\gamma\beta_L}}{d}, \qquad \mu_L(t) \to \bar\varphi,
\qquad \sigma_L^2(t) \to \sqrt{\beta_L/\gamma}.$$

Source: A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini and T. Lorenzi,
"Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating
environments", J. Math. Biol. 80(3) (2020), 775–807, Theorem 3, (24)–(28), which is stated there for
the Gaussian solutions of the model (3) with (4), (5), (7) and (11), the constant nutrient level
(22) and the Gaussian initial data (12). -/
theorem constant_environment {γ d βH βL Sbar : ℝ} (hγ : 0 < γ) (hd : 0 < d) (hβL : 0 < βL)
    (hβ : βL < βH) (hS : 0 ≤ Sbar) {ρH μH vH ρL μL vL : ℝ → ℝ}
    (hH : IsReducedPopulation γ d βH (fun _ => Sbar) (ρH + ρL) ρH μH vH)
    (hL : IsReducedPopulation γ d βL (fun _ => Sbar) (ρH + ρL) ρL μL vL) :
    Tendsto ρH atTop (𝓝 0) ∧
      (γ * maxFitness Sbar ≤ √(γ * βL) → Tendsto ρL atTop (𝓝 0)) ∧
      (√(γ * βL) < γ * maxFitness Sbar →
        Tendsto ρL atTop (𝓝 ((γ * maxFitness Sbar - √(γ * βL)) / d)) ∧
        Tendsto μL atTop (𝓝 (fittest Sbar)) ∧ Tendsto (fun t => 1 / vL t) atTop (𝓝 √(βL / γ))) := by
  have hβH : 0 < βH := hβL.trans hβ
  have hSc : Continuous fun _ : ℝ => Sbar := continuous_const
  have hS0 : ∀ _ : ℝ, 0 ≤ Sbar := fun _ => hS
  have HH : PairHyp γ d βH βL (fun _ => Sbar) (ρH + ρL) ρH μH vH ρL μL vL :=
    ⟨hγ, hd, hβH, hβL, hSc, hS0, fun _ => rfl, hH, hL⟩
  have HL := pairSwap HH
  set u : ℝ → ℝ := fun _ => fittest Sbar
  have huc : Continuous u := continuous_const
  have hup : Function.Periodic u 1 := fun _ => rfl
  have hSp : Function.Periodic (fun _ : ℝ => Sbar) 1 := fun _ => rfl
  have hu : ∀ β, ∀ t, HasDerivAt u (2 * √(γ * β) * (fittest Sbar - u t)) t := fun β t => by
    simpa [u] using hasDerivAt_const t (fittest Sbar)
  have hμH := mean_tendsto hγ hβH one_pos hSc hS0 hSp hH hup (hu βH)
  have hμL := mean_tendsto hγ hβL one_pos hSc hS0 hSp hL hup (hu βL)
  have hQ : ∀ β, limGrowth γ β (fun _ => Sbar) u = fun _ => γ * maxFitness Sbar - √(γ * β) := by
    intro β; funext t; simp [limGrowth, u]
  have hint : ∀ c : ℝ, ∫ _ in (0 : ℝ)..1, c = c := fun c => by simp
  have hsq : √(γ * βL) < √(γ * βH) :=
    Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hβ hγ)
  have hHdies : Tendsto ρH atTop (𝓝 0) := by
    by_cases hc : γ * maxFitness Sbar ≤ √(γ * βL)
    · refine extinction HH one_pos hSp huc hup hμH ?_
      rw [hQ, hint]; linarith
    · refine exclusion HL one_pos hSp huc hup huc hup hμL hμH ?_
      simp only [hQ, hint]; linarith
  refine ⟨hHdies, fun hc => ?_, fun hc => ?_⟩
  · refine extinction HL one_pos hSp huc hup hμL ?_
    rw [hQ, hint]; linarith
  · set q := γ * maxFitness Sbar - √(γ * βL)
    have hq : 0 < q := by simp only [q]; linarith
    have hsurv := survival HL one_pos hSp huc hup hμL hHdies (by rw [hQ, hint]; exact hq)
      (zs := fun _ => d / q) (fun _ => rfl) (fun t => by
        rw [hQ]
        have : -q * (d / q) + d = 0 := by field_simp; ring
        convert hasDerivAt_const t (d / q) using 1) (fun _ => div_pos hd hq)
    refine ⟨?_, ?_, ?_⟩
    · have := hsurv.add_const (q / d)
      simp only [inv_div, zero_add, sub_add_cancel] at this
      exact this
    · simpa [u] using hμL.add_const (fittest Sbar)
    · exact inv_v_tendsto hγ hβL hL.1 hL.2.2.2.1

/-! ### The periodic environment -/

/-- **The mean phenotype in a periodic environment.** Let $\gamma, \beta, T > 0$ and let
$S : \mathbb{R} \to \mathbb{R}$ be a continuous, $T$-periodic nutrient level with $S \ge 0$, with
$\varphi(t) = \frac{1}{1+S(t)}$ and $g(t) = \frac{S(t)}{1+S(t)} + \frac{1}{(1+S(t))^2}$. Then the
equation $u' = 2\sqrt{\gamma\beta}\,(\varphi - u)$ on $\mathbb{R}$ has exactly one $T$-periodic
solution. Every $T$-periodic solution $u$ of it satisfies $\int_0^T u = \int_0^T \varphi$, and
$\mu(t) - u(t) \to 0$ as $t \to \infty$ for every real $d$ and real functions $R, \rho, \mu, v$ with
$v(0) > 0$, $\rho(0) > 0$ and, for every $t \ge 0$,

$$v' = 2(\gamma - \beta v^2), \qquad \mu' = \frac{2\gamma}{v}(\varphi - \mu), \qquad
\rho' = \Big(\gamma g - \frac{\gamma}{v} - \gamma(\mu - \varphi)^2 - dR\Big)\rho,$$

the equations of the mass $\rho$, the mean $\mu$ and the inverse variance $v$ of a Gaussian
phenotype distribution of a population with rate $\beta$ of spontaneous phenotypic variation, where
$R$ is the total mass of the competing populations.

Source: A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini and T. Lorenzi,
"Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating
environments", J. Math. Biol. 80(3) (2020), 775–807, Lemma 1, (49)–(51), and the proof of Theorem 4,
Step 1, (63), which are stated there for Lipschitz continuous, $T$-periodic nutrient levels (47) and
the model (3) with (5), (7) and (11); the proofs are derived here. -/
theorem periodic_mean {γ d β T : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hT : 0 < T) {S : ℝ → ℝ}
    (hS : Continuous S) (hS0 : ∀ t, 0 ≤ S t) (hSp : Function.Periodic S T) :
    (∃! u : ℝ → ℝ, Function.Periodic u T ∧
      ∀ t, HasDerivAt u (2 * √(γ * β) * (fittest (S t) - u t)) t) ∧
    ∀ u : ℝ → ℝ, Function.Periodic u T →
      (∀ t, HasDerivAt u (2 * √(γ * β) * (fittest (S t) - u t)) t) →
      (∫ t in (0 : ℝ)..T, u t) = (∫ t in (0 : ℝ)..T, fittest (S t)) ∧
      ∀ R ρ μ v : ℝ → ℝ, IsReducedPopulation γ d β S R ρ μ v →
        Tendsto (fun t => μ t - u t) atTop (𝓝 0) := by
  set a := 2 * √(γ * β)
  have ha : 0 < a := by positivity
  have hφ := continuous_fittest hS hS0
  have hφp : Function.Periodic (fun t => fittest (S t)) T := fun t => by simp only [hSp t]
  have hI : 0 < ∫ _ in (0 : ℝ)..T, a := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; positivity
  refine ⟨?_, fun u hup hu => ⟨?_, fun R ρ μ v h => mean_tendsto hγ hβ hT hS hS0 hSp h hup hu⟩⟩
  · obtain ⟨z, hzp, hz, -⟩ := exists_periodic_solution (A := fun _ => a)
      (B := fun t => a * fittest (S t)) continuous_const (fun _ => rfl)
      (continuous_const.mul hφ) (fun t => by simp only [hSp t]) hT hI
    refine ⟨z, ⟨hzp, fun t => by convert hz t using 1; ring⟩, fun y ⟨hyp, hy⟩ => ?_⟩
    exact periodic_solution_unique (A := fun _ => a) (B := fun t => a * fittest (S t))
      continuous_const (fun _ => rfl) hI hyp hzp (fun t => by convert hy t using 1; ring) hz
  · have hdu : ∫ t in (0 : ℝ)..T, a * (fittest (S t) - u t) = u T - u 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hu t)
        ((continuous_const.mul (hφ.sub (continuous_iff_continuousAt.2 fun t =>
          (hu t).continuousAt))).intervalIntegrable _ _)
    have huT : u T = u 0 := by simpa using hup 0
    rw [huT, sub_self, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hφ.intervalIntegrable _ _)
        ((continuous_iff_continuousAt.2 fun t =>
          (hu t).continuousAt).intervalIntegrable _ _)] at hdu
    have := (mul_eq_zero.1 hdu).resolve_left ha.ne'
    linarith

-- `∫₀ᵀ Q = γ ∫₀ᵀ g - T Λ`, where `Λ = √(γ β) + (γ / T) ∫₀ᵀ (u - φ)²`.
private theorem integral_limGrowth {γ β T : ℝ} (hT : 0 < T) {S u : ℝ → ℝ} (hS : Continuous S)
    (hS0 : ∀ t, 0 ≤ S t) (huc : Continuous u) :
    ∫ t in (0 : ℝ)..T, limGrowth γ β S u t =
      T * (γ / T * (∫ t in (0 : ℝ)..T, maxFitness (S t)) -
        (√(γ * β) + γ / T * ∫ t in (0 : ℝ)..T, (u t - fittest (S t)) ^ 2)) := by
  have hg := continuous_maxFitness hS hS0
  have hφ := continuous_fittest hS hS0
  unfold limGrowth
  have hc1 : Continuous fun t => γ * maxFitness (S t) - √(γ * β) :=
    (continuous_const.mul hg).sub continuous_const
  have hc2 : Continuous fun t => γ * (u t - fittest (S t)) ^ 2 :=
    continuous_const.mul ((huc.sub hφ).pow 2)
  have hc3 : Continuous fun t => γ * maxFitness (S t) := continuous_const.mul hg
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 T) (hc2.intervalIntegrable 0 T),
    intervalIntegral.integral_sub (hc3.intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable 0 T),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp
  ring

/-- **The bet-hedging threshold in a periodic environment.** Let $\gamma, d, T > 0$, let
$\beta_1, \beta_2 > 0$ be the rates of spontaneous phenotypic variation of two populations $1$ and
$2$, and let $S : \mathbb{R} \to \mathbb{R}$ be a continuous, $T$-periodic nutrient level with
$S \ge 0$, with $\varphi(t) = \frac{1}{1+S(t)}$ and
$g(t) = \frac{S(t)}{1+S(t)} + \frac{1}{(1+S(t))^2}$. For $i \in \{1, 2\}$ let $\rho_i, \mu_i, v_i$
be real functions with $v_i(0) > 0$, $\rho_i(0) > 0$ and, for every $t \ge 0$,

$$v_i' = 2(\gamma - \beta_i v_i^2), \qquad \mu_i' = \frac{2\gamma}{v_i}(\varphi - \mu_i), \qquad
\rho_i' = \Big(\gamma g - \frac{\gamma}{v_i} - \gamma(\mu_i - \varphi)^2 -
d(\rho_1 + \rho_2)\Big)\rho_i,$$

the equations of the mass $\rho_i$, the mean $\mu_i$ and the inverse variance $v_i$ of a Gaussian
phenotype distribution. Let $u_i$ be a $T$-periodic solution of
$u_i' = 2\sqrt{\gamma\beta_i}\,(\varphi - u_i)$ on $\mathbb{R}$, and let

$$\Lambda_i = \sqrt{\gamma\beta_i} + \frac{\gamma}{T}\int_0^T (u_i - \varphi)^2, \qquad
G = \frac{\gamma}{T}\int_0^T g.$$

If $\Lambda_1 \ge G$ and $\Lambda_2 \ge G$, then $\rho_1(t) \to 0$ and $\rho_2(t) \to 0$ as
$t \to \infty$. If $\Lambda_1 < \Lambda_2$ and $\Lambda_1 < G$, then $\rho_2(t) \to 0$, and there is
a positive $T$-periodic solution $w$ of
$w' = \big(\gamma g - \sqrt{\gamma\beta_1} - \gamma(u_1 - \varphi)^2 - dw\big)w$ on $\mathbb{R}$
with $\frac{1}{T}\int_0^T w = \frac{G - \Lambda_1}{d}$ such that $\rho_1(t) - w(t) \to 0$,
$\mu_1(t) - u_1(t) \to 0$ and $1/v_1(t) \to \sqrt{\beta_1/\gamma}$.

Source: A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini and T. Lorenzi,
"Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating
environments", J. Math. Biol. 80(3) (2020), 775–807, Lemma 2, (52)–(56), and Theorem 4, (57)–(61),
which are stated there for Lipschitz continuous, $T$-periodic nutrient levels (47), the model (3)
with (4), (5), (7) and (11) and the Gaussian initial data (12), with the surviving population the
arg min of $\Lambda_i$ and the other the arg max; the proof of Lemma 2 is derived here. -/
theorem periodic_threshold {γ d β₁ β₂ T : ℝ} (hγ : 0 < γ) (hd : 0 < d) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hT : 0 < T) {S : ℝ → ℝ} (hS : Continuous S) (hS0 : ∀ t, 0 ≤ S t)
    (hSp : Function.Periodic S T) {ρ₁ μ₁ v₁ ρ₂ μ₂ v₂ u₁ u₂ : ℝ → ℝ}
    (h₁ : IsReducedPopulation γ d β₁ S (ρ₁ + ρ₂) ρ₁ μ₁ v₁)
    (h₂ : IsReducedPopulation γ d β₂ S (ρ₁ + ρ₂) ρ₂ μ₂ v₂) (hu₁p : Function.Periodic u₁ T)
    (hu₁ : ∀ t, HasDerivAt u₁ (2 * √(γ * β₁) * (fittest (S t) - u₁ t)) t)
    (hu₂p : Function.Periodic u₂ T)
    (hu₂ : ∀ t, HasDerivAt u₂ (2 * √(γ * β₂) * (fittest (S t) - u₂ t)) t) :
    let G := γ / T * ∫ t in (0 : ℝ)..T, maxFitness (S t)
    let Λ₁ := √(γ * β₁) + γ / T * ∫ t in (0 : ℝ)..T, (u₁ t - fittest (S t)) ^ 2
    let Λ₂ := √(γ * β₂) + γ / T * ∫ t in (0 : ℝ)..T, (u₂ t - fittest (S t)) ^ 2
    (G ≤ Λ₁ → G ≤ Λ₂ → Tendsto ρ₁ atTop (𝓝 0) ∧ Tendsto ρ₂ atTop (𝓝 0)) ∧
    (Λ₁ < Λ₂ → Λ₁ < G → Tendsto ρ₂ atTop (𝓝 0) ∧
      ∃ w : ℝ → ℝ, Function.Periodic w T ∧ (∀ t, 0 < w t) ∧
        (∀ t, HasDerivAt w ((γ * maxFitness (S t) - √(γ * β₁) - γ * (u₁ t - fittest (S t)) ^ 2 -
          d * w t) * w t) t) ∧
        1 / T * (∫ t in (0 : ℝ)..T, w t) = (G - Λ₁) / d ∧
        Tendsto (fun t => ρ₁ t - w t) atTop (𝓝 0) ∧
        Tendsto (fun t => μ₁ t - u₁ t) atTop (𝓝 0) ∧
        Tendsto (fun t => 1 / v₁ t) atTop (𝓝 √(β₁ / γ))) := by
  intro G Λ₁ Λ₂
  have H₁ : PairHyp γ d β₁ β₂ S (ρ₁ + ρ₂) ρ₁ μ₁ v₁ ρ₂ μ₂ v₂ :=
    ⟨hγ, hd, hβ₁, hβ₂, hS, hS0, fun _ => rfl, h₁, h₂⟩
  have H₂ := pairSwap H₁
  have hu₁c : Continuous u₁ := continuous_iff_continuousAt.2 fun t => (hu₁ t).continuousAt
  have hu₂c : Continuous u₂ := continuous_iff_continuousAt.2 fun t => (hu₂ t).continuousAt
  have hμ₁ := mean_tendsto hγ hβ₁ hT hS hS0 hSp h₁ hu₁p hu₁
  have hμ₂ := mean_tendsto hγ hβ₂ hT hS hS0 hSp h₂ hu₂p hu₂
  have hI₁ := integral_limGrowth (γ := γ) (β := β₁) hT hS hS0 hu₁c
  have hI₂ := integral_limGrowth (γ := γ) (β := β₂) hT hS hS0 hu₂c
  refine ⟨fun hc₁ hc₂ => ⟨?_, ?_⟩, fun hlt hpos => ⟨?_, ?_⟩⟩
  · refine extinction H₁ hT hSp hu₁c hu₁p hμ₁ ?_
    rw [hI₁]; exact mul_nonpos_of_nonneg_of_nonpos hT.le (by linarith)
  · refine extinction H₂ hT hSp hu₂c hu₂p hμ₂ ?_
    rw [hI₂]; exact mul_nonpos_of_nonneg_of_nonpos hT.le (by linarith)
  · refine exclusion H₁ hT hSp hu₁c hu₁p hu₂c hu₂p hμ₁ hμ₂ ?_
    rw [intervalIntegral.integral_sub ((continuous_limGrowth hS hS0 hu₁c).intervalIntegrable _ _)
      ((continuous_limGrowth hS hS0 hu₂c).intervalIntegrable _ _), hI₁, hI₂]
    nlinarith
  · set Q := limGrowth γ β₁ S u₁
    have hQc : Continuous Q := continuous_limGrowth hS hS0 hu₁c
    have hIQ : 0 < ∫ t in (0 : ℝ)..T, Q t := by
      rw [hI₁]; exact mul_pos hT (by linarith)
    obtain ⟨zs, hzsp, hzs, hzs0⟩ := exists_periodic_solution (B := fun _ => d) hQc
      (periodic_limGrowth hSp hu₁p) continuous_const (fun _ => rfl) hT hIQ
    have hzpos := hzs0 fun _ => hd
    have hρ₂ := exclusion H₁ hT hSp hu₁c hu₁p hu₂c hu₂p hμ₁ hμ₂ (by
      rw [intervalIntegral.integral_sub ((continuous_limGrowth hS hS0 hu₁c).intervalIntegrable _ _)
        ((continuous_limGrowth hS hS0 hu₂c).intervalIntegrable _ _), hI₁, hI₂]
      nlinarith)
    have hsurv := survival H₁ hT hSp hu₁c hu₁p hμ₁ hρ₂ hIQ hzsp hzs hzpos
    have hw : ∀ t, HasDerivAt (fun s => (zs s)⁻¹) ((Q t - d * (zs t)⁻¹) * (zs t)⁻¹) t := by
      intro t
      have := (hzs t).inv (hzpos t).ne'
      convert this using 1
      have := hzpos t
      field_simp
      ring
    have hwc : Continuous fun s => (zs s)⁻¹ :=
      continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
    refine ⟨fun t => (zs t)⁻¹, fun t => by simp only [hzsp t], fun t => inv_pos.2 (hzpos t),
      fun t => by simpa [Q, limGrowth] using hw t, ?_, hsurv, hμ₁,
      inv_v_tendsto hγ hβ₁ h₁.1 h₁.2.2.2.1⟩
    -- the average of `w`: `∫₀ᵀ (Q - d w) = log w T - log w 0 = 0`
    have hlog : ∀ t, HasDerivAt (fun s => Real.log (zs s)⁻¹) (Q t - d * (zs t)⁻¹) t := by
      intro t
      have := (hw t).log (inv_pos.2 (hzpos t)).ne'
      convert this using 1
      have := hzpos t
      field_simp
    have h1 : ∫ t in (0 : ℝ)..T, (Q t - d * (zs t)⁻¹) =
        Real.log (zs T)⁻¹ - Real.log (zs 0)⁻¹ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hlog t)
        ((hQc.sub (continuous_const.mul hwc)).intervalIntegrable _ _)
    have hzT : zs T = zs 0 := by simpa using hzsp 0
    have hc4 : Continuous fun t => d * (zs t)⁻¹ := continuous_const.mul hwc
    rw [hzT, sub_self, intervalIntegral.integral_sub (hQc.intervalIntegrable 0 T)
      (hc4.intervalIntegrable 0 T), intervalIntegral.integral_const_mul, hI₁] at h1
    have h2 : T * (G - Λ₁) - d * ∫ t in (0 : ℝ)..T, (zs t)⁻¹ = 0 := h1
    have h3 : ∫ t in (0 : ℝ)..T, (zs t)⁻¹ = T * (G - Λ₁) / d := by
      rw [eq_div_iff hd.ne']; linarith
    change 1 / T * (∫ t in (0 : ℝ)..T, (zs t)⁻¹) = (G - Λ₁) / d
    rw [h3]
    field_simp

end Domains.Biology.Ecology.BetHedgingPhenotypeStructured
