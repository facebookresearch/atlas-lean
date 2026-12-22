/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Explicit travelling pulse for a stiff chemotactic response

Bacteria of density $\rho$ in a one-dimensional channel respond to a chemoattractant $S$ that they
secrete and to a nutrient $N$ that they consume:
$\partial_t\rho = D_\rho\partial_{xx}\rho - \partial_x(\rho u_S + \rho u_N)$,
$\partial_tS = D_S\partial_{xx}S - \alpha S + \beta\rho$ and
$\partial_tN = D_N\partial_{xx}N - \gamma\rho N$, with the chemotactic velocities of a stiff
response
$u_S = \chi_S\big(1 - (\epsilon\,\partial_tS/\partial_xS)^2\big)_+\operatorname{sign}(\partial_xS)$
and
$u_N = \chi_N\big(1 - (\epsilon\,\partial_tN/\partial_xN)^2\big)_+\operatorname{sign}(\partial_xN)$.
For travelling profiles $\rho(x - \sigma t)$, $S(x - \sigma t)$ and $N(x - \sigma t)$,
$\partial_tS = -\sigma S'$ and $\partial_xS = S'$, and the velocities are constant on each side of
the peak $z = 0$ once $S' > 0$ behind it, $S' < 0$ ahead of it and $N' > 0$.

## Main results

- `travelling_pulse_profile`: under that ansatz, the cell density of a travelling pulse is the
  asymmetric double exponential $\rho(0)e^{\lambda^\mp z}$, with $\lambda^- > 0 > \lambda^+$ unless
  $\rho(0) = 0$.
- `pulse_speed_equation`: for that profile and the chemoattractant $S = K * \beta\rho$, the total
  mass is $\rho_0(1/\lambda^- + 1/|\lambda^+|)$, and $S'(0) = 0$ is the speed equation, in which
  neither $\rho_0$ nor $D_\rho$ appears.
- `existsUnique_pulse_speed`: the speed equation has exactly one root
  $\sigma \in (0, \epsilon^{-1})$.
- `cluster_profile`: without nutrient, a stationary cluster is $\rho(0)e^{-\chi_S|x|/D_\rho}$.

## Notes

On each side of the peak the cell equation reads $D_\rho\rho'' = (u - \sigma)\rho'$ with $u$
constant, so $\rho' - \lambda\rho$ is constant there; its limit is the limit of $\rho'$, which is
$0$ as $\rho$ has a limit at infinity. The convolution is split at $z$ into the integrals of
$e^{(a_2 + a_3)y}\rho(y)$ over $(-\infty, z]$ and of $e^{-(a_2 - a_3)y}\rho(y)$ over $(z, \infty)$,
and the fundamental theorem of calculus gives
$S'(0) = a_1\beta\rho_0\big(-\tfrac{a_2 + a_3}{a_2 + a_3 + \lambda^-} +
\tfrac{a_2 - a_3}{a_2 - a_3 - \lambda^+}\big)$. It vanishes exactly when
$(a_2 - a_3)\lambda^- + (a_2 + a_3)\lambda^+ = 0$, the source's (2.5), which is its (2.6) as
$2D_Sa_2 = \sqrt{4D_S\alpha + \sigma^2}$. On $(0, \epsilon^{-1})$ the left side of (2.6) minus its
right side decreases strictly from $\chi_N$ to $-\infty$.

The hypotheses $\chi_N > 0$, $\chi_S \ge 0$ and $D_S\alpha > 0$ of `existsUnique_pulse_speed` are
not in the source's statement.

Not stated here: that the stiff velocities are a limit of the run-and-tumble kinetic model (the
source's Appendix A), that $K * \beta\rho$ is the solution of the chemoattractant equation that
vanishes at $\pm\infty$, and the comparisons with experiments.

## References

- [N. Bournaveas, A. Buguin, V. Calvez, B. Perthame, J. Saragosti and P. Silberzan,
  *Mathematical description of bacterial traveling pulses*
  (§§2.1–2.3, pp. 6–10)][bournaveas2009pulses], the preprint, which the docstrings credit.
- [J. Saragosti, V. Calvez, N. Bournaveas, A. Buguin, P. Silberzan and B. Perthame,
  *Mathematical Description of Bacterial Traveling Pulses*][saragosti2010pulses], PLoS Computational
  Biology 6(8) (2010), e1000890, the published version. It leaves the time derivative
  $\partial_t S$ out of the fluxes (p. 3), so its (7) and (8) (p. 4) are the case $\epsilon = 0$ of
  `travelling_pulse_profile` and `pulse_speed_equation`, and its unique speed lies in
  $(0, \chi_N)$ (p. 4), a case that `existsUnique_pulse_speed`, which takes $\epsilon > 0$, does not
  cover. Its (10) and the profile after it (p. 5) are the preprint's (2.7) and the profile of
  `cluster_profile`.
-/

@[expose] public section

namespace Domains.Biology.PatternFormation.StiffChemotacticPulse

open Filter Set Topology MeasureTheory

/-- A function on `(-∞, 0)` with a finite limit at `-∞` cannot have a derivative tending to a
positive limit there. -/
private theorem not_tendsto_deriv_pos {f f' : ℝ → ℝ} {L κ : ℝ}
    (hf : ∀ z < 0, HasDerivAt f (f' z) z) (hL : Tendsto f atBot (𝓝 L))
    (hκ : Tendsto f' atBot (𝓝 κ)) (hpos : 0 < κ) : False := by
  obtain ⟨M, hM⟩ := eventually_atBot.1 (hκ.eventually (lt_mem_nhds (half_lt_self hpos)))
  obtain ⟨N, hN⟩ := eventually_atBot.1 (hL.eventually (lt_mem_nhds (sub_one_lt L)))
  set M' := min M (-1) with hM'
  have hM'0 : M' < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set B := |f M'| + |L| + 1 with hB
  have hBpos : 0 < B := by positivity
  set z₀ := min (min N (M' - 1)) (M' - 2 * B / κ) with hz₀
  have hz₀M : z₀ < M' := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _))
    (by linarith)
  have hz₀N : z₀ ≤ N := le_trans (min_le_left _ _) (min_le_left _ _)
  have hz₀B : z₀ ≤ M' - 2 * B / κ := min_le_right _ _
  have hcont : ContinuousOn f (Icc z₀ M') := fun x hx =>
    (hf x (lt_of_le_of_lt hx.2 hM'0)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hz₀M hcont
    (fun x hx => hf x (lt_trans hx.2 hM'0))
  have hfc : κ / 2 < f' c := hM c (le_trans hc.2.le (min_le_left _ _))
  have hpos' : 0 < M' - z₀ := by linarith
  have hdiff : κ / 2 * (M' - z₀) < f M' - f z₀ := by
    rw [hslope] at hfc
    rwa [lt_div_iff₀ hpos'] at hfc
  have hgap : B ≤ κ / 2 * (M' - z₀) := by
    have h1 : 2 * B / κ ≤ M' - z₀ := by linarith
    have h2 : 2 * B ≤ (M' - z₀) * κ := by
      have := (div_le_iff₀ hpos).1 h1
      linarith
    nlinarith
  have hlow := hN z₀ hz₀N
  have habs1 : f M' ≤ |f M'| := le_abs_self _
  have habs2 : -|L| ≤ L := neg_abs_le L
  linarith

/-- A function on `(-∞, 0)` with a finite limit at `-∞` whose derivative has a limit there:
that limit is `0`. -/
private theorem tendsto_deriv_eq_zero {f f' : ℝ → ℝ} {L κ : ℝ}
    (hf : ∀ z < 0, HasDerivAt f (f' z) z) (hL : Tendsto f atBot (𝓝 L))
    (hκ : Tendsto f' atBot (𝓝 κ)) : κ = 0 := by
  rcases lt_trichotomy κ 0 with hneg | hzero | hpos
  · exact (not_tendsto_deriv_pos (f := fun z => -f z) (f' := fun z => -f' z)
      (fun z hz => (hf z hz).neg) hL.neg hκ.neg (neg_pos.2 hneg)).elim
  · exact hzero
  · exact (not_tendsto_deriv_pos hf hL hκ hpos).elim

/-- **Left half-line.** If `ρ'' = l ρ'` on `(-∞, 0)`, `ρ` is continuous from the left at `0` and
`ρ → 0` at `-∞`, then `ρ z = ρ 0 * exp (l z)` for `z ≤ 0`, and `l > 0` unless `ρ 0 = 0`. -/
private theorem eq_mul_exp_Iic {ρ ρ₁ : ℝ → ℝ} {l : ℝ}
    (h1 : ∀ z < 0, HasDerivAt ρ (ρ₁ z) z) (h2 : ∀ z < 0, HasDerivAt ρ₁ (l * ρ₁ z) z)
    (hc : ContinuousWithinAt ρ (Iic 0) 0) (hbot : Tendsto ρ atBot (𝓝 0)) :
    (∀ z ≤ 0, ρ z = ρ 0 * Real.exp (l * z)) ∧ (ρ 0 ≠ 0 → 0 < l) := by
  -- `ρ₁ - l ρ` is constant on `(-∞, 0)`
  have hw : ∀ z < 0, HasDerivAt (fun y => ρ₁ y - l * ρ y) 0 z := by
    intro z hz
    have := (h2 z hz).fun_sub ((h1 z hz).const_mul l)
    simpa using this
  obtain ⟨κ, hκ⟩ := (isOpen_Iio : IsOpen (Iio (0 : ℝ))).exists_is_const_of_deriv_eq_zero
    isPreconnected_Iio (fun z hz => (hw z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hw z hz).deriv)
  -- `ρ₁ → κ` at `-∞`, hence `κ = 0`
  have hρ₁ : Tendsto ρ₁ atBot (𝓝 κ) := by
    have h : Tendsto (fun y => (ρ₁ y - l * ρ y) + l * ρ y) atBot (𝓝 (κ + l * 0)) := by
      refine Tendsto.add ?_ (hbot.const_mul l)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot 0] with y hy
      exact (hκ y hy).symm
    simpa using h
  have hκ0 : κ = 0 := tendsto_deriv_eq_zero h1 hbot hρ₁
  -- `ρ exp (-l z)` is constant on `(-∞, 0)`
  have hg : ∀ z < 0, HasDerivAt (fun y => ρ y * Real.exp (-l * y)) 0 z := by
    intro z hz
    have he : HasDerivAt (fun y => Real.exp (-l * y)) (Real.exp (-l * z) * -l) z :=
      ((hasDerivAt_id z).const_mul (-l)).exp.congr_deriv (by simp)
    have := (h1 z hz).mul he
    convert this using 1
    have hk := hκ z hz
    rw [hκ0] at hk
    have : ρ₁ z = l * ρ z := by linarith
    rw [this]; ring
  obtain ⟨G, hG⟩ := (isOpen_Iio : IsOpen (Iio (0 : ℝ))).exists_is_const_of_deriv_eq_zero
    isPreconnected_Iio (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hg z hz).deriv)
  have hform : ∀ z < 0, ρ z = G * Real.exp (l * z) := by
    intro z hz
    have h := hG z hz
    have hpos : 0 < Real.exp (-l * z) := Real.exp_pos _
    have hmul : Real.exp (-l * z) * Real.exp (l * z) = 1 := by
      rw [← Real.exp_add]; simp
    calc ρ z = ρ z * Real.exp (-l * z) * Real.exp (l * z) := by
            rw [mul_assoc, hmul, mul_one]
      _ = G * Real.exp (l * z) := by rw [h]
  -- `G = ρ 0` by continuity from the left
  have hG0 : ρ 0 = G := by
    have hlim : Tendsto ρ (𝓝[<] 0) (𝓝 (G * Real.exp (l * 0))) := by
      have : Tendsto (fun z => G * Real.exp (l * z)) (𝓝[<] 0) (𝓝 (G * Real.exp (l * 0))) :=
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).tendsto 0).mono_left nhdsWithin_le_nhds
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hform z hz).symm
    have hlim' : Tendsto ρ (𝓝[<] 0) (𝓝 (ρ 0)) :=
      (hc.mono Iio_subset_Iic_self).tendsto
    have := tendsto_nhds_unique hlim' hlim
    simpa using this
  refine ⟨fun z hz => ?_, fun h0 => ?_⟩
  · rcases hz.lt_or_eq with hz | rfl
    · rw [hform z hz, hG0]
    · simp
  · by_contra hl
    push Not at hl
    -- `|ρ z| ≥ |ρ 0|` for `z < 0`, contradicting `ρ → 0`
    have hev := hbot.eventually (Metric.ball_mem_nhds (0 : ℝ) (abs_pos.2 h0))
    obtain ⟨z, hz⟩ := (hev.and (eventually_lt_atBot 0)).exists
    have hz' := hz.1
    rw [dist_zero_right, Real.norm_eq_abs, hform z hz.2, ← hG0, abs_mul,
      Real.abs_exp] at hz'
    have : 1 ≤ Real.exp (l * z) := Real.one_le_exp (by nlinarith [hz.2])
    have h0' : 0 < |ρ 0| := abs_pos.2 h0
    nlinarith

/-- **Right half-line.** If `ρ'' = l ρ'` on `(0, ∞)`, `ρ` is continuous from the right at `0` and
`ρ → 0` at `∞`, then `ρ z = ρ 0 * exp (l z)` for `z ≥ 0`, and `l < 0` unless `ρ 0 = 0`. -/
private theorem eq_mul_exp_Ici {ρ ρ₁ : ℝ → ℝ} {l : ℝ}
    (h1 : ∀ z, 0 < z → HasDerivAt ρ (ρ₁ z) z) (h2 : ∀ z, 0 < z → HasDerivAt ρ₁ (l * ρ₁ z) z)
    (hc : ContinuousWithinAt ρ (Ici 0) 0) (htop : Tendsto ρ atTop (𝓝 0)) :
    (∀ z, 0 ≤ z → ρ z = ρ 0 * Real.exp (l * z)) ∧ (ρ 0 ≠ 0 → l < 0) := by
  have h1' : ∀ z < 0, HasDerivAt (fun y => ρ (-y)) (-ρ₁ (-z)) z := by
    intro z hz
    have := (h1 (-z) (neg_pos.2 hz)).comp z (hasDerivAt_neg z)
    simpa [Function.comp_def] using this
  have h2' : ∀ z < 0, HasDerivAt (fun y => -ρ₁ (-y)) (-l * -ρ₁ (-z)) z := by
    intro z hz
    have := ((h2 (-z) (neg_pos.2 hz)).comp z (hasDerivAt_neg z)).neg
    have hfun : (fun y => -ρ₁ (-y)) = -ρ₁ ∘ Neg.neg := by
      funext y; simp [Function.comp_def]
    rw [hfun]
    convert this using 1
    ring
  have hc' : ContinuousWithinAt (fun y => ρ (-y)) (Iic 0) 0 := by
    have hneg : ContinuousWithinAt (fun y : ℝ => -y) (Iic 0) 0 := continuous_neg.continuousWithinAt
    have hmaps : MapsTo (fun y : ℝ => -y) (Iic 0) (Ici 0) := fun y hy => by
      simpa using neg_nonneg.2 hy
    have := ContinuousWithinAt.comp (x := (0 : ℝ)) (by simpa using hc) hneg hmaps
    simpa [Function.comp_def] using this
  have hbot' : Tendsto (fun y => ρ (-y)) atBot (𝓝 0) := htop.comp tendsto_neg_atBot_atTop
  obtain ⟨hf, hs⟩ := eq_mul_exp_Iic h1' h2' hc' hbot'
  refine ⟨fun z hz => ?_, fun h0 => ?_⟩
  · have := hf (-z) (neg_nonpos.2 hz)
    simp only [neg_neg, neg_zero] at this
    rw [this]
    ring_nf
  · have := hs (by simpa using h0)
    linarith

/-- For a nonzero slope `s` and `(ε σ)² ≤ 1`, the stiff response factor of a travelling profile is
`1 - (ε σ)²`. -/
private theorem stiff_factor {ε σ s : ℝ} (hεσ : (ε * σ) ^ 2 ≤ 1) (hs : s ≠ 0) :
    max (1 - (ε * (-σ * s) / s) ^ 2) 0 = 1 - (ε * σ) ^ 2 := by
  have : ε * (-σ * s) / s = -(ε * σ) := by field_simp
  rw [this, neg_sq]
  exact max_eq_left (by linarith)

/-- **Explicit travelling pulse for a stiff chemotactic response.** Let $D_\rho > 0$ and let
$\chi_S, \chi_N, \epsilon, \sigma$ be real with $(\epsilon\sigma)^2 \le 1$. Let
$\rho, S, N : \mathbb{R} \to \mathbb{R}$ with $S' > 0$ on $(-\infty, 0)$, $S' < 0$ on
$(0, \infty)$ and $N' > 0$, let $\rho$ be twice differentiable at every $z \ne 0$ and continuous
at $0$, and let $\rho \to 0$ at $\pm\infty$. Let
$u_S = \chi_S\big(1 - (\epsilon(-\sigma S')/S')^2\big)_+ \operatorname{sign}(S')$ and
$u_N = \chi_N\big(1 - (\epsilon(-\sigma N')/N')^2\big)_+ \operatorname{sign}(N')$, and suppose
$-\sigma\rho' = D_\rho\rho'' - (\rho u_S + \rho u_N)'$ at every $z \ne 0$. Write
$A = 1 - (\epsilon\sigma)^2$, $\lambda^- = (-\sigma + (\chi_S + \chi_N)A)/D_\rho$ and
$\lambda^+ = (-\sigma + (\chi_N - \chi_S)A)/D_\rho$. Then $\rho(z) = \rho(0)e^{\lambda^- z}$ for
$z \le 0$ and $\rho(z) = \rho(0)e^{\lambda^+ z}$ for $z \ge 0$. If $\rho(0) \ne 0$, then
$\lambda^- > 0$ and $\lambda^+ < 0$.

Source: [N. Bournaveas, A. Buguin, V. Calvez, B. Perthame, J. Saragosti and P. Silberzan,
*Mathematical description of bacterial traveling pulses* (§2.1, pp. 6–7)][bournaveas2009pulses]:
the cell equation of the travelling-wave system (2.3), the fluxes (2.1) and (2.2) under
the ansatz on the signs of $S'$ and $N'$, and the combination of two exponentials with
$\lambda^- > 0 > \lambda^+$, which are stated there for a speed $\sigma > 0$ and the conditions
(2.4) at $\pm\infty$; here $\sigma$ is any real with $(\epsilon\sigma)^2 \le 1$, only $\rho \to 0$
at $\pm\infty$ is assumed, and $\lambda^- > 0 > \lambda^+$ is derived from $\rho(0) \ne 0$. -/
theorem travelling_pulse_profile {Dρ χS χN ε σ : ℝ} (hDρ : 0 < Dρ) (hεσ : (ε * σ) ^ 2 ≤ 1)
    {ρ S N : ℝ → ℝ} (hSl : ∀ z < 0, 0 < deriv S z) (hSr : ∀ z, 0 < z → deriv S z < 0)
    (hN : ∀ z, 0 < deriv N z) (hρ : ∀ z ≠ 0, DifferentiableAt ℝ ρ z)
    (hρ' : ∀ z ≠ 0, DifferentiableAt ℝ (deriv ρ) z) (hρ0 : ContinuousAt ρ 0)
    (hbot : Tendsto ρ atBot (𝓝 0)) (htop : Tendsto ρ atTop (𝓝 0)) :
    let uS : ℝ → ℝ := fun y =>
      χS * max (1 - (ε * (-σ * deriv S y) / deriv S y) ^ 2) 0 * Real.sign (deriv S y)
    let uN : ℝ → ℝ := fun y =>
      χN * max (1 - (ε * (-σ * deriv N y) / deriv N y) ^ 2) 0 * Real.sign (deriv N y)
    (∀ z ≠ 0, -σ * deriv ρ z =
      Dρ * deriv (deriv ρ) z - deriv (fun y => ρ y * uS y + ρ y * uN y) z) →
    let A := 1 - (ε * σ) ^ 2
    let lm := (-σ + (χS + χN) * A) / Dρ
    let lp := (-σ + (χN - χS) * A) / Dρ
    (∀ z ≤ 0, ρ z = ρ 0 * Real.exp (lm * z)) ∧ (∀ z, 0 ≤ z → ρ z = ρ 0 * Real.exp (lp * z)) ∧
      (ρ 0 ≠ 0 → 0 < lm ∧ lp < 0) := by
  intro uS uN heq A lm lp
  have hNfac : ∀ y, uN y = χN * A := by
    intro y
    simp only [uN, stiff_factor hεσ (hN y).ne', Real.sign_of_pos (hN y), mul_one, A]
  -- the flux on each half-line
  have hflux : ∀ (c : ℝ) (U : Set ℝ), IsOpen U → (∀ y ∈ U, uS y + uN y = c) →
      ∀ z ∈ U, deriv (fun y => ρ y * uS y + ρ y * uN y) z = c * deriv ρ z := by
    intro c U hU hc z hz
    have hev : (fun y => ρ y * uS y + ρ y * uN y) =ᶠ[𝓝 z] fun y => c * ρ y := by
      filter_upwards [hU.mem_nhds hz] with y hy
      rw [← mul_add, hc y hy, mul_comm]
    rw [hev.deriv_eq, deriv_const_mul_field']
  have hleft : ∀ y ∈ Iio (0 : ℝ), uS y + uN y = (χS + χN) * A := by
    intro y hy
    rw [hNfac]
    simp only [uS, stiff_factor hεσ (hSl y hy).ne', Real.sign_of_pos (hSl y hy), A]
    ring
  have hright : ∀ y ∈ Ioi (0 : ℝ), uS y + uN y = (χN - χS) * A := by
    intro y hy
    rw [hNfac]
    simp only [uS, stiff_factor hεσ (hSr y hy).ne, Real.sign_of_neg (hSr y hy), A]
    ring
  have hL := eq_mul_exp_Iic (ρ₁ := deriv ρ) (l := lm)
    (fun z hz => (hρ z hz.ne).hasDerivAt)
    (fun z hz => by
      have h := heq z hz.ne
      rw [hflux _ _ isOpen_Iio hleft z hz] at h
      have hd : deriv (deriv ρ) z = lm * deriv ρ z := by
        simp only [lm]; field_simp; linarith
      rw [← hd]; exact (hρ' z hz.ne).hasDerivAt)
    hρ0.continuousWithinAt hbot
  have hR := eq_mul_exp_Ici (ρ₁ := deriv ρ) (l := lp)
    (fun z hz => (hρ z hz.ne').hasDerivAt)
    (fun z hz => by
      have h := heq z hz.ne'
      rw [hflux _ _ isOpen_Ioi hright z hz] at h
      have hd : deriv (deriv ρ) z = lp * deriv ρ z := by
        simp only [lp]; field_simp; linarith
      rw [← hd]; exact (hρ' z hz.ne').hasDerivAt)
    hρ0.continuousWithinAt htop
  exact ⟨hL.1, hR.1, fun h0 => ⟨hL.2 h0, hR.2 h0⟩⟩

/-- **Speed equation of the stiff-response pulse.** Let $D_\rho, D_S, \alpha > 0$ and let
$\beta, \rho_0, \epsilon, \sigma, \chi_S, \chi_N$ be real with $\beta \ne 0$, $\rho_0 \ne 0$ and
$(\epsilon\sigma)^2 < 1$. Write $A = 1 - (\epsilon\sigma)^2$,
$\lambda^- = (-\sigma + (\chi_S + \chi_N)A)/D_\rho$ and
$\lambda^+ = (-\sigma + (\chi_N - \chi_S)A)/D_\rho$, and suppose $\lambda^- > 0 > \lambda^+$. Let
$\rho(z) = \rho_0e^{\lambda^- z}$ for $z \le 0$ and $\rho(z) = \rho_0e^{\lambda^+ z}$ for $z > 0$,
let $K(z) = a_1e^{-a_2|z| - a_3z}$ with $a_3 = \sigma/(2D_S)$,
$a_2 = \sqrt{a_3^2 + \alpha/D_S}$ and $a_1 = 1/(2a_2D_S)$, and let
$S(z) = \int_{\mathbb{R}} K(z - y)\,\beta\rho(y)\,dy$. Then
$\int_{\mathbb{R}} \rho = \rho_0(1/\lambda^- + 1/|\lambda^+|)$, $S$ is differentiable at $0$, and
$S'(0) = 0$ if and only if
$\chi_N - \sigma/A = \chi_S\,\sigma/\sqrt{4D_S\alpha + \sigma^2}$.

Source: [N. Bournaveas, A. Buguin, V. Calvez, B. Perthame, J. Saragosti and P. Silberzan,
*Mathematical description of bacterial traveling pulses* (§2.2, pp. 7–9)][bournaveas2009pulses]:
the total mass, the chemotactic field $K * \beta\rho$ with the kernel $K$, the condition
$S'(0) = 0$, and equations (2.5) and (2.6), which are stated there for the pulse of Section 2.1
with $\sigma > 0$; here $\sigma$ is any real with $(\epsilon\sigma)^2 < 1$ and
$\lambda^- > 0 > \lambda^+$, and $\beta$ and $\rho_0$ are any nonzero reals. -/
theorem pulse_speed_equation {Dρ DS α β ε σ χS χN ρ₀ : ℝ} (hDρ : 0 < Dρ) (hDS : 0 < DS)
    (hα : 0 < α) (hβ : β ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hεσ : (ε * σ) ^ 2 < 1)
    (hm : 0 < (-σ + (χS + χN) * (1 - (ε * σ) ^ 2)) / Dρ)
    (hp : (-σ + (χN - χS) * (1 - (ε * σ) ^ 2)) / Dρ < 0) :
    let A := 1 - (ε * σ) ^ 2
    let lm := (-σ + (χS + χN) * A) / Dρ
    let lp := (-σ + (χN - χS) * A) / Dρ
    let ρ : ℝ → ℝ := fun z => if z ≤ 0 then ρ₀ * Real.exp (lm * z) else ρ₀ * Real.exp (lp * z)
    let a₃ := σ / (2 * DS)
    let a₂ := √(a₃ ^ 2 + α / DS)
    let a₁ := 1 / (2 * a₂ * DS)
    let K : ℝ → ℝ := fun z => a₁ * Real.exp (-a₂ * |z| - a₃ * z)
    let S : ℝ → ℝ := fun z => ∫ y, K (z - y) * (β * ρ y)
    (∫ z, ρ z) = ρ₀ * (1 / lm + 1 / |lp|) ∧ DifferentiableAt ℝ S 0 ∧
      (deriv S 0 = 0 ↔ χN - σ / A = χS * σ / √(4 * DS * α + σ ^ 2)) := by
  intro A lm lp ρ a₃ a₂ a₁ K S
  have hA : 0 < A := by simp only [A]; linarith
  have hlm : 0 < lm := hm
  have hlp : lp < 0 := hp
  have hαDS : 0 < α / DS := div_pos hα hDS
  have ha₂sq : a₂ ^ 2 = a₃ ^ 2 + α / DS := Real.sq_sqrt (by positivity)
  have ha₂pos : 0 < a₂ := Real.sqrt_pos.2 (by positivity)
  have ha₃ : |a₃| < a₂ := abs_lt_of_sq_lt_sq (by rw [ha₂sq]; linarith) ha₂pos.le
  set c₁ := a₂ + a₃ with hc₁def
  set c₂ := a₂ - a₃ with hc₂def
  have hc₁ : 0 < c₁ := by have := (abs_lt.1 ha₃).1; linarith
  have hc₂ : 0 < c₂ := by have := (abs_lt.1 ha₃).2; linarith
  -- the profile
  have hρl : ∀ y ≤ 0, ρ y = ρ₀ * Real.exp (lm * y) := fun y hy => by simp [ρ, hy]
  have hρr : ∀ y, 0 < y → ρ y = ρ₀ * Real.exp (lp * y) := fun y hy => by
    simp [ρ, not_le.2 hy]
  have hρcont : Continuous ρ := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro x hx
    simp [hx]
  -- the two halves of the convolution
  set f : ℝ → ℝ := fun y => Real.exp (c₁ * y) * ρ y with hfdef
  set g : ℝ → ℝ := fun y => Real.exp (-c₂ * y) * ρ y with hgdef
  have hfcont : Continuous f := by fun_prop
  have hgcont : Continuous g := by fun_prop
  have hfl : EqOn f (fun y => ρ₀ * Real.exp ((c₁ + lm) * y)) (Iic 0) := by
    intro y hy
    simp only [f, hρl y hy]
    rw [show (c₁ + lm) * y = c₁ * y + lm * y by ring, Real.exp_add]; ring
  have hgr : EqOn g (fun y => ρ₀ * Real.exp ((lp - c₂) * y)) (Ioi 0) := by
    intro y hy
    simp only [g, hρr y hy]
    rw [show (lp - c₂) * y = -c₂ * y + lp * y by ring, Real.exp_add]; ring
  have hf_Iic0 : IntegrableOn f (Iic 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic (add_pos hc₁ hlm) 0).const_mul ρ₀)
      hfl.symm measurableSet_Iic
  have hg_Ioi0 : IntegrableOn g (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (by linarith : lp - c₂ < 0) 0).const_mul ρ₀) hgr.symm
      measurableSet_Ioi
  have hf_Iic : ∀ z, IntegrableOn f (Iic z) := by
    intro z
    refine (hf_Iic0.union (hfcont.integrableOn_Icc (a := 0) (b := |z|))).mono_set ?_
    intro y hy
    rcases le_or_gt y 0 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.le, le_trans hy (le_abs_self z)⟩
  have hg_Ioi : ∀ z, IntegrableOn g (Ioi z) := by
    intro z
    refine ((hgcont.integrableOn_Icc (a := -|z|) (b := 0)).union hg_Ioi0).mono_set ?_
    intro y hy
    rcases le_or_gt y 0 with h | h
    · exact Or.inl ⟨le_trans (neg_abs_le z) (le_of_lt hy), h⟩
    · exact Or.inr h
  have hsplit : ∀ z, S z = a₁ * β * (Real.exp (-c₁ * z) * (∫ y in Iic z, f y) +
      Real.exp (c₂ * z) * ∫ y in Ioi z, g y) := by
    intro z
    have hL : EqOn (fun y => K (z - y) * (β * ρ y))
        (fun y => a₁ * β * Real.exp (-c₁ * z) * f y) (Iic z) := by
      intro y hy
      have hzy : |z - y| = z - y := abs_of_nonneg (by linarith [show y ≤ z from hy])
      simp only [K, f, hzy]
      rw [show -a₂ * (z - y) - a₃ * (z - y) = -c₁ * z + c₁ * y by ring, Real.exp_add]; ring
    have hR : EqOn (fun y => K (z - y) * (β * ρ y))
        (fun y => a₁ * β * Real.exp (c₂ * z) * g y) (Ioi z) := by
      intro y hy
      have hzy : |z - y| = y - z := by
        rw [abs_sub_comm]; exact abs_of_pos (by linarith [show z < y from hy])
      simp only [K, g, hzy]
      rw [show -a₂ * (y - z) - a₃ * (z - y) = c₂ * z + -c₂ * y by ring, Real.exp_add]; ring
    have hIL : IntegrableOn (fun y => K (z - y) * (β * ρ y)) (Iic z) :=
      IntegrableOn.congr_fun ((hf_Iic z).const_mul (a₁ * β * Real.exp (-c₁ * z))) hL.symm
        measurableSet_Iic
    have hIR : IntegrableOn (fun y => K (z - y) * (β * ρ y)) (Ioi z) :=
      IntegrableOn.congr_fun ((hg_Ioi z).const_mul (a₁ * β * Real.exp (c₂ * z))) hR.symm
        measurableSet_Ioi
    change ∫ y, K (z - y) * (β * ρ y) = _
    rw [← intervalIntegral.integral_Iic_add_Ioi hIL hIR, setIntegral_congr_fun measurableSet_Iic hL,
      setIntegral_congr_fun measurableSet_Ioi hR, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    ring
  set F0 := ∫ y in Iic 0, f y with hF0def
  set G0 := ∫ y in Ioi 0, g y with hG0def
  have hF : ∀ z, ∫ y in Iic z, f y = F0 + ∫ y in (0 : ℝ)..z, f y := by
    intro z
    have := intervalIntegral.integral_Iic_sub_Iic (hf_Iic 0) (hf_Iic z)
    linarith
  have hG : ∀ z, ∫ y in Ioi z, g y = G0 - ∫ y in (0 : ℝ)..z, g y := by
    intro z
    have := intervalIntegral.integral_Ioi_sub_Ioi' (hg_Ioi 0) (hg_Ioi z)
    linarith
  have hIf : HasDerivAt (fun z => ∫ y in (0 : ℝ)..z, f y) (f 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hfcont.intervalIntegrable _ _)
      (hfcont.stronglyMeasurableAtFilter _ _) hfcont.continuousAt
  have hIg : HasDerivAt (fun z => ∫ y in (0 : ℝ)..z, g y) (g 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hgcont.intervalIntegrable _ _)
      (hgcont.stronglyMeasurableAtFilter _ _) hgcont.continuousAt
  have hf0 : f 0 = ρ₀ := by simp [f, hρl 0 le_rfl]
  have hg0 : g 0 = ρ₀ := by simp [g, hρl 0 le_rfl]
  have hSeq : S = fun z => a₁ * β * (Real.exp (-c₁ * z) * (F0 + ∫ y in (0 : ℝ)..z, f y) +
      Real.exp (c₂ * z) * (G0 - ∫ y in (0 : ℝ)..z, g y)) := by
    funext z
    rw [hsplit z, hF z, hG z]
  have hderiv : HasDerivAt S (a₁ * β * (-c₁ * F0 + c₂ * G0)) 0 := by
    rw [hSeq]
    have e1 : HasDerivAt (fun z => Real.exp (-c₁ * z)) (Real.exp (-c₁ * 0) * (-c₁)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (-c₁)).exp.congr_deriv (by simp)
    have e2 : HasDerivAt (fun z => Real.exp (c₂ * z)) (Real.exp (c₂ * 0) * c₂) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul c₂).exp.congr_deriv (by simp)
    have := ((e1.mul (hIf.const_add F0)).add (e2.mul (hIg.const_sub G0))).const_mul (a₁ * β)
    convert this using 1
    simp only [hf0, hg0, intervalIntegral.integral_same, mul_zero, Real.exp_zero]
    ring
  have hF0 : F0 = ρ₀ / (c₁ + lm) := by
    rw [hF0def, setIntegral_congr_fun measurableSet_Iic hfl, MeasureTheory.integral_const_mul,
      integral_exp_mul_Iic (add_pos hc₁ hlm)]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  have hG0 : G0 = ρ₀ / (c₂ - lp) := by
    rw [hG0def, setIntegral_congr_fun measurableSet_Ioi hgr, MeasureTheory.integral_const_mul,
      integral_exp_mul_Ioi (by linarith : lp - c₂ < 0)]
    have : c₂ - lp ≠ 0 := by linarith
    have : lp - c₂ ≠ 0 := by linarith
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring
  -- the total mass
  have hmass : ∫ z, ρ z = ρ₀ * (1 / lm + 1 / |lp|) := by
    have hIl : IntegrableOn ρ (Iic 0) :=
      IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hlm 0).const_mul ρ₀)
        (fun y hy => (hρl y hy).symm) measurableSet_Iic
    have hIr : IntegrableOn ρ (Ioi 0) :=
      IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi hlp 0).const_mul ρ₀)
        (fun y hy => (hρr y hy).symm) measurableSet_Ioi
    rw [← intervalIntegral.integral_Iic_add_Ioi hIl hIr,
      setIntegral_congr_fun measurableSet_Iic (fun y hy => hρl y hy),
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => hρr y hy),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_exp_mul_Iic hlm, integral_exp_mul_Ioi hlp, abs_of_neg hlp]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  -- the speed equation
  have hsqrt : √(4 * DS * α + σ ^ 2) = 2 * DS * a₂ := by
    have h : (2 * DS * a₂) ^ 2 = 4 * DS * α + σ ^ 2 := by
      rw [mul_pow, ha₂sq]
      simp only [a₃]
      field_simp
      ring
    rw [← h]
    exact Real.sqrt_sq (by positivity)
  have hDρ' : Dρ ≠ 0 := hDρ.ne'
  have hA' : A ≠ 0 := hA.ne'
  have ha₂' : a₂ ≠ 0 := ha₂pos.ne'
  have hDS' : DS ≠ 0 := hDS.ne'
  have hkey : c₂ * lm + c₁ * lp =
      2 * a₂ * A / Dρ * (χN - σ / A - χS * σ / √(4 * DS * α + σ ^ 2)) := by
    rw [hsqrt]
    simp only [c₁, c₂, lm, lp, a₃]
    field_simp
    ring
  have hden1 : c₁ + lm ≠ 0 := by linarith
  have hden2 : c₂ - lp ≠ 0 := by linarith
  have hD : deriv S 0 = a₁ * β * ρ₀ / ((c₁ + lm) * (c₂ - lp)) * (c₂ * lm + c₁ * lp) := by
    rw [hderiv.deriv, hF0, hG0]
    field_simp
    ring
  refine ⟨hmass, hderiv.differentiableAt, ?_⟩
  rw [hD, hkey]
  have ha₁ : a₁ ≠ 0 := by simp only [a₁]; positivity
  have hcoef1 : a₁ * β * ρ₀ / ((c₁ + lm) * (c₂ - lp)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero ha₁ hβ) hρ₀) (mul_ne_zero hden1 hden2)
  have hcoef2 : 2 * a₂ * A / Dρ ≠ 0 := by positivity
  constructor
  · intro h
    have h1 := (mul_eq_zero.1 h).resolve_left hcoef1
    have h2 := (mul_eq_zero.1 h1).resolve_left hcoef2
    linarith
  · intro h
    have h1 : χN - σ / A - χS * σ / √(4 * DS * α + σ ^ 2) = 0 := by linarith
    rw [h1]
    ring

/-- **Unique speed of the stiff-response pulse.** Let $\chi_N > 0$, $\chi_S \ge 0$,
$\epsilon > 0$ and $D_S\alpha > 0$ be real. Then there is exactly one
$\sigma \in (0, \epsilon^{-1})$ with
$\chi_N - \sigma/(1 - (\epsilon\sigma)^2) = \chi_S\,\sigma/\sqrt{4D_S\alpha + \sigma^2}$.

Source: [N. Bournaveas, A. Buguin, V. Calvez, B. Perthame, J. Saragosti and P. Silberzan,
*Mathematical description of bacterial traveling pulses* (§2.2, p. 9)][bournaveas2009pulses]:
equation (2.6) and the unique possible travelling speed in $(0, \epsilon^{-1})$, which are
stated there for the travelling pulses of Section 2.1; here the hypotheses $\chi_N > 0$,
$\chi_S \ge 0$, $\epsilon > 0$ and $D_S\alpha > 0$ are made explicit. -/
theorem existsUnique_pulse_speed {χS χN ε DS α : ℝ} (hχN : 0 < χN) (hχS : 0 ≤ χS) (hε : 0 < ε)
    (hDSα : 0 < DS * α) :
    ∃! σ, σ ∈ Ioo 0 ε⁻¹ ∧ χN - σ / (1 - (ε * σ) ^ 2) = χS * σ / √(4 * DS * α + σ ^ 2) := by
  set f : ℝ → ℝ := fun σ => χN - σ / (1 - (ε * σ) ^ 2) - χS * σ / √(4 * DS * α + σ ^ 2) with hf
  have hc : ∀ σ, 0 < 4 * DS * α + σ ^ 2 := fun σ => by nlinarith [sq_nonneg σ]
  have hεinv : 0 < ε⁻¹ := inv_pos.2 hε
  have hden : ∀ σ ∈ Ioo (0 : ℝ) ε⁻¹, 0 < 1 - (ε * σ) ^ 2 := by
    intro σ hσ
    have h1 : 0 < ε * σ := mul_pos hε hσ.1
    have h2 : ε * σ < 1 := by
      have := mul_lt_mul_of_pos_left hσ.2 hε
      rwa [mul_inv_cancel₀ hε.ne'] at this
    nlinarith
  -- continuity on the interval
  have hcont : ContinuousOn f (Ioo 0 ε⁻¹) := by
    intro σ hσ
    have h1 : ContinuousAt (fun σ : ℝ => σ / (1 - (ε * σ) ^ 2)) σ :=
      continuousAt_id.div (by fun_prop) (hden σ hσ).ne'
    have h2 : ContinuousAt (fun σ : ℝ => χS * σ / √(4 * DS * α + σ ^ 2)) σ :=
      (continuousAt_const.mul continuousAt_id).div (by fun_prop)
        (Real.sqrt_pos.2 (hc σ)).ne'
    exact ((continuousAt_const.sub h1).sub h2).continuousWithinAt
  -- strictly decreasing on the interval
  have hanti : StrictAntiOn f (Ioo 0 ε⁻¹) := by
    intro s hs t ht hst
    have hds := hden s hs
    have hdt := hden t ht
    have h1 : s / (1 - (ε * s) ^ 2) < t / (1 - (ε * t) ^ 2) := by
      rw [div_lt_div_iff₀ hds hdt]
      have hst' : 0 < t - s := by linarith
      nlinarith [mul_pos hs.1 ht.1, mul_pos (mul_pos hs.1 ht.1) (mul_pos hε hε)]
    have h2 : s / √(4 * DS * α + s ^ 2) ≤ t / √(4 * DS * α + t ^ 2) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 (hc s)) (Real.sqrt_pos.2 (hc t))]
      have e1 : s * √(4 * DS * α + t ^ 2) = √(s ^ 2 * (4 * DS * α + t ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1.le]
      have e2 : t * √(4 * DS * α + s ^ 2) = √(t ^ 2 * (4 * DS * α + s ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1.le]
      rw [e1, e2]
      apply Real.sqrt_le_sqrt
      have hkey : t ^ 2 * (4 * DS * α + s ^ 2) - s ^ 2 * (4 * DS * α + t ^ 2) =
          4 * (DS * α) * ((t - s) * (t + s)) := by ring
      have hnn : 0 ≤ 4 * (DS * α) * ((t - s) * (t + s)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith [hs.1, ht.1]))
      linarith
    have h3 : χS * s / √(4 * DS * α + s ^ 2) ≤ χS * t / √(4 * DS * α + t ^ 2) := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h2 hχS
    simp only [hf]
    linarith
  -- a point where `f > 0`
  have hf0 : ContinuousAt f 0 := by
    have h1 : ContinuousAt (fun σ : ℝ => σ / (1 - (ε * σ) ^ 2)) 0 :=
      continuousAt_id.div (by fun_prop) (by simp)
    have h2 : ContinuousAt (fun σ : ℝ => χS * σ / √(4 * DS * α + σ ^ 2)) 0 :=
      (continuousAt_const.mul continuousAt_id).div (by fun_prop)
        (Real.sqrt_pos.2 (hc 0)).ne'
    exact (continuousAt_const.sub h1).sub h2
  have hfz : f 0 = χN := by simp [hf]
  -- a point where `f < 0`
  have hblow : Tendsto (fun σ => σ * (1 - (ε * σ) ^ 2)⁻¹) (𝓝[<] ε⁻¹) atTop := by
    have hden' : Tendsto (fun σ : ℝ => 1 - (ε * σ) ^ 2) (𝓝[<] ε⁻¹) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : (1 : ℝ) - (ε * ε⁻¹) ^ 2 = 0 := by rw [mul_inv_cancel₀ hε.ne']; norm_num
        rw [← this]
        exact ((by fun_prop : Continuous fun σ : ℝ => 1 - (ε * σ) ^ 2).tendsto _).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hεinv] with σ hσ
        exact hden σ hσ
    exact Tendsto.pos_mul_atTop hεinv (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      (tendsto_inv_nhdsGT_zero.comp hden')
  obtain ⟨b, hb⟩ := ((hblow.eventually (eventually_gt_atTop χN)).and
    (Ioo_mem_nhdsLT hεinv)).exists
  have hfb : f b < 0 := by
    have hbpos := hb.2.1
    have h3 : 0 ≤ χS * b / √(4 * DS * α + b ^ 2) :=
      div_nonneg (mul_nonneg hχS hbpos.le) (Real.sqrt_nonneg _)
    have h4 : χN < b / (1 - (ε * b) ^ 2) := by simpa [div_eq_mul_inv] using hb.1
    simp only [hf]
    linarith
  have hev0 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < f σ ∧ σ < b := by
    have h1 : ∀ᶠ σ in 𝓝 (0 : ℝ), 0 < f σ :=
      hf0.eventually (lt_mem_nhds (by rw [hfz]; exact hχN))
    have h2 : ∀ᶠ σ in 𝓝 (0 : ℝ), σ < b := gt_mem_nhds hb.2.1
    exact nhdsWithin_le_nhds (h1.and h2)
  obtain ⟨a, ha⟩ := (hev0.and self_mem_nhdsWithin).exists
  have hab : a < b := ha.1.2
  have hIcc : Icc a b ⊆ Ioo 0 ε⁻¹ := fun x hx => ⟨lt_of_lt_of_le ha.2 hx.1,
    lt_of_le_of_lt hx.2 hb.2.2⟩
  obtain ⟨c, hcI, hfc⟩ := intermediate_value_Icc' hab.le (hcont.mono hIcc)
    ⟨hfb.le, ha.1.1.le⟩
  refine ⟨c, ⟨hIcc hcI, ?_⟩, ?_⟩
  · have : f c = 0 := hfc
    simp only [hf] at this
    linarith
  · rintro σ ⟨hσ, hσeq⟩
    have hfσ : f σ = 0 := by simp only [hf]; linarith
    have hfc' : f c = 0 := hfc
    exact hanti.injOn hσ (hIcc hcI) (hfσ.trans hfc'.symm)

/-- **Cluster profile for a stiff chemotactic response.** Let $D_\rho > 0$ and $\chi_S$ be real,
and let $\rho, S : \mathbb{R} \to \mathbb{R}$, where $S$ has a derivative $S'(x)$ with
$\operatorname{sign} S'(x) = -\operatorname{sign} x$ at every $x$. Let $\rho$ be twice
differentiable at every $x \ne 0$ and continuous at $0$, let $\rho \to 0$ at $\pm\infty$, and
suppose $D_\rho\rho'' - (\rho u_S)' = 0$ at every $x \ne 0$, where
$u_S = \chi_S\operatorname{sign}(S')$. Then $\rho(x) = \rho(0)e^{-\chi_S|x|/D_\rho}$ for every
$x$.

Source: [N. Bournaveas, A. Buguin, V. Calvez, B. Perthame, J. Saragosti and P. Silberzan,
*Mathematical description of bacterial traveling pulses* (§2.3, p. 10)][bournaveas2009pulses]:
the stationary solutions of (2.3) without nutrient for a stiff response, system (2.7),
which are stated there under the assumption $\operatorname{sign}(S'(x)) = -\operatorname{sign}(x)$;
here $S$ has a derivative at every $x$, the stationary equation is taken before integration,
with $\rho \to 0$ at $\pm\infty$, and $\chi_S$ is any real. -/
theorem cluster_profile {Dρ χS : ℝ} (hDρ : 0 < Dρ) {ρ S : ℝ → ℝ}
    (hS : ∀ x, ∃ d, HasDerivAt S d x ∧ Real.sign d = -Real.sign x)
    (hρ : ∀ x ≠ 0, DifferentiableAt ℝ ρ x)
    (hρ' : ∀ x ≠ 0, DifferentiableAt ℝ (deriv ρ) x) (hρ0 : ContinuousAt ρ 0)
    (hbot : Tendsto ρ atBot (𝓝 0)) (htop : Tendsto ρ atTop (𝓝 0))
    (heq : ∀ x ≠ 0,
      Dρ * deriv (deriv ρ) x - deriv (fun y => ρ y * (χS * Real.sign (deriv S y))) x = 0) :
    ∀ x, ρ x = ρ 0 * Real.exp (-(χS / Dρ) * |x|) := by
  have hS' : ∀ x, Real.sign (deriv S x) = -Real.sign x := fun x => by
    obtain ⟨d, hd, hsd⟩ := hS x
    rw [hd.deriv, hsd]
  have hflux : ∀ (c : ℝ) (U : Set ℝ), IsOpen U → (∀ y ∈ U, χS * Real.sign (deriv S y) = c) →
      ∀ z ∈ U, deriv (fun y => ρ y * (χS * Real.sign (deriv S y))) z = c * deriv ρ z := by
    intro c U hU hc z hz
    have hev : (fun y => ρ y * (χS * Real.sign (deriv S y))) =ᶠ[𝓝 z] fun y => c * ρ y := by
      filter_upwards [hU.mem_nhds hz] with y hy
      rw [hc y hy, mul_comm]
    rw [hev.deriv_eq, deriv_const_mul_field']
  have hleft : ∀ y ∈ Iio (0 : ℝ), χS * Real.sign (deriv S y) = χS := by
    intro y hy
    rw [hS' y, Real.sign_of_neg hy]; ring
  have hright : ∀ y ∈ Ioi (0 : ℝ), χS * Real.sign (deriv S y) = -χS := by
    intro y hy
    rw [hS' y, Real.sign_of_pos hy]; ring
  have hL := eq_mul_exp_Iic (ρ₁ := deriv ρ) (l := χS / Dρ)
    (fun z hz => (hρ z hz.ne).hasDerivAt)
    (fun z hz => by
      have h := heq z hz.ne
      rw [hflux _ _ isOpen_Iio hleft z hz] at h
      have hd : deriv (deriv ρ) z = χS / Dρ * deriv ρ z := by
        field_simp; linarith
      rw [← hd]; exact (hρ' z hz.ne).hasDerivAt)
    hρ0.continuousWithinAt hbot
  have hR := eq_mul_exp_Ici (ρ₁ := deriv ρ) (l := -(χS / Dρ))
    (fun z hz => (hρ z hz.ne').hasDerivAt)
    (fun z hz => by
      have h := heq z hz.ne'
      rw [hflux _ _ isOpen_Ioi hright z hz] at h
      have hd : deriv (deriv ρ) z = -(χS / Dρ) * deriv ρ z := by
        field_simp; linarith
      rw [← hd]; exact (hρ' z hz.ne').hasDerivAt)
    hρ0.continuousWithinAt htop
  intro x
  rcases le_total x 0 with hx | hx
  · rw [hL.1 x hx, abs_of_nonpos hx]; ring_nf
  · rw [hR.1 x hx, abs_of_nonneg hx]

end Domains.Biology.PatternFormation.StiffChemotacticPulse
