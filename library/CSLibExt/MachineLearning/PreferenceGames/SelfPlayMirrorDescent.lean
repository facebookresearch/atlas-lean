/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.RegularizedNash
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.PinskerPMF
import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric convergence of self-play mirror descent in the regularized preference game

Let `Y` be a finite set of responses, `P` a preference with `P y y' + P y' y = 1` and
`|P y y' - 1/2| ≤ D/2` (`D = 1` for probabilities), `μ` a reference policy charging every response
and `α > 0`. Self-play mirror descent with step `η` replaces a policy `π` by
`π⁺(y) ∝ μ(y)^(α η) π(y)^(1 - α η) exp (η 𝒫(y ≻ π))`, where `𝒫(y ≻ π) = ∑ y', π(y') P(y, y')`.

* `klDiv_self_play_mirror_descent_le`: if `0 ≤ η` and `η (D² + 4 α²) ≤ 4 α`, every step multiplies
  the Kullback–Leibler divergence `KL(π* ‖ π)` from the equilibrium `π*` of the regularized
  preference game by at most `1 - α η`. For `η > 0` the decrease is geometric, at a rate that
  depends neither on the number of responses nor on `μ`; for `η = 0` the update leaves `π`
  unchanged.

## References

* [R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024][munos2024nash] (not read;
  unverified).
* [L. Shani, A. Rosenberg, A. Cassel, O. Lang, D. Calandriello, A. Zipori, H. Noga, O. Keller, B.
  Piot, I. Szpektor, A. Hassidim, Y. Matias and R. Munos, *Multi-turn Reinforcement Learning from
  Preference Human Feedback*, arXiv:2405.14655, version of 2 December 2024 (Section 4, Theorem
  4.2)][shani2024multiturn] (read: Section 4 and the proof of Theorem 4.2 in the appendix).
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame

open MeasureTheory InformationTheory
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

variable {Y : Type*} [Fintype Y]

-- With `|P y y' - 1 / 2| ≤ D / 2`, the bilinear form of `P` is at most `D / 2` times the product
-- of the `ℓ¹` norms when the second vector sums to `0`.
private lemma abs_bilinear_le {P : Y → Y → ℝ} {D : ℝ} (hD : ∀ y y', |P y y' - 1 / 2| ≤ D / 2)
    (u v : Y → ℝ) (hv : ∑ y, v y = 0) :
    |∑ y, ∑ y', u y * v y' * P y y'| ≤ D / 2 * ((∑ y, |u y|) * ∑ y, |v y|) := by
  have hw : ∀ y, |∑ y', v y' * P y y'| ≤ (∑ y', |v y'|) * (D / 2) := by
    intro y
    have e : ∑ y', v y' * P y y' = ∑ y', v y' * (P y y' - 1 / 2) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv, zero_mul, sub_zero]
    rw [e, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y' _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD y y') (abs_nonneg _)
  calc |∑ y, ∑ y', u y * v y' * P y y'| = |∑ y, u y * ∑ y', v y' * P y y'| := by
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y' _ => by ring
    _ ≤ ∑ y, |u y * ∑ y', v y' * P y y'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |u y| * ((∑ y', |v y'|) * (D / 2)) := Finset.sum_le_sum fun y _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hw y) (abs_nonneg _)
    _ = D / 2 * ((∑ y, |u y|) * ∑ y, |v y|) := by rw [← Finset.sum_mul]; ring

-- If `X² ≤ D² a b` with `a, b ≥ 0`, then `η X ≤ α η a + (1 - α η) b` when
-- `η (D² + 4 α²) ≤ 4 α`.
private lemma absorb {α η a b X D : ℝ} (hα : 0 < α) (hη : 0 ≤ η)
    (hηα : η * (D ^ 2 + 4 * α ^ 2) ≤ 4 * α) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hX2 : X ^ 2 ≤ D ^ 2 * (a * b)) :
    η * X ≤ α * η * a + (1 - α * η) * b := by
  have hc0 : 0 ≤ α * a + D ^ 2 * b / (4 * α) := by positivity
  have e : (α * a + D ^ 2 * b / (4 * α)) ^ 2 =
      (α * a - D ^ 2 * b / (4 * α)) ^ 2 + D ^ 2 * (a * b) := by
    field_simp
    ring
  have hsq : X ^ 2 ≤ (α * a + D ^ 2 * b / (4 * α)) ^ 2 := by
    rw [e]
    exact hX2.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hc : X ≤ α * a + D ^ 2 * b / (4 * α) := (abs_le_of_sq_le_sq' hsq hc0).2
  have h4 : η * (D ^ 2 * b) / (4 * α) ≤ (1 - α * η) * b := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hb0 (sub_nonneg.2 hηα)]
  have h5 := mul_le_mul_of_nonneg_left hc hη
  have e5 : η * (α * a + D ^ 2 * b / (4 * α)) = α * η * a + η * (D ^ 2 * b) / (4 * α) := by ring
  linarith

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- The real Kullback–Leibler divergence against a positive law, as entropy minus cross term.
private lemma klDiv_eq_sub (σ q : PMF Y) (hq : ∀ y, 0 < (q y).toReal) :
    (klDiv σ.toMeasure q.toMeasure).toReal =
      ∑ y, (σ y).toReal * Real.log (σ y).toReal -
        ∑ y, (σ y).toReal * Real.log (q y).toReal := by
  rw [toReal_klDiv_toMeasure fun y h => absurd (by simp [h]) (hq y).ne', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := σ y)) with h0 | hpos
  · rw [← h0]
    simp
  · rw [Real.log_div hpos.ne' (hq y).ne', mul_sub]

-- Pinsker's inequality in the real numbers, against a positive law.
private lemma sq_sum_abs_sub_le (p q : PMF Y) (hq : ∀ y, 0 < (q y).toReal) :
    (∑ y, |(p y).toReal - (q y).toReal|) ^ 2 ≤
      2 * (klDiv p.toMeasure q.toMeasure).toReal := by
  have hfin : klDiv p.toMeasure q.toMeasure ≠ ⊤ :=
    klDiv_ne_top (toMeasure_absolutelyContinuous fun y h => absurd (by simp [h]) (hq y).ne')
      Integrable.of_finite
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) (pinsker_pmf p q)
  rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

-- One step of self-play mirror descent from a positive policy.
private lemma one_step {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {D : ℝ} (hD : ∀ y y', |P y y' - 1 / 2| ≤ D / 2) {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {α η : ℝ}
    (hα : 0 < α) (hη : 0 ≤ η) (hηα : η * (D ^ 2 + 4 * α ^ 2) ≤ 4 * α) {πstar : PMF Y}
    (hstar : bestResponse P μ α πstar = πstar) (π π' : PMF Y) (hπ : ∀ y, 0 < (π y).toReal)
    (hstep : ∀ y, (π' y).toReal = (μ y).toReal ^ (α * η) * (π y).toReal ^ (1 - α * η) *
      Real.exp (η * preferenceAgainst P π y) / ∑ y', (μ y').toReal ^ (α * η) *
        (π y').toReal ^ (1 - α * η) * Real.exp (η * preferenceAgainst P π y')) :
    (∀ y, 0 < (π' y).toReal) ∧
      (klDiv πstar.toMeasure π'.toMeasure).toReal ≤
        (1 - α * η) * (klDiv πstar.toMeasure π.toMeasure).toReal := by
  set w : Y → ℝ := fun y => (μ y).toReal ^ (α * η) * (π y).toReal ^ (1 - α * η) *
    Real.exp (η * preferenceAgainst P π y) with hw
  set Z := ∑ y, w y with hZ
  have hμpos : ∀ y, 0 < (μ y).toReal := fun y => ENNReal.toReal_pos (hμ y) (μ.apply_ne_top y)
  have hwpos : ∀ y, 0 < w y := fun y => mul_pos (mul_pos (Real.rpow_pos_of_pos (hμpos y) _)
    (Real.rpow_pos_of_pos (hπ y) _)) (Real.exp_pos _)
  have hne : Nonempty Y := by
    obtain ⟨y, -⟩ := π.support_nonempty
    exact ⟨y⟩
  have hZpos : 0 < Z := Finset.sum_pos (fun y _ => hwpos y) Finset.univ_nonempty
  have hπ' : ∀ y, 0 < (π' y).toReal := fun y => by
    rw [hstep y]
    exact div_pos (hwpos y) hZpos
  refine ⟨hπ', ?_⟩
  -- the logarithm of the update and the cross terms against it
  have hlog : ∀ y, Real.log (π' y).toReal = α * η * Real.log (μ y).toReal +
      (1 - α * η) * Real.log (π y).toReal + η * preferenceAgainst P π y - Real.log Z := by
    intro y
    have hA := (Real.rpow_pos_of_pos (hμpos y) (α * η)).ne'
    have hB := (Real.rpow_pos_of_pos (hπ y) (1 - α * η)).ne'
    rw [hstep y, Real.log_div (hwpos y).ne' hZpos.ne', Real.log_mul (mul_ne_zero hA hB)
      (Real.exp_pos _).ne', Real.log_mul hA hB, Real.log_rpow (hμpos y), Real.log_rpow (hπ y),
      Real.log_exp]
  have hcross : ∀ σ : PMF Y, ∑ y, (σ y).toReal * Real.log (π' y).toReal =
      α * η * ∑ y, (σ y).toReal * Real.log (μ y).toReal +
        (1 - α * η) * ∑ y, (σ y).toReal * Real.log (π y).toReal +
        η * preference P σ π - Real.log Z := by
    intro σ
    have e : ∀ y, (σ y).toReal * Real.log (π' y).toReal =
        α * η * ((σ y).toReal * Real.log (μ y).toReal) +
          (1 - α * η) * ((σ y).toReal * Real.log (π y).toReal) +
          η * ((σ y).toReal * preferenceAgainst P π y) - Real.log Z * (σ y).toReal := by
      intro y
      rw [hlog]
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_toReal_eq_one, preference, mul_one]
  -- the equilibrium charges every response and beats every policy by `α` times a divergence
  have hstarpos : ∀ y, 0 < (πstar y).toReal := fun y => by
    rw [← hstar]
    exact ENNReal.toReal_pos (bestResponse_ne_zero P hμ α πstar y) (PMF.apply_ne_top _ y)
  have heq := regularizedPreference_eq_bestResponse_sub P hμ hα.ne' π' πstar
  rw [hstar, regularizedPreference_self hP μ α πstar] at heq
  have hsw := regularizedPreference_add_swap hP μ α πstar π'
  unfold regularizedPreference at heq hsw
  -- the divergences as entropies minus cross terms
  have e1 := klDiv_eq_sub πstar π' hπ'
  have e2 := klDiv_eq_sub πstar π hπ
  have e3 := klDiv_eq_sub πstar μ hμpos
  have e4 := klDiv_eq_sub π' μ hμpos
  have e5 := klDiv_eq_sub π' π hπ
  have e6 := hcross πstar
  have e7 := hcross π'
  have e9 := preference_self hP π'
  set Kp := (klDiv πstar.toMeasure π'.toMeasure).toReal
  set K := (klDiv πstar.toMeasure π.toMeasure).toReal
  set a := (klDiv π'.toMeasure πstar.toMeasure).toReal
  set b := (klDiv π'.toMeasure π.toMeasure).toReal
  set X := preference P πstar π' - preference P π' π' - preference P πstar π +
    preference P π' π with hX
  -- the exact form of one step
  have hkey : Kp = (1 - α * η) * K - (1 - α * η) * b - α * η * a + η * X := by
    rw [hX]
    linear_combination e1 - (1 - α * η) * e2 + (1 - α * η) * e5 - α * η * e3 + α * η * e4 -
      e6 + e7 + η * e9 - η * hsw + η * heq
  -- the bilinear term through Pinsker's inequality
  have hpref : ∀ σ τ : PMF Y, preference P σ τ =
      ∑ y, ∑ y', (σ y).toReal * (τ y').toReal * P y y' := fun σ τ => by
    simp only [preference, preferenceAgainst, Finset.mul_sum, mul_assoc]
  have hX' : X = ∑ y, ∑ y', ((πstar y).toReal - (π' y).toReal) *
      ((π' y').toReal - (π y').toReal) * P y y' := by
    rw [hX]
    simp only [hpref, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  have hsumv : ∑ y, ((π' y).toReal - (π y).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, sum_toReal_eq_one, sum_toReal_eq_one, sub_self]
  have hbil := abs_bilinear_le hD (fun y => (πstar y).toReal - (π' y).toReal)
    (fun y => (π' y).toReal - (π y).toReal) hsumv
  rw [← hX'] at hbil
  set U := ∑ y, |(πstar y).toReal - (π' y).toReal|
  set V := ∑ y, |(π' y).toReal - (π y).toReal|
  have hU : U ^ 2 ≤ 2 * a := by
    have hUe : U = ∑ y, |(π' y).toReal - (πstar y).toReal| :=
      Finset.sum_congr rfl fun y _ => abs_sub_comm _ _
    rw [hUe]
    exact sq_sum_abs_sub_le π' πstar hstarpos
  have hV : V ^ 2 ≤ 2 * b := sq_sum_abs_sub_le π' π hπ
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hX2 : X ^ 2 ≤ D ^ 2 * (a * b) := by
    have h1 : X ^ 2 ≤ (D / 2 * (U * V)) ^ 2 :=
      sq_le_sq' (neg_le_of_abs_le hbil) (le_of_abs_le hbil)
    have e : (D / 2 * (U * V)) ^ 2 = D ^ 2 * (U ^ 2 * V ^ 2) / 4 := by ring
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul hU hV (sq_nonneg V) (by linarith))
      (sq_nonneg D)
    rw [e] at h1
    linarith
  -- the bilinear term is absorbed by the two negative terms
  have h := absorb hα hη hηα ha0 hb0 hX2
  rw [hkey]
  linarith

/-- **Self-play mirror descent with a constant positive step converges geometrically to the
equilibrium of the regularized preference game.** Let $Y$ be a finite set of responses, with a
σ-algebra in which every singleton is measurable, and $P : Y \times Y \to \mathbb{R}$ a preference:
$P(y, y') + P(y', y) = 1$ for all responses. Let $D$ be such that $|P(y, y') - 1/2| \le D/2$ for all
responses; $D = 1$ always works for probabilities. Let $\mu$ be a reference probability mass
function on $Y$ with $\mu(y) > 0$ for every $y$, and $\alpha > 0$. For probability mass functions
$\pi$ and $\pi'$ on $Y$ write $\mathcal{P}(y \succ \pi') = \sum_{y'} \pi'(y')\, P(y, y')$, let
$\mathrm{KL}(p \,\|\, q)$ be the Kullback–Leibler divergence of the laws of $p$ and $q$, taken as a
real number, and let the regularized preference be $\mathcal{P}_\alpha(\pi \succ \pi') = \sum_y
\pi(y)\, \mathcal{P}(y \succ \pi') - \alpha\, \mathrm{KL}(\pi \,\|\, \mu) + \alpha\,
\mathrm{KL}(\pi' \,\|\, \mu)$. Let $\pi^*$ be its equilibrium: the probability mass function
proportional to $\mu(y) \exp(\mathcal{P}(y \succ \pi^*)/\alpha)$. Let $\eta \ge 0$ with
$\eta\,(D^2 + 4\alpha^2) \le 4\alpha$, and let $\pi_0, \pi_1, \dots$ be probability mass functions
with $\pi_0(y) > 0$ for every $y$, each obtained from the previous one by one step of self-play
mirror descent:
$$\pi_{t+1}(y) = \frac{\mu(y)^{\alpha\eta}\, \pi_t(y)^{1-\alpha\eta}\,
\exp(\eta\, \mathcal{P}(y \succ \pi_t))}{\sum_{y'} \mu(y')^{\alpha\eta}\, \pi_t(y')^{1-\alpha\eta}\,
\exp(\eta\, \mathcal{P}(y' \succ \pi_t))}.$$
Then $\pi_t(y) > 0$ for all $t$ and $y$, and for every $t$
$$\mathrm{KL}(\pi^* \,\|\, \pi_{t+1}) \le (1 - \alpha\eta)\, \mathrm{KL}(\pi^* \,\|\, \pi_t),
\qquad \mathrm{KL}(\pi^* \,\|\, \pi_t) \le (1 - \alpha\eta)^t\,
\mathrm{KL}(\pi^* \,\|\, \pi_0).$$
For $\eta > 0$ the convergence is geometric, at a rate that depends neither on the number of
responses nor on $\mu$; for $\eta = 0$ the policies do not change. The largest step covered,
$\eta = 4\alpha/(D^2 + 4\alpha^2)$, gives the factor $D^2/(D^2 + 4\alpha^2)$, which is
$1/(1 + 4\alpha^2)$ for $D = 1$.

Source: derived here. Background: [R. Munos et al., *Nash Learning from Human Feedback*, ICML
2024][munos2024nash] (not read; unverified), and [L. Shani, A. Rosenberg, A. Cassel, O. Lang, D.
Calandriello, A. Zipori, H. Noga, O. Keller, B. Piot, I. Szpektor, A. Hassidim, Y. Matias and R.
Munos, *Multi-turn Reinforcement Learning from Preference Human Feedback*, arXiv:2405.14655, version
of 2 December 2024 (Section 4, Theorem 4.2)][shani2024multiturn] (read: Section 4 and the proof of
Theorem 4.2 in the appendix). The latter study this update over $H$ turns with the decreasing steps
$\eta_t = 2/(\alpha(t+2))$, and their Theorem 4.2 states
$\mathrm{KL}(\pi^* \,\|\, \pi_t) \le 32 H Q^2/(\alpha^2 (t+1))$, where $Q$ bounds the regularized
action values. -/
theorem klDiv_self_play_mirror_descent_le {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {D : ℝ} (hD : ∀ y y', |P y y' - 1 / 2| ≤ D / 2) {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {α η : ℝ}
    (hα : 0 < α) (hη : 0 ≤ η) (hηα : η * (D ^ 2 + 4 * α ^ 2) ≤ 4 * α) {πstar : PMF Y}
    (hstar : bestResponse P μ α πstar = πstar) (π : ℕ → PMF Y) (hπ0 : ∀ y, π 0 y ≠ 0)
    (hstep : ∀ t y, (π (t + 1) y).toReal =
      (μ y).toReal ^ (α * η) * (π t y).toReal ^ (1 - α * η) *
        Real.exp (η * preferenceAgainst P (π t) y) / ∑ y', (μ y').toReal ^ (α * η) *
          (π t y').toReal ^ (1 - α * η) * Real.exp (η * preferenceAgainst P (π t) y')) :
    (∀ t y, 0 < π t y) ∧ ∀ t,
      (klDiv πstar.toMeasure (π (t + 1)).toMeasure).toReal ≤
          (1 - α * η) * (klDiv πstar.toMeasure (π t).toMeasure).toReal ∧
        (klDiv πstar.toMeasure (π t).toMeasure).toReal ≤
          (1 - α * η) ^ t * (klDiv πstar.toMeasure (π 0).toMeasure).toReal := by
  have hpos : ∀ t y, 0 < (π t y).toReal := by
    intro t
    induction t with
    | zero => exact fun y => ENNReal.toReal_pos (hπ0 y) ((π 0).apply_ne_top y)
    | succ t ih => exact (one_step hP hD hμ hα hη hηα hstar (π t) (π (t + 1)) ih (hstep t)).1
  have hone : ∀ t, (klDiv πstar.toMeasure (π (t + 1)).toMeasure).toReal ≤
      (1 - α * η) * (klDiv πstar.toMeasure (π t).toMeasure).toReal := fun t =>
    (one_step hP hD hμ hα hη hηα hstar (π t) (π (t + 1)) (hpos t) (hstep t)).2
  have h1 : 0 ≤ 1 - α * η := by nlinarith
  refine ⟨fun t y => (ENNReal.toReal_pos_iff.1 (hpos t y)).1, fun t => ⟨hone t, ?_⟩⟩
  induction t with
  | zero => simp
  | succ t ih =>
    calc (klDiv πstar.toMeasure (π (t + 1)).toMeasure).toReal
        ≤ (1 - α * η) * (klDiv πstar.toMeasure (π t).toMeasure).toReal := hone t
      _ ≤ (1 - α * η) * ((1 - α * η) ^ t *
          (klDiv πstar.toMeasure (π 0).toMeasure).toReal) := mul_le_mul_of_nonneg_left ih h1
      _ = (1 - α * η) ^ (t + 1) * (klDiv πstar.toMeasure (π 0).toMeasure).toReal := by ring

end Cslib.MachineLearning.PreferenceGame
