/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.Distributions.GammaConvolution
public import MathlibExt.Probability.Distributions.GammaMoments
public import MathlibExt.Probability.MarkovChain.PoissonTransportBalance
public import MathlibExt.Probability.Moments.AffineJumpBalance
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A telegraph promoter followed by a segmented elongation chain

The promoter is coordinate zero, segments are numbered from one, and the mature RNA
coordinate follows the last segment. Transfers are first order, without exclusion or pausing.
-/

@[expose] public section

open Finset Filter Topology

namespace TelegraphElongation

/-- **Rates of the low-traffic telegraph model.** Activation, forward motion, and mature RNA
clearance have positive rates; inactivation, initiation, and premature detachment have
nonnegative rates. The same forward and detachment rates apply on each segment.

Sources: Filatova, Popović and Grima (2021), §2.1, https://doi.org/10.1007/s11538-020-00827-7. -/
structure Rates where
  /-- Inactive-to-active switching rate, strictly positive.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  su : ℝ
  /-- Active-to-inactive switching rate, nonnegative.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  sb : ℝ
  /-- Initiation rate per active promoter, nonnegative.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  r : ℝ
  /-- Forward transfer or termination rate per bound polymerase, strictly positive.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  k : ℝ
  /-- Premature detachment rate per bound polymerase, nonnegative.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  d : ℝ
  /-- Degradation rate per mature RNA, strictly positive.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  dm : ℝ
  /-- Activation does not vanish: `0 < su`.
Sources: Filatova, Popović and Grima (2021), Proposition 2 (the ratio `sb / su`). -/
  su_pos : 0 < su
  /-- Inactivation may vanish in the constitutive model: `0 ≤ sb`.
Sources: Filatova, Popović and Grima (2021), §2.2, constitutive limit. -/
  sb_nonneg : 0 ≤ sb
  /-- Initiation has nonnegative intensity: `0 ≤ r`.
Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1). -/
  r_nonneg : 0 ≤ r
  /-- The forward rate is positive: `0 < k`.
Sources: Filatova, Popović and Grima (2021), Proposition 1 (the ratio `r / k`). -/
  k_pos : 0 < k
  /-- Detachment may vanish: `0 ≤ d`.
Sources: Filatova, Popović and Grima (2021), §2.1 and Eq. (10). -/
  d_nonneg : 0 ≤ d
  /-- The mature RNA lifetime is finite: `0 < dm`.
Sources: Filatova, Popović and Grima (2021), Proposition 1 (the ratio `r / dm`). -/
  dm_pos : 0 < dm

namespace Rates

variable (P : Rates)

/-- **Exit rate.** For a chain of `L` segments, coordinate zero has relaxation rate `su + sb`,
coordinates `1, …, L` have exit rate `k + d`, and coordinate `L + 1` has exit rate `dm`.
The function takes the last value also beyond the chain.

Sources: Filatova, Popović and Grima (2021), §2.2, Eq. (6). -/
noncomputable def loss (L i : ℕ) : ℝ :=
  if i = 0 then P.su + P.sb else if i ≤ L then P.k + P.d else P.dm

/-- **Downstream input coefficient.** The promoter receives no input from a previous
coordinate, the first segment receives initiation at rate `r` per active promoter, and all
subsequent coordinates receive forward transfers at rate `k` per particle on the predecessor.

Sources: Filatova, Popović and Grima (2021), §2.2, Eqs. (3) and (6). -/
noncomputable def gain : ℕ → ℝ
  | 0 => 0
  | 1 => P.r
  | _ + 2 => P.k

/-- **Stationary concentration profile.** Write `η = su / (su + sb)` and `μ = k / (k + d)`.
The profile for `L` segments is `η` at the promoter, `η (r / k) μ^i` on segments
`1 ≤ i ≤ L`, and `η (r / dm) μ^L` at the mature species (and on the unused indices beyond it).

Sources: Filatova, Popović and Grima (2021), Proposition 1, Eqs. (2a–c). -/
noncomputable def profile (L i : ℕ) : ℝ :=
  let η := P.su / (P.su + P.sb)
  let μ := P.k / (P.k + P.d)
  if i = 0 then η else if i ≤ L then η * (P.r / P.k) * μ ^ i
  else η * (P.r / P.dm) * μ ^ L

private theorem loss_pos (L i : ℕ) : 0 < P.loss L i := by
  unfold loss
  split_ifs
  · exact add_pos_of_pos_of_nonneg P.su_pos P.sb_nonneg
  · exact add_pos_of_pos_of_nonneg P.k_pos P.d_nonneg
  · exact P.dm_pos

private theorem feed_profile {L : ℕ} (hL : 0 < L) (i : ℕ) (hi : i ≤ L) :
    P.gain (i + 1) * P.profile L i = P.loss L (i + 1) * P.profile L (i + 1) := by
  have hk := P.k_pos.ne'
  have hp := (add_pos_of_pos_of_nonneg P.k_pos P.d_nonneg).ne'
  have hm := P.dm_pos.ne'
  cases i with
  | zero =>
    simp [gain, profile, loss, Nat.succ_le_of_lt hL]
    field_simp [hk, hp]
  | succ i =>
    by_cases h : i + 2 ≤ L
    · simp [gain, profile, loss, hi, h, pow_succ]
      field_simp [hk, hp]
    · have e : L = i + 1 := by omega
      subst L
      simp [gain, profile, loss, pow_succ]
      field_simp [hk, hp, hm]

/-- **Solution of the stationary mean equations.** For a nonempty chain (`0 < L`), let
`m` satisfy activation/inactivation balance at zero and input equals loss at each of the
`L` segments and at the mature species. On all these coordinates `m` is the profile of
Proposition 1. Indices beyond the mature species are neither constrained nor compared.

Sources: Filatova, Popović and Grima (2021), Proposition 1, Eqs. (2)–(3). -/
theorem eq_profile_of_balance {L : ℕ} (hL : 0 < L) (m : ℕ → ℝ)
    (hzero : P.su * (1 - m 0) - P.sb * m 0 = 0)
    (hstep : ∀ i ≤ L, P.gain (i + 1) * m i = P.loss L (i + 1) * m (i + 1)) :
    ∀ i ≤ L + 1, m i = P.profile L i := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [profile]
    apply (eq_div_iff (add_pos_of_pos_of_nonneg P.su_pos P.sb_nonneg).ne').2
    linarith only [hzero]
  | succ i ih =>
    intro hi
    have hi' : i ≤ L := by omega
    apply mul_left_cancel₀ (P.loss_pos L (i + 1)).ne'
    rw [← hstep i hi', ih (by omega), P.feed_profile hL i hi']

/-- **Total nascent mean and its removable singularity.** For `L` segments, the sum of their
profile values is `η (r/k) μ (1-μ^L)/(1-μ)` if `d > 0`, and `η (r/k) L` if `d = 0`.
The empty sum for `L = 0` is zero. The endpoint is stated separately because `μ = 1` there.

Sources: Filatova, Popović and Grima (2021), §2, Eq. (10), summed from Eq. (2b). -/
theorem sum_segment_profile (L : ℕ) :
    let η := P.su / (P.su + P.sb)
    let μ := P.k / (P.k + P.d)
    (∑ i ∈ range L, P.profile L (i + 1)) =
      if P.d = 0 then η * (P.r / P.k) * L
      else η * (P.r / P.k) * μ * ((1 - μ ^ L) / (1 - μ)) := by
  dsimp only
  let μ := P.k / (P.k + P.d)
  let A := (P.su / (P.su + P.sb)) * (P.r / P.k)
  calc _ = ∑ i ∈ range L, (A * μ) * μ ^ i := by
          apply sum_congr rfl
          intro i hi
          simp [profile, A, μ, Nat.succ_le_of_lt (mem_range.mp hi), pow_succ]
          ring
       _ = (A * μ) * ∑ i ∈ range L, μ ^ i := (mul_sum ..).symm
       _ = _ := by
          split_ifs with hd
          · simp [A, μ, hd, P.k_pos.ne']
          · have hμ : μ < 1 := (div_lt_one (add_pos_of_pos_of_nonneg P.k_pos P.d_nonneg)).2
                (lt_add_of_pos_right _ (lt_of_le_of_ne P.d_nonneg (Ne.symm hd)))
            rw [geom_sum_eq hμ.ne L, ← neg_div_neg_eq (μ ^ L - 1) (μ - 1), neg_sub, neg_sub]

/-- **Vanishing-detachment limit.** With fixed activation, switching, initiation and forward
rates and a fixed number `L` of segments, the finite sum of segment means tends to
`η (r/k) L` as the detachment rate tends to zero. No quotient by `1 - μ` is needed.

Sources: Filatova, Popović and Grima (2021), Eqs. (2b) and (10); continuity derived here. -/
theorem tendsto_segment_sum (L : ℕ) :
    Tendsto (fun d : ℝ => ∑ i ∈ range L,
      (P.su / (P.su + P.sb)) * (P.r / P.k) * (P.k / (P.k + d)) ^ (i + 1)) (𝓝 0)
      (𝓝 ((P.su / (P.su + P.sb)) * (P.r / P.k) * L)) := by
  have hc : ContinuousAt (fun d : ℝ => ∑ i ∈ range L,
    (P.su / (P.su + P.sb)) * (P.r / P.k) * (P.k / (P.k + d)) ^ (i + 1)) 0 := by
    fun_prop (disch := simp [P.k_pos.ne'])
  simpa [P.k_pos.ne', mul_comm] using hc.tendsto

/-- **Propagation of promoter noise.** On the grid of pairs of coordinates, set `w 0 0 = 1`.
On an axis each downstream step multiplies by the downstream loss divided by the sum of the
two losses. In the interior, take the weighted average of the two predecessor values, using
the respective loss rates as weights. For `i,j > 0` inside the chain, `w i j` includes the
factor `α` outside the paper's `fᵢⱼ`. This finite recurrence has no singularity at `2α = 1`.

Sources: Filatova, Popović and Grima (2021), Proposition 2 and Appendix B, Eqs. (B.24), (B.28). -/
noncomputable def weight (P : Rates) (L : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | i + 1, 0 => P.loss L (i + 1) * P.weight L i 0 / (P.loss L (i + 1) + P.loss L 0)
  | 0, j + 1 => P.loss L (j + 1) * P.weight L 0 j / (P.loss L 0 + P.loss L (j + 1))
  | i + 1, j + 1 =>
      (P.loss L (i + 1) * P.weight L i (j + 1) + P.loss L (j + 1) * P.weight L (i + 1) j) /
        (P.loss L (i + 1) + P.loss L (j + 1))
termination_by i j => i + j

/-- **Intrinsic diagonal term.** For any real profile `m`, the entry is `m i` when
`i = j` and `i ≠ 0`, and zero otherwise; zero is the promoter coordinate.

Sources: Filatova, Popović and Grima (2021), Proposition 2, Eqs. (4a), (4d), (4f). -/
noncomputable def shot (m : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = j ∧ i ≠ 0 then m i else 0

/-- **Promoter contribution.** At indices `i,j` for a chain of `L` segments this is
`mᵢ mⱼ (sb/su) wᵢⱼ`, with the stationary concentration and propagation profiles.

Sources: Filatova, Popović and Grima (2021), Proposition 2, Eqs. (4a–f). -/
noncomputable def extra (L i j : ℕ) : ℝ :=
  P.profile L i * P.profile L j * (P.sb / P.su) * P.weight L i j

/-- **Exact covariance profile.** For `m` the stationary concentration profile, the entry for
coordinates `i,j` is `mᵢ mⱼ (sb/su) wᵢⱼ` plus `mᵢ` if the coordinates coincide at a
nonpromoter species. The promoter itself has no Poisson diagonal term. The physical indices
are zero through `L+1`, with `L ≥ 1`.

Sources: Filatova, Popović and Grima (2021), Proposition 2, Eqs. (4a–f) and Appendix B. -/
noncomputable def covProfile (L i j : ℕ) : ℝ :=
  shot (P.profile L) i j + P.extra L i j

/-- **Instantaneous jump cross-variation.** At a vector `m` of counts (or mean counts),
add the incoming and outgoing rates at an equal pair of indices and subtract each shared
transfer flux at adjacent nonpromoter coordinates. At zero use the two switching rates.
For physical counts the promoter is binary, and downstream coordinates are nonnegative counts.

Sources: Filatova, Popović and Grima (2021), Eqs. (1), (5) and (7). -/
noncomputable def noiseAt (L : ℕ) (m : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (if i = j then
    if i = 0 then P.sb * m 0 + P.su * (1 - m 0)
    else P.gain i * m (i - 1) + P.loss L i * m i
  else 0) - P.gain i * shot m (i - 1) j - P.gain j * shot m i (j - 1)

/-- **Jump-noise matrix at equilibrium.** Evaluate the instantaneous jump cross-variation
at the stationary profile for `L` segments, including promoter and mature species.

Sources: Filatova, Popović and Grima (2021), Eq. (7). -/
noncomputable def jumpNoise (L i j : ℕ) : ℝ := P.noiseAt L (P.profile L) i j

private theorem extra_balance {L : ℕ} (hL : 0 < L) (i j : ℕ) (hi : i ≤ L + 1)
    (hj : j ≤ L + 1) :
    (P.loss L i + P.loss L j) * P.extra L i j =
      P.gain i * P.extra L (i - 1) j + P.gain j * P.extra L i (j - 1) +
        (if i = 0 ∧ j = 0 then P.sb * P.profile L 0 + P.su * (1 - P.profile L 0) else 0) := by
  have hn (a b : ℕ) := (add_pos (P.loss_pos L a) (P.loss_pos L b)).ne'
  have hz : P.gain 0 = 0 := rfl
  have cancel (a b t v : ℝ) (h : a + b ≠ 0) : (a + b) * (t * (v / (a + b))) = t * v := by
    field_simp
  cases i with
  | zero =>
    cases j with
    | zero =>
      have hs := (add_pos_of_pos_of_nonneg P.su_pos P.sb_nonneg).ne'
      simp [extra, weight, gain, profile, loss]
      field_simp [hs, P.su_pos.ne']
      ring
    | succ j =>
      have f := P.feed_profile hL j (by omega)
      simp [extra, hz, weight, cancel _ _ _ _ (hn 0 (j + 1))]
      linear_combination (P.profile L 0 * (P.sb / P.su) * P.weight L 0 j) * -f
  | succ i =>
    have f := P.feed_profile hL i (by omega)
    cases j with
    | zero =>
      simp [extra, hz, weight, cancel _ _ _ _ (hn (i + 1) 0)]
      linear_combination (P.profile L 0 * (P.sb / P.su) * P.weight L i 0) * -f
    | succ j =>
      have g := P.feed_profile hL j (by omega)
      simp only [extra, Nat.succ_ne_zero, false_and, ite_false, add_zero, Nat.succ_sub_one]
      rw [weight, cancel _ _ _ _ (hn (i + 1) (j + 1))]
      linear_combination (P.profile L (j + 1) * (P.sb / P.su) * P.weight L i (j + 1)) * -f +
        (P.profile L (i + 1) * (P.sb / P.su) * P.weight L (i + 1) j) * -g

private theorem cov_balance {L : ℕ} (hL : 0 < L) (i j : ℕ) (hi : i ≤ L + 1)
    (hj : j ≤ L + 1) :
    (P.loss L i + P.loss L j) * P.covProfile L i j =
      P.gain i * P.covProfile L (i - 1) j + P.gain j * P.covProfile L i (j - 1) +
        P.jumpNoise L i j := by
  have e := P.extra_balance hL i j hi hj
  unfold covProfile jumpNoise noiseAt
  by_cases h : i = j
  · subst j
    cases i with
    | zero => simpa [shot, gain] using e
    | succ i =>
      have f := P.feed_profile hL i (by omega)
      simp [shot] at e ⊢
      linear_combination e - f
  · have h' : ¬(i = 0 ∧ j = 0) := fun k => h (k.1.trans k.2.symm)
    simp only [shot, h, false_and, ite_false, zero_add, h', add_zero] at e ⊢
    linear_combination e

/-- **Unique solution of the entrywise Lyapunov equation.** With `L ≥ 1` segments, an array
`C` satisfies `J C + C Jᵀ + D = 0` on the physical square if and only if every entry there is
the covariance profile. Here `J` has diagonal `-loss i` and subdiagonal `gain i`, and `D`
is the jump-noise array. No symmetry assumption on the candidate is needed. A predecessor
at zero is read using natural subtraction and has coefficient zero.

Sources: Filatova, Popović and Grima (2021), Proposition 2, Eqs. (4)–(7), Appendix B. -/
theorem balance_iff_covProfile {L : ℕ} (hL : 0 < L) (C : ℕ → ℕ → ℝ) :
    (∀ i j, i ≤ L + 1 → j ≤ L + 1 → (P.loss L i + P.loss L j) * C i j =
      P.gain i * C (i - 1) j + P.gain j * C i (j - 1) + P.jumpNoise L i j) ↔
      ∀ i j, i ≤ L + 1 → j ≤ L + 1 → C i j = P.covProfile L i j := by
  constructor
  · intro h i j hi hj
    suffices aux : ∀ s a b, a + b = s → a ≤ L + 1 → b ≤ L + 1 → C a b = P.covProfile L a b by
      exact aux _ i j rfl hi hj
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro a b hab ha hb
      apply mul_left_cancel₀ (add_pos (P.loss_pos L a) (P.loss_pos L b)).ne'
      rw [h a b ha hb, P.cov_balance hL a b ha hb]
      congr 2
      · by_cases hz : a = 0
        · simp [hz, gain]
        · rw [ih (a - 1 + b) (by omega) (a - 1) b rfl (by omega) hb]
      · by_cases hz : b = 0
        · simp [hz, gain]
        · rw [ih (a + (b - 1)) (by omega) a (b - 1) rfl ha (by omega)]
  · intro h i j hi hj
    rw [h i j hi hj, h (i - 1) j (by omega) hj, h i (j - 1) hi (by omega)]
    exact P.cov_balance hL i j hi hj

/-- **Promoter correlations along the chain.** For any `L` the covariance weight between the
promoter and segment `i`, `1 ≤ i ≤ L`, is `α^i`, where `α = (k+d)/(k+d+su+sb)`. At the
mature species the weight is `θ α^L`, where `θ = dm/(dm+su+sb)`. At the promoter it is one.
The physical model has `L ≥ 1`; when `L = 0` the formula for index one gives `θ`, with no
intervening segment.

Sources: Filatova, Popović and Grima (2021), Proposition 2, Eqs. (4a–c). -/
theorem promoter_weights (L : ℕ) :
    let α := (P.k + P.d) / ((P.su + P.sb) + (P.k + P.d))
    let θ := P.dm / ((P.su + P.sb) + P.dm)
    (∀ i ≤ L, P.weight L 0 i = α ^ i) ∧ P.weight L 0 (L + 1) = θ * α ^ L := by
  dsimp only
  have h (i : ℕ) : i ≤ L → P.weight L 0 i =
      ((P.k + P.d) / ((P.su + P.sb) + (P.k + P.d))) ^ i := by
    induction i with
    | zero => simp [weight]
    | succ i ih =>
      intro hi
      rw [weight, ih (by omega), pow_succ]
      simp [loss, hi]
      ring
  refine ⟨h, ?_⟩
  rw [weight, h L le_rfl]
  simp [loss]
  ring

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **Coordinate drift of the jump model.** At a vector of counts `x`, the net drift is the
constant activation input `su` at zero (zero elsewhere), plus `gain i` times the previous
count, minus `loss i` times the current count. At zero, the previous-count coefficient is zero.

Sources: Filatova, Popović and Grima (2021), Eqs. (1), (3), (6). -/
noncomputable def drift (L : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i = 0 then P.su else 0) + P.gain i * x (i - 1) - P.loss L i * x i

private theorem mean_noise {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (L : ℕ) (X : ℕ → Ω → ℝ) (hx : ∀ i, Integrable (X i) Q) (i j : ℕ) :
    Integrable (fun w => P.noiseAt L (fun t => X t w) i j) Q ∧
      ∫ w, P.noiseAt L (fun t => X t w) i j ∂Q = P.noiseAt L (fun t => ∫ w, X t w ∂Q) i j := by
  have ht (a b : ℕ) : Integrable (fun w => shot (fun t => X t w) a b) Q ∧
      ∫ w, shot (fun t => X t w) a b ∂Q = shot (fun t => ∫ w, X t w ∂Q) a b := by
    by_cases h : a = b ∧ a ≠ 0
    · simp only [shot, ite_eq_left h, hx, and_self]
    · simp only [shot, ite_eq_right h, integral_zero, and_true]
      exact integrable_const _
  let D (x : ℕ → ℝ) := if i = j then
    if i = 0 then P.sb * x 0 + P.su * (1 - x 0) else P.gain i * x (i - 1) + P.loss L i * x i
    else 0
  have hD : Integrable (fun w => D (fun t => X t w)) Q ∧
      ∫ w, D (fun t => X t w) ∂Q = D (fun t => ∫ w, X t w ∂Q) := by
    dsimp only [D]
    split_ifs
    · refine ⟨((hx 0).const_mul _).add (((integrable_const _).sub (hx 0)).const_mul _), ?_⟩
      rw [integral_add, integral_const_mul, integral_const_mul, integral_sub, integral_const]
      · simp
      · exact integrable_const _
      · exact hx 0
      · exact (hx 0).const_mul _
      · exact ((integrable_const _).sub (hx 0)).const_mul _
    · refine ⟨((hx _).const_mul _).add ((hx _).const_mul _), ?_⟩
      rw [integral_add, integral_const_mul, integral_const_mul]
      · exact (hx _).const_mul _
      · exact (hx _).const_mul _
    · simp
  change Integrable (fun w => D (fun t => X t w) - _ - _) Q ∧ _
  refine ⟨(hD.1.sub ((ht _ _).1.const_mul _)).sub ((ht _ _).1.const_mul _), ?_⟩
  change (∫ w, D (fun t => X t w) - P.gain i * shot (fun t => X t w) (i - 1) j -
    P.gain j * shot (fun t => X t w) i (j - 1) ∂Q) = D (fun t => ∫ w, X t w ∂Q) -
      P.gain i * shot (fun t => ∫ w, X t w ∂Q) (i - 1) j -
      P.gain j * shot (fun t => ∫ w, X t w ∂Q) i (j - 1)
  rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul, hD.2,
    (ht (i - 1) j).2, (ht i (j - 1)).2]
  · exact hD.1
  · exact (ht _ _).1.const_mul _
  · exact hD.1.sub ((ht _ _).1.const_mul _)
  · exact (ht _ _).1.const_mul _

/-- **Exact stationary first and second moments.** Let `L ≥ 1` and take square-integrable
coordinates on a probability space. Assume weak stationarity for the coordinate tests and for
the products of centered coordinates: the integrals of their jump generators vanish. The
product generator has two drift terms and the instantaneous jump cross-variation. Then the
integrals of all physical coordinates equal the stationary profile and their actual pairwise
covariances equal the covariance profile. This needs no approximation or independence of the
coordinates. Indices beyond `L+1` can be extended by zero.

Sources: Filatova, Popović and Grima (2021), §2.2, Propositions 1 and 2, Eqs. (2)–(7). -/
theorem stationary_moments {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {L : ℕ} (hL : 0 < L) (X : ℕ → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 Q)
    (hfirst : ∀ i ≤ L + 1, ∫ w, P.drift L (fun t => X t w) i ∂Q = 0)
    (hsecond : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → ∫ w,
      (X j w - ∫ z, X j z ∂Q) * P.drift L (fun t => X t w) i +
      (X i w - ∫ z, X i z ∂Q) * P.drift L (fun t => X t w) j +
        P.noiseAt L (fun t => X t w) i j ∂Q = 0) :
    (∀ i ≤ L + 1, ∫ w, X i w ∂Q = P.profile L i) ∧
      ∀ i j, i ≤ L + 1 → j ≤ L + 1 → covariance (X i) (X j) Q = P.covProfile L i j := by
  let m (i : ℕ) := ∫ w, X i w ∂Q
  let F (i : ℕ) := fun w => P.drift L (fun t => X t w) i
  let c (i : ℕ) : ℝ := if i = 0 then P.su else 0
  have hx (i : ℕ) := (hX i).integrable (by simp)
  have hA (i : ℕ) := (hX (i - 1)).const_mul (P.gain i)
  have hB (i : ℕ) := (hX i).const_mul (P.loss L i)
  have hF (i : ℕ) : MemLp (F i) 2 Q := ((memLp_const (c i)).add (hA i)).sub (hB i)
  have hf (i : ℕ) (hi : i ≤ L + 1) : P.drift L m i = 0 := by
    have h := hfirst i hi
    unfold drift at h ⊢
    rw [integral_sub, integral_add, integral_const, integral_const_mul, integral_const_mul] at h
    · simpa [m] using h
    · exact integrable_const _
    · exact (hA i).integrable (by simp)
    · exact (integrable_const _).add ((hA i).integrable (by simp))
    · exact (hB i).integrable (by simp)
  have hm : ∀ i ≤ L + 1, m i = P.profile L i := by
    apply P.eq_profile_of_balance hL
    · have h := hf 0 (by omega)
      simp [drift, gain, loss] at h
      linarith only [h]
    · intro i hi
      have h := hf (i + 1) (by omega)
      simpa [drift, sub_eq_zero] using h
  refine ⟨hm, (P.balance_iff_covProfile hL (fun i j => covariance (X i) (X j) Q)).1 ?_⟩
  have hcross (i j : ℕ) :
      ∫ w, (X j w - m j) * F i w ∂Q = P.gain i * covariance (X j) (X (i - 1)) Q -
        P.loss L i * covariance (X j) (X i) Q := by
    rw [show (∫ w, (X j w - m j) * F i w ∂Q) = covariance (X j) (F i) Q from
      integral_centered_mul_eq_covariance (hX j) (hF i)]
    have hcA : MemLp (fun w => c i + P.gain i * X (i - 1) w) 2 Q :=
      (memLp_const (c i)).add (hA i)
    change covariance (X j) (fun w => (c i + P.gain i * X (i - 1) w) - P.loss L i * X i w) Q = _
    rw [covariance_fun_sub_right (hX j) hcA (hB i),
      covariance_const_add_right ((hA i).integrable (by simp))]
    simp [covariance_const_mul_right]
  have hprod (i j : ℕ) : Integrable (fun w => (X j w - m j) * F i w) Q :=
    ((hX j).sub (memLp_const _)).integrable_mul (hF i)
  intro i j hi hj
  have e := hsecond i j hi hj
  change ∫ w, (X j w - m j) * F i w + (X i w - m i) * F j w + _ ∂Q = 0 at e
  rw [integral_add, integral_add, hcross i j, hcross j i, (P.mean_noise Q L X hx i j).2] at e
  · have hn : P.noiseAt L m i j = P.jumpNoise L i j := by
      simp [jumpNoise, noiseAt, shot, hm 0 (by omega), hm i hi, hm (i - 1) (by omega)]
    change _ + P.noiseAt L m i j = 0 at e
    rw [hn, covariance_comm (X j) (X (i - 1)), covariance_comm (X j) (X i)] at e
    linarith only [e]
  · exact hprod i j
  · exact hprod j i
  · exact (hprod i j).add (hprod j i)
  · exact (P.mean_noise Q L X hx i j).1

/-- **Defective law of the completion time.** For `n+1` segments, take one exponential holding
time of rate `k+d` per segment. At each exit a forward jump is selected with probability
`k/(k+d)` independently of the holding time. An unsuccessful path contributes no mass. Thus
one segment gives the scaled exponential measure; each further segment convolves with one
exponential waiting time and scales by the forward probability again.

Sources: Filatova, Popović and Grima (2021), Appendix A, Eqs. (A.4)–(A.5), non-pausing case. -/
noncomputable def completionLaw (P : Rates) : ℕ → Measure ℝ
  | 0 => ENNReal.ofReal (P.k / (P.k + P.d)) • expMeasure (P.k + P.d)
  | n + 1 => ENNReal.ofReal (P.k / (P.k + P.d)) • (P.completionLaw n ∗ expMeasure (P.k + P.d))

/-- **Completion probability times Erlang law.** With `n+1` segments and exit rate `k+d`, the
completion-time subprobability measure is the probability `μ^(n+1)` times the Erlang law of
shape `n+1` and rate `k+d`, where `μ = k/(k+d)`. Premature detachment is allowed to vanish.

Sources: Filatova, Popović and Grima (2021), §2.1 and Appendix A, non-pausing specialization. -/
theorem completionLaw_eq (n : ℕ) : P.completionLaw n =
    (ENNReal.ofReal (P.k / (P.k + P.d))) ^ (n + 1) • gammaMeasure (n + 1) (P.k + P.d) := by
  have ha := add_pos_of_pos_of_nonneg P.k_pos P.d_nonneg
  let := isProbabilityMeasure_expMeasure ha
  induction n with
  | zero => simp [completionLaw, expMeasure]
  | succ n ih =>
    rw [completionLaw, ih, Measure.conv_smul_left,
      gammaMeasure_natCast_add_one_conv_expMeasure n ha, smul_smul, pow_succ' _ (n + 1)]
    push_cast
    ring_nf

/-- **Elongation statistics conditional on completion.** Let `L = n+1`, `a = k+d`, and let
`T` have the completion-time measure normalized by its mass. The mass is `(k/a)^L`, the
conditional mean is `L/a`, and the ratio of the conditional standard deviation to the mean
is `1/√L`. The rates encoded in `P` give `k > 0`, `d ≥ 0`, so conditioning is well defined.

Sources: Filatova, Popović and Grima (2021), §2.1, Fig. 1 and Appendix A (non-pausing case). -/
theorem elongation_statistics (n : ℕ) :
    let T := P.completionLaw n
    let Q := (T Set.univ)⁻¹ • T
    let L : ℝ := n + 1
    T Set.univ = ENNReal.ofReal (P.k / (P.k + P.d)) ^ (n + 1) ∧
      ∫ x, x ∂Q = L / (P.k + P.d) ∧
      Real.sqrt (variance id Q) / (∫ x, x ∂Q) = 1 / Real.sqrt L := by
  let a := P.k + P.d
  let b := (ENNReal.ofReal (P.k / a)) ^ (n + 1)
  let L : ℝ := n + 1
  have ha : 0 < a := add_pos_of_pos_of_nonneg P.k_pos P.d_nonneg
  have hL : 0 < L := by dsimp [L]; positivity
  let := isProbabilityMeasure_gammaMeasure hL ha
  have hmass : P.completionLaw n Set.univ = b := by
    rw [P.completionLaw_eq]
    change b * gammaMeasure L a Set.univ = b
    simp
  have hb : b ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (div_pos P.k_pos ha))
  have htop : b ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hcond : (P.completionLaw n Set.univ)⁻¹ • P.completionLaw n = gammaMeasure L a := by
    rw [hmass, P.completionLaw_eq]
    change b⁻¹ • b • gammaMeasure L a = _
    rw [smul_smul, ENNReal.inv_mul_cancel hb htop, one_smul]
  dsimp only
  rw [hcond]
  refine ⟨hmass, integral_id_gammaMeasure hL ha, ?_⟩
  rw [variance_id_gammaMeasure hL ha, integral_id_gammaMeasure hL ha, Real.sqrt_div hL.le,
    Real.sqrt_sq ha.le, div_div_div_cancel_right₀ ha.ne', Real.sqrt_div_self']

/-- **Stoichiometry of the non-pausing chain.** Rows are promoter, `L` segments and mature RNA.
The left-hand family of columns, in row order, consists of activation, initiation, forward
transfers and termination; the right-hand family consists of inactivation, segment detachment
and mature clearance. A transfer adds one at its destination and removes one from the preceding
segment. Initiation leaves the promoter unchanged. A gene has `L ≥ 1`.

Sources: Filatova, Popović and Grima (2021), §2.1, Eq. (1), with columns reordered. -/
def stoichiometry (L : ℕ) : Matrix (Fin (L + 2)) (Fin (L + 2) ⊕ Fin (L + 2)) ℝ :=
  Matrix.of fun i e => match e with
    | .inl p => (if p.val = i.val then 1 else 0) -
        (if 0 < i.val ∧ p.val = i.val + 1 then 1 else 0)
    | .inr p => -(if p.val = i.val then 1 else 0)

/-- **Affine reaction intensities.** At a count vector `x`, the left columns have intensities
`su(1-x₀)`, `r x₀`, then `k` times the preceding segment count. The right columns have
intensities `sb x₀`, `d` times each segment count, and `dm` times the mature count. The
physical inputs have binary `x₀` and nonnegative downstream counts; the affine expressions
also act on mean counts.

Sources: Filatova, Popović and Grima (2021), §2.1, reaction table preceding Eq. (1). -/
noncomputable def intensity (L : ℕ) (x : ℕ → ℝ) : Fin (L + 2) ⊕ Fin (L + 2) → ℝ
  | .inl i => if i.val = 0 then P.su * (1 - x 0) else P.gain i.val * x (i.val - 1)
  | .inr i => (if i.val = 0 then P.sb else if i.val ≤ L then P.d else P.dm) * x i.val

private theorem stoich_sum {L : ℕ} (i : Fin (L + 2)) (g : Fin (L + 2) ⊕ Fin (L + 2) → ℝ) :
    (∑ e, stoichiometry L i e * g e) = g (.inl i) -
      (if h : 0 < i.val ∧ i.val + 1 < L + 2 then g (.inl ⟨i.val + 1, h.2⟩) else 0) -
      g (.inr i) := by
  have sel (u : Fin (L + 2)) (f : Fin (L + 2) → ℝ) :
      (∑ v, (if v.val = u.val then 1 else 0 : ℝ) * f v) = f u := by
    simp [← Fin.ext_iff, ite_mul]
  have step : (∑ p : Fin (L + 2), (if 0 < i.val ∧ p.val = i.val + 1 then 1 else 0 : ℝ) *
      g (.inl p)) = (if h : 0 < i.val ∧ i.val + 1 < L + 2 then g (.inl ⟨i.val + 1, h.2⟩)
        else 0) := by
    split_ifs with h
    · simpa only [h.1, true_and] using sel ⟨i.val + 1, h.2⟩ (fun v => g (.inl v))
    · have hn (v : Fin (L + 2)) : ¬ (0 < i.val ∧ v.val = i.val + 1) := by
        have := v.isLt
        omega
      simp only [ite_eq_right (hn _), zero_mul, sum_const_zero]
  simp only [Fintype.sum_sum_type, stoichiometry, Matrix.of_apply, sub_mul, neg_mul,
    sum_sub_distrib, sum_neg_distrib, sel, step]
  rfl

private theorem gain_succ_of_pos {n : ℕ} (h : 0 < n) : P.gain (n + 1) = P.k := by
  cases n with
  | zero => omega
  | succ n => rfl

open scoped Matrix

/-- **Drift from stoichiometry.** At every physical coordinate, multiplying the jump matrix by
its affine intensities gives the coordinate drift. This identity is polynomial in the count
vector `x` and is valid also when evaluated at the stationary means.

Sources: Filatova, Popović and Grima (2021), §2.2, Eqs. (1) and (3). -/
theorem stoichiometry_drift (L : ℕ) (x : ℕ → ℝ) (i : Fin (L + 2)) :
    (stoichiometry L *ᵥ P.intensity L x) i = P.drift L x i.val := by
  change (∑ e, stoichiometry L i e * P.intensity L x e) = _
  rw [stoich_sum]
  by_cases h0 : i.val = 0
  · simp [intensity, drift, h0, gain, loss]
    ring
  · have hp : 0 < i.val := Nat.pos_of_ne_zero h0
    by_cases h : i.val ≤ L
    · have h' : i.val + 1 < L + 2 := by omega
      simp [intensity, drift, loss, h0, hp, h, h', P.gain_succ_of_pos hp]
      ring
    · have h' : ¬ i.val + 1 < L + 2 := by omega
      simp [intensity, drift, loss, h0, hp, h, h']

/-- **Noise from stoichiometry.** At any vector `x`, summing each jump's outer product
weighted by its intensity gives the noise entries used by the quadratic generator. In matrix
notation this is `S diag(f(x)) Sᵀ`; in particular it holds at the stationary mean vector.

Sources: Filatova, Popović and Grima (2021), §2.2, Eqs. (5) and (7). -/
theorem stoichiometry_noise (L : ℕ) (x : ℕ → ℝ) (i j : Fin (L + 2)) :
    (stoichiometry L * Matrix.diagonal (P.intensity L x) * (stoichiometry L).transpose) i j =
      P.noiseAt L x i.val j.val := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, mul_assoc]
  rw [stoich_sum]
  have g0 : P.gain 0 = 0 := rfl
  have g2 (a : ℕ) : P.gain (a + 1 + 1) = P.k := rfl
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  cases i <;> cases j <;>
    simp [intensity, stoichiometry, noiseAt, shot, loss, g0, g2, -Fin.val_pos_iff]
  all_goals try split_ifs
  all_goals try omega
  all_goals subst_vars
  all_goals simp_all [-Fin.val_pos_iff]
  all_goals ring

/-- **Jacobian of the mean drift.** In row `i`, the diagonal is `-loss i` and the entry at the
predecessor is `gain i`. Truncated natural subtraction at the promoter selects the promoter
itself, but the gain there is zero. All other entries are zero.

Sources: Filatova, Popović and Grima (2021), §2.2, Eq. (6). -/
noncomputable def jacobian (L : ℕ) : Matrix (Fin (L + 2)) (Fin (L + 2)) ℝ :=
  Matrix.of fun i j => (if j = ⟨i.val - 1, by have := i.isLt; omega⟩ then P.gain i.val else 0) -
    (if j = i then P.loss L i.val else 0)

private theorem jac_row {L : ℕ} (i : Fin (L + 2)) (v : Fin (L + 2) → ℝ) :
    (∑ j, P.jacobian L i j * v j) =
      P.gain i.val * v ⟨i.val - 1, by have := i.isLt; omega⟩ - P.loss L i.val * v i := by
  simp [jacobian, sub_mul, ite_mul, sum_sub_distrib]

/-- **The exact Lyapunov equation has precisely the stated covariance matrix as its solution.**
For a positive number `L` of segments, a square real matrix `C` of size `L+2` satisfies
`J C + C Jᵀ + S diag(f) Sᵀ = 0`, where `f` is the vector of reaction intensities at the
stationary mean profile and `S` and `J` are the given stoichiometry and Jacobian, if and only if
it equals the explicit covariance profile entry by entry. Symmetry is not a hypothesis.

Sources: Filatova, Popović and Grima (2021), Proposition 2, Eqs. (4)–(7) and Appendix B. -/
theorem lyapunov_iff {L : ℕ} (hL : 0 < L) (C : Matrix (Fin (L + 2)) (Fin (L + 2)) ℝ) :
    let J := P.jacobian L
    let S := stoichiometry L
    let D := S * Matrix.diagonal (P.intensity L (P.profile L)) * S.transpose
    J * C + C * J.transpose + D = 0 ↔ C = Matrix.of fun i j => P.covProfile L i.val j.val := by
  let E (a b : ℕ) := if ha : a < L + 2 then
    if hb : b < L + 2 then C ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
  have hc (i j : Fin (L + 2)) : C i j = E i.val j.val := by simp [E, i.isLt, j.isLt]
  let J := P.jacobian L
  let S := stoichiometry L
  let D := S * Matrix.diagonal (P.intensity L (P.profile L)) * S.transpose
  have entry (i j : Fin (L + 2)) : (J * C + C * J.transpose + D) i j =
      P.gain i.val * E (i.val - 1) j.val + P.gain j.val * E i.val (j.val - 1) +
      P.jumpNoise L i.val j.val - (P.loss L i.val + P.loss L j.val) * E i.val j.val := by
    change (J * C) i j + (C * J.transpose) i j + D i j = _
    simp only [J, Matrix.mul_apply, Matrix.transpose_apply]
    rw [show (∑ k, C i k * P.jacobian L j k) = ∑ k, P.jacobian L j k * C i k from
      sum_congr rfl fun k _ => mul_comm .., P.jac_row, P.jac_row]
    rw [show D i j = P.jumpNoise L i.val j.val from P.stoichiometry_noise ..]
    simp_rw [hc]
    ring
  constructor
  · intro h
    have b := (P.balance_iff_covProfile hL E).1 (by
      intro i j hi hj
      let a : Fin (L + 2) := ⟨i, by omega⟩
      let b : Fin (L + 2) := ⟨j, by omega⟩
      have e := entry a b
      change J * C + C * J.transpose + D = 0 at h
      rw [h, Matrix.zero_apply] at e
      exact (sub_eq_zero.mp e.symm).symm)
    ext i j
    exact (hc i j).trans (b _ _ (by have := i.isLt; omega) (by have := j.isLt; omega))
  · rintro rfl
    ext i j
    rw [entry]
    have b := P.cov_balance hL i.val j.val (by have := i.isLt; omega) (by have := j.isLt; omega)
    have hi := i.isLt
    have hj := j.isLt
    simp only [E, dite_eq_left hi, dite_eq_left hj, dite_eq_left (show i.val - 1 < L + 2 by omega),
      dite_eq_left (show j.val - 1 < L + 2 by omega), Matrix.of_apply, Matrix.zero_apply]
    linarith only [b]

private theorem quad_jump (L : ℕ) (x : ℕ → ℝ) (i j : Fin (L + 2)) (u v : ℝ) :
    (∑ e, P.intensity L x e * ((u + stoichiometry L i e) * (v + stoichiometry L j e) - u * v)) =
      v * P.drift L x i.val + u * P.drift L x j.val + P.noiseAt L x i.val j.val := by
  rw [← P.stoichiometry_drift L x i, ← P.stoichiometry_drift L x j, ← P.stoichiometry_noise L x i j,
    Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.mulVec_apply, dotProduct,
    Matrix.row, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  ring

/-- **Stationary moments of telegraph-promoter counts.** Take `L ≥ 1` segments, a probability
law for a binary promoter and `L+1` natural downstream counts (segments followed by mature RNA).
Write `X i` for these coordinates, using zero outside the chain, and assume finite second moments.
Suppose the mean jump generator vanishes on each coordinate and each product of two centered
coordinates, with the jump vectors and affine rates of the telegraph model. Then the coordinate
expectations equal the geometric stationary profile and every pairwise covariance equals its
Poisson diagonal term plus the propagated promoter term. These are expectations and covariances
under the input law, not variables defined by requiring a Lyapunov equation.

Sources: Filatova, Popović and Grima, *Bulletin of Mathematical Biology* 83 (2021), art. 3,
§2.2, Propositions 1 and 2, Eqs. (2)–(7), https://doi.org/10.1007/s11538-020-00827-7. -/
theorem stationary_count_moments {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {L : ℕ} (hL : 0 < L) (G : Ω → Bool) (Y : Fin (L + 1) → Ω → ℕ) :
    let X : ℕ → Ω → ℝ := fun i w => match i with
      | 0 => if G w then 1 else 0
      | n + 1 => if h : n < L + 1 then (Y ⟨n, h⟩ w : ℝ) else 0
    let S := stoichiometry L
    let a := fun w => P.intensity L (fun t => X t w)
    let Z := fun i w => X i w - ∫ z, X i z ∂Q
    (∀ i, MemLp (X i) 2 Q) →
    (∀ i, ∫ w, (S *ᵥ a w) i ∂Q = 0) →
    (∀ i j : Fin (L + 2), ∫ w, ∑ e, a w e *
      ((Z i.val w + S i e) * (Z j.val w + S j e) - Z i.val w * Z j.val w) ∂Q = 0) →
    (∀ i ≤ L + 1, ∫ w, X i w ∂Q = P.profile L i) ∧
      ∀ i j, i ≤ L + 1 → j ≤ L + 1 → covariance (X i) (X j) Q = P.covProfile L i j := by
  intro X S a Z hX hfirst hsecond
  apply P.stationary_moments Q hL X hX
  · intro i hi
    simpa only [S, a, P.stoichiometry_drift] using hfirst ⟨i, by omega⟩
  · intro i j hi hj
    simpa only [S, a, P.quad_jump, Z] using hsecond ⟨i, by omega⟩ ⟨j, by omega⟩

private theorem weight_symm (L i j : ℕ) : P.weight L i j = P.weight L j i := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      conv_lhs => rw [weight]
      conv_rhs => rw [weight]
      rw [ih, add_comm (P.loss L 0) (P.loss L (j + 1))]
  | succ i ih =>
    induction j with
    | zero =>
      conv_lhs => rw [weight]
      conv_rhs => rw [weight]
      rw [ih, add_comm (P.loss L (i + 1)) (P.loss L 0)]
    | succ j jh =>
      conv_lhs => rw [weight]
      conv_rhs => rw [weight]
      rw [ih (j + 1), jh]
      ring

/-- **Mature RNA variance.** For `L` segments let `M = L+1`, `a = k+d`,
`α = a/(a+su+sb)`, `θ = dm/(dm+su+sb)`, and `γ = a/(a+dm)`. To the mature mean `m` add
`m² (sb/su)` times `γ^L θ α^L + (1-γ) ∑_{q=0}^{L-1} γ^q w_{L-q,L}`. The sum uses the
finite segment weights, including the paper's outer factor `α`; it needs no hypergeometric
continuation. This is the mature diagonal entry of the covariance profile.

Sources: Filatova, Popović and Grima (2021), Eqs. (4e–f) and Appendix B, Eq. (B.24). -/
theorem mature_variance (L : ℕ) :
    let a := P.k + P.d
    let α := a / ((P.su + P.sb) + a)
    let θ := P.dm / ((P.su + P.sb) + P.dm)
    let γ := a / (a + P.dm)
    let m := P.profile L (L + 1)
    P.covProfile L (L + 1) (L + 1) = m + m ^ 2 * (P.sb / P.su) *
      (γ ^ L * (θ * α ^ L) + (1 - γ) * ∑ q ∈ range L, γ ^ q * P.weight L (L - q) L) := by
  let a := P.k + P.d
  let γ := a / (a + P.dm)
  have ha : 0 < a := add_pos_of_pos_of_nonneg P.k_pos P.d_nonneg
  have hn := (add_pos ha P.dm_pos).ne'
  have hstep (i : ℕ) (hi : i < L) : P.weight L (i + 1) (L + 1) = γ * P.weight L i (L + 1) +
      (1 - γ) * P.weight L (i + 1) L := by
    rw [weight]
    simp [loss, Nat.succ_le_of_lt hi, γ, a] at hn ⊢
    field_simp [hn]
    ring
  have hsum (i : ℕ) : i ≤ L → P.weight L i (L + 1) = γ ^ i * P.weight L 0 (L + 1) +
      (1 - γ) * ∑ q ∈ range i, γ ^ q * P.weight L (i - q) L := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [hstep i (by omega), ih (by omega), sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, one_mul, pow_succ' γ]
      simp_rw [mul_assoc, ← mul_sum]
      ring
  have hdiag : P.weight L (L + 1) (L + 1) = P.weight L L (L + 1) := by
    conv_lhs => rw [weight]
    rw [P.weight_symm L (L + 1) L]
    simp [loss]
    field_simp [P.dm_pos.ne']
  simp only [covProfile, extra, shot, hdiag, hsum L le_rfl, (P.promoter_weights L).2]
  simp [γ, a, pow_two]

open scoped NNReal

/-- **Constitutive promoter: a stationary product of Poisson laws.** With `L ≥ 1` segments and
zero inactivation rate, on the `L+1` downstream coordinates take independent Poisson counts
with the segment and mature means of Proposition 1. Their joint probability measure satisfies
the full, state-by-state stationary master equation: immigration into the first site at `r`,
transfer to the next site at `k`, detachment from each segment at `d`, and mature clearance
at `dm`. This verifies a distributional result, not just vanishing cross-covariances.

Sources: Filatova, Popović and Grima (2021), §2.2, constitutive limit following Eq. (9);
Jahnke and Huisinga (2007), https://doi.org/10.1007/s00285-006-0034-x. -/
theorem constitutive_product_law {L : ℕ} (hL : 0 < L) (hb : P.sb = 0) :
    let m := fun j : Fin (L + 1) => (P.profile L (j.val + 1)).toNNReal
    OpenTransportBalance (fun j : Fin (L + 1) => if j.val = 0 then P.r else 0)
      (fun i => if i.val < L then P.d else P.dm)
      (fun i j => if i.val + 1 = j.val then P.k else 0)
      (Measure.pi fun i => poissonMeasure (m i)) := by
  let m := fun j : Fin (L + 1) => (P.profile L (j.val + 1)).toNNReal
  have hm (j : Fin (L + 1)) : (m j : ℝ) = P.profile L (j.val + 1) := by
    apply Real.coe_toNNReal
    have hk := P.k_pos.le
    have hd := P.d_nonneg
    have hr := P.r_nonneg
    have ha := P.su_pos.le
    have hb' := P.sb_nonneg
    have hdm := P.dm_pos.le
    unfold profile
    split_ifs <;> positivity
  apply poisson_pi_transport_balance m
  intro j
  have row (a : Fin (L + 1)) : (∑ v : Fin (L + 1), if a.val + 1 = v.val then P.k else 0) =
      if a.val < L then P.k else 0 := by
    by_cases h : a.val < L
    · let u : Fin (L + 1) := ⟨a.val + 1, by omega⟩
      have e (v : Fin (L + 1)) : a.val + 1 = v.val ↔ v = u := by simp [Fin.ext_iff, u, eq_comm]
      simp [e, h]
    · have e (v : Fin (L + 1)) : a.val + 1 ≠ v.val := by have := v.isLt; omega
      simp [e, h]
  have l (a : Fin (L + 1)) :
      (if a.val < L then P.d else P.dm) + (if a.val < L then P.k else 0) =
        P.loss L (a.val + 1) := by
    by_cases h : a.val < L <;> simp [loss, h, add_comm]
  rw [row, l, hm]
  cases j using Fin.cases with
  | zero =>
    have f := P.feed_profile hL 0 (Nat.zero_le _)
    simpa [gain, profile, hb, P.su_pos.ne', hL] using f
  | succ t =>
    have e (v : Fin (L + 1)) : v.val + 1 = t.succ.val ↔ v = t.castSucc := by simp [Fin.ext_iff]
    have f := P.feed_profile hL (t.val + 1) (by have := t.isLt; omega)
    have col : (∑ v : Fin (L + 1), (if v.val + 1 = t.succ.val then P.k else 0) * (m v : ℝ)) =
        P.k * (m t.castSucc : ℝ) := by
      simp only [e, ite_mul, zero_mul, Fintype.sum_ite_eq']
    rw [col]
    simpa [hm, gain] using f

/-- **The constitutive stationary law is unique.** For `L ≥ 1` and zero promoter inactivation,
any stationary probability on the `L` segment counts and the mature count is the product of
Poisson laws with the means of Proposition 1. Stationarity is pointwise master-equation balance
for immigration into the first segment at `r`, forward transfer at `k`, premature removal at `d`
and mature removal at `dm`. This includes `d = 0` and `r = 0`: every particle can still move
forward to clearance. No moment bound on the competing stationary probability is needed.

Sources: Filatova, Popović and Grima (2021), §2.2, constitutive limit following Eq. (9),
https://doi.org/10.1007/s11538-020-00827-7; uniqueness is derived here using drainage. -/
theorem constitutive_stationary_law_unique {L : ℕ} (hL : 0 < L) (hb : P.sb = 0)
    (Q : Measure (Fin (L + 1) → ℕ)) [IsProbabilityMeasure Q]
    (hQ : OpenTransportBalance (fun j => if j.val = 0 then P.r else 0)
      (fun i => if i.val < L then P.d else P.dm)
      (fun i j => if i.val + 1 = j.val then P.k else 0) Q) :
    Q = Measure.pi fun j => poissonMeasure (P.profile L (j.val + 1)).toNNReal := by
  apply eq_poisson_pi_of_transport_balance _ _ _ _ _ _ _ _ (P.constitutive_product_law hL hb) Q hQ
  · intro i
    change 0 ≤ (if i.val = 0 then P.r else 0)
    split_ifs <;> first | exact P.r_nonneg | rfl
  · intro i
    change 0 ≤ (if i.val < L then P.d else P.dm)
    split_ifs <;> first | exact P.d_nonneg | exact P.dm_pos.le
  · intro i j
    split_ifs <;> first | exact P.k_pos.le | rfl
  · intro i
    refine ⟨Fin.last L, ?_, by simpa using P.dm_pos⟩
    induction i using Fin.reverseInduction with
    | last => exact .refl
    | cast i ih => exact ih.head (show 0 < (if i.castSucc.val + 1 = i.succ.val then P.k else 0) by
        simpa using P.k_pos)

end Rates

end TelegraphElongation
