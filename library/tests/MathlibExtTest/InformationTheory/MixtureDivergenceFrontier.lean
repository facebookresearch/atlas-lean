/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MixtureDivergenceFrontier
import MathlibExt.InformationTheory.JensenShannonOneHot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the divergence frontier of two laws

* Two laws with disjoint supports, the point masses at $0$ and $1$: the divergence from the first
  to the mixture of weight $t$ is exactly $\log(1/t)$ for $0 < t < 1$.
* The laws $P = (1/2, 1/2, 0)$ and $Q = (0, 1/2, 1/2)$, which share the point $1$:
  - at $t = 1/2$ the divergence from $P$ is below $\log 2$;
  - the mixture of weight $1/2$ is strictly closer to $P$ than $Q$ is, since $Q$ is at most as
    far from $Q$;
  - some point of the segment dominates the point mass at $1$;
  - the divergence from $P$ decreases and the one from $Q$ increases from $t = 1/4$ to $3/4$;
  - the divergence from $P$ never vanishes below $t = 1$, since $P \ne Q$;
  - at $t = 1/2$ the two divergences sum to twice the Jensen–Shannon divergence in nats.

The examples with a variable weight assume the displayed range of $t$; the others have no
hypothesis.
-/

namespace MathlibExtTest.InformationTheory.MixtureDivergenceFrontier

open MeasureTheory _root_.InformationTheory MathlibExt.InformationTheory.MixtureDivergenceFrontier
open scoped ENNReal unitInterval

-- The point mass at `0` on `Fin 2`.
private noncomputable def δ₀ : PMF (Fin 2) := PMF.pure 0

-- The point mass at `1` on `Fin 2`.
private noncomputable def δ₁ : PMF (Fin 2) := PMF.pure 1

/-- Disjoint supports: the divergence from the first law to the mixture of weight $t$ is
$\log(1/t)$ for $0 < t < 1$. -/
example (t : I) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    klDiv δ₀.toMeasure (mixture t δ₀ δ₁).toMeasure = ENNReal.ofReal (Real.log (1 / t)) :=
  ((divergence_bounds δ₀ δ₁ t).2.2 ht0 ht1).2 fun a => by
    fin_cases a <;> simp [δ₀, δ₁, PMF.pure_apply]

-- The law $(1/2, 1/2, 0)$.
private noncomputable def P : PMF (Fin 3) :=
  PMF.ofFintype ![2⁻¹, 2⁻¹, 0] (by simp [Fin.sum_univ_three, ENNReal.inv_two_add_inv_two])

-- The law $(0, 1/2, 1/2)$.
private noncomputable def Q : PMF (Fin 3) :=
  PMF.ofFintype ![0, 2⁻¹, 2⁻¹] (by simp [Fin.sum_univ_three, ENNReal.inv_two_add_inv_two])

-- The weight $1/2$.
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- At $t = 1/2$ the divergence from $P$ is below $\log 2$, since $P$ and $Q$ share a point. -/
example : klDiv P.toMeasure (mixture half P Q).toMeasure < ENNReal.ofReal (Real.log 2) := by
  have h := divergence_bounds P Q half
  have h2 : (1 : ℝ) / (half : ℝ) = 2 := by simp [half]
  rw [h2] at h
  refine lt_of_le_of_ne (h.1 (by simp [half])) fun he => ?_
  have := (h.2.2 (by simp [half]) (by simp [half]; norm_num)).1 he 1
  simp [P, Q] at this

/-- The mixture of weight $1/2$ is strictly closer to $P$ than $Q$ is. -/
example : klDiv P.toMeasure (mixture half P Q).toMeasure < klDiv P.toMeasure Q.toMeasure := by
  by_contra hle
  have hQ : klDiv Q.toMeasure Q.toMeasure ≤ klDiv Q.toMeasure (mixture half P Q).toMeasure := by
    rw [klDiv_self]; exact zero_le
  have h := eq_mixture_of_le (by simp [half]) (by simp [half]; norm_num) P Q Q (not_lt.1 hle) hQ
  have := congrArg (fun R : PMF (Fin 3) => R 0) h
  simp [mixture, P, Q, half] at this

/-- Some point of the segment dominates the point mass at the shared point $1$. -/
example : ∃ t : I,
    klDiv P.toMeasure (mixture t P Q).toMeasure ≤ klDiv P.toMeasure (PMF.pure 1).toMeasure ∧
      klDiv Q.toMeasure (mixture t P Q).toMeasure ≤ klDiv Q.toMeasure (PMF.pure 1).toMeasure :=
  exists_mixture_le P Q _

/-- From $t = 1/4$ to $t = 3/4$ the divergence from $P$ decreases and the one from $Q$
increases. -/
example :
    let t : I := ⟨1 / 4, by norm_num, by norm_num⟩
    let s : I := ⟨3 / 4, by norm_num, by norm_num⟩
    klDiv P.toMeasure (mixture s P Q).toMeasure ≤ klDiv P.toMeasure (mixture t P Q).toMeasure ∧
      klDiv Q.toMeasure (mixture t P Q).toMeasure ≤ klDiv Q.toMeasure (mixture s P Q).toMeasure :=
  frontier_monotone P Q (show ((1 / 4 : ℝ)) ≤ 3 / 4 by norm_num)

/-- The divergence from $P$ to the mixtures never vanishes below $t = 1$. -/
example (t : I) (ht : (t : ℝ) < 1) : klDiv P.toMeasure (mixture t P Q).toMeasure ≠ 0 := by
  intro h
  have hPQ := (eq_iff_exists_zero P Q).1 ⟨t, ht, h⟩
  have := congrArg (fun R : PMF (Fin 3) => R 0) hPQ
  simp [P, Q] at this

/-- At $t = 1/2$ the two divergences sum to twice the Jensen–Shannon divergence in nats. -/
example : (klDiv P.toMeasure (mixture half P Q).toMeasure).toReal +
    (klDiv Q.toMeasure (mixture half P Q).toMeasure).toReal =
      2 * Real.log 2 * jensenShannonBits P Q := by
  have hm : mixture half P Q = midpointPMF P Q := by
    ext a
    simp only [mixture, midpointPMF, PMF.ofFintype_apply, half]
    have h : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h, add_mul, mul_comm, mul_comm (Q a)]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [hm, jensenShannonBits]
  field_simp

end MathlibExtTest.InformationTheory.MixtureDivergenceFrontier
