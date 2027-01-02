/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dense image of the odd-power sine map
-/

namespace Real

open Set

/-- The odd-power sine map on the real line. Its coordinates are $x \sin(x^m)$ for
$m = 1,3,\ldots,2n-1$, in that order.

Source: [B. Poonen, *Undecidable problems: a sampler* (arXiv:1204.0299v2, §9.1.3, p. 15,
paragraph immediately before Theorem 9.4, citing Denef and Lipshitz,
Lemma 3.2)][poonen2014undecidableProblemsSampler] (not read; unverified) -/
@[expose] public noncomputable def oddPowerSine (n : ℕ) (x : ℝ) (j : Fin n) : ℝ :=
  x * sin (x ^ (2 * j.val + 1))

-- Over the window for exponent 2n+1, each earlier coordinate moves by at most C(n)/a.
private theorem earlier_displacement (n r : ℕ) (hr : 1 ≤ r) (hrn : r < 2 * n)
    {a b : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) (hb : b ≤ a + 8 / a ^ (2 * n)) :
    |b * sin (b ^ r) - a * sin (a ^ r)| * a ≤ 8 * (1 + (2 * n : ℝ) * 2 ^ (2 * n)) := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  have h2 : b ≤ 2 * a := by
    have := div_le_self (by norm_num : (0 : ℝ) ≤ 8) (one_le_pow₀ ha1 (n := 2 * n))
    linarith
  have hd : |sin (b ^ r) - sin (a ^ r)| ≤ (b - a) * r * b ^ (r - 1) := by
    apply (abs_sin_sub_sin_le _ _).trans
    simpa only [abs_of_pos hb0, abs_of_pos ha0, max_eq_left hab,
      abs_of_nonneg (sub_nonneg.mpr hab)] using
        (abs_pow_sub_pow_le (a := b) (b := a) (n := r))
  have hc : a * (1 + a * r * b ^ (r - 1)) ≤
      a ^ (2 * n) * (1 + (2 * n : ℝ) * 2 ^ (2 * n)) := by
    have hp : a ^ 2 * b ^ (r - 1) ≤ a ^ (2 * n) * 2 ^ (2 * n) := by
      calc
        _ ≤ a ^ 2 * (2 * a) ^ (r - 1) := by gcongr
        _ = a ^ (2 + (r - 1)) * 2 ^ (r - 1) := by rw [mul_pow, pow_add]; ring
        _ ≤ _ := by gcongr <;> first | omega | norm_num
    have hpow : a ≤ a ^ (2 * n) := by
      simpa using pow_le_pow_right₀ ha1 (show 1 ≤ 2 * n by omega)
    have hr' : (r : ℝ) ≤ 2 * n := by exact_mod_cast hrn.le
    linarith only [hpow, mul_le_mul hr' hp (by positivity) (by positivity)]
  have ht : |b * sin (b ^ r) - a * sin (a ^ r)| ≤ (b - a) * (1 + a * r * b ^ (r - 1)) := by
    rw [show b * sin (b ^ r) - a * sin (a ^ r) =
      (b - a) * sin (b ^ r) + a * (sin (b ^ r) - sin (a ^ r)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab), abs_of_pos ha0]
    linarith only [mul_le_mul_of_nonneg_left hd ha0.le,
      mul_le_of_le_one_right (sub_nonneg.mpr hab) (abs_sin_le_one (b ^ r))]
  apply (mul_le_mul_of_nonneg_right ht ha0.le).trans
  rw [mul_assoc, mul_comm _ a]
  apply (mul_le_mul (show b - a ≤ 8 / a ^ (2 * n) by linarith) hc
    (by positivity) (by positivity)).trans
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : a ^ (2 * n) ≠ 0)]

-- The phase traverses a full period, so the new coordinate takes both signs
-- at magnitudes at least a, possibly in either order.
private theorem attain_last (n : ℕ) (a t : ℝ) (ha : 8 ≤ a) (ht : |t| ≤ a) :
    ∃ b ∈ Icc a (a + 8 / a ^ (2 * n)), b * sin (b ^ (2 * n + 1)) = t := by
  have hp : 0 < a := by linarith
  let d := a + 8 / a ^ (2 * n)
  have had : a ≤ d := le_add_of_nonneg_right (by positivity)
  have turn : a ^ (2 * n + 1) + 2 * π ≤ d ^ (2 * n + 1) := by
    rw [pow_succ, pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le had (2 * n))
      (hp.le.trans had))
    unfold d
    rw [mul_add, mul_div_cancel₀ _ (by positivity : a ^ (2 * n) ≠ 0)]
    linarith [pi_lt_d2]
  have phase (u : ℝ) : ∃ b ∈ Icc a d, sin (b ^ (2 * n + 1)) = sin u := by
    obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico
      (show (0 : ℝ) < 2 * π by positivity) u (a ^ (2 * n + 1))
    rw [zsmul_eq_mul] at hk
    obtain ⟨b, hb, he⟩ := intermediate_value_Icc had
      (continuous_id.pow (2 * n + 1)).continuousOn ⟨hk.1, hk.2.le.trans turn⟩
    exact ⟨b, hb, by rw [← sin_sub_int_mul_two_pi u k, ← he]; rfl⟩
  obtain ⟨u, hu, eu⟩ := phase (-(π / 2))
  obtain ⟨v, hv, ev⟩ := phase (π / 2)
  have hc : Continuous (fun x : ℝ => x * sin (x ^ (2 * n + 1))) :=
    continuous_id.mul (continuous_sin.comp (continuous_id.pow _))
  apply isPreconnected_Icc.intermediate_value hu hv hc.continuousOn
  rw [mem_Icc, eu, ev, sin_neg, sin_pi_div_two, mul_neg_one, mul_one]
  exact ⟨(neg_le_neg hu.1).trans (abs_le.mp ht).1, (abs_le.mp ht).2.trans hv.1⟩

-- Approximation arbitrarily far to the right lets the next induction step use
-- as small a perturbation of the preceding coordinates as necessary.
private theorem approximate_oddPowerSine (n : ℕ) (y : Fin n → ℝ) (ε B : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, B < x ∧ ∀ j, |oddPowerSine n x j - y j| < ε := by
  induction n generalizing ε B with
  | zero => exact ⟨B + 1, by linarith, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let C : ℝ := 8 * (1 + (2 * n : ℝ) * 2 ^ (2 * n))
    have he : 0 < ε / 2 := by linarith
    obtain ⟨a, ha, h⟩ := ih (fun j => y j.castSucc) (ε / 2)
      (max (max B 8) (max |y (Fin.last n)| (C / (ε / 2)))) he
    simp only [max_lt_iff] at ha
    obtain ⟨b, hb, ht⟩ := attain_last n a (y (Fin.last n)) ha.1.2.le ha.2.1.le
    refine ⟨b, ha.1.1.trans_le hb.1, ?_⟩
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change |b * sin (b ^ (2 * n + 1)) - y (Fin.last n)| < ε
      rwa [ht, sub_self, abs_zero]
    · have hd : |oddPowerSine (n + 1) b i.castSucc - oddPowerSine n a i| < ε / 2 := by
        apply lt_of_mul_lt_mul_right _ (show 0 ≤ a by linarith [ha.1.2])
        have hc : C < ε / 2 * a := by
          rw [mul_comm]
          exact (div_lt_iff₀ he).mp ha.2.2
        exact (earlier_displacement n (2 * i.val + 1) (by omega) (by omega)
          ha.1.2.le hb.1 hb.2).trans_lt hc
      apply (abs_sub_le _ (oddPowerSine n a i) _).trans_lt
      exact (add_lt_add hd (h i)).trans_eq (add_halves ε)

/-- For every positive integer $n$, the image of the odd-power sine map meets every
nonempty open set in $ℝ^n$ with its Euclidean topology. The positivity hypothesis is
kept as in the statement, although the approximation also holds for the empty tuple.

Source: [B. Poonen, *Undecidable problems: a sampler* (arXiv:1204.0299v2, §9.1.3, p. 15,
paragraph immediately before Theorem 9.4, citing Denef and Lipshitz,
Lemma 3.2)][poonen2014undecidableProblemsSampler] (not read; unverified) -/
public theorem denseRange_oddPowerSine (n : ℕ) (_hn : 0 < n) :
    DenseRange (oddPowerSine n) := by
  rw [Metric.denseRange_iff]
  intro y ε hε
  obtain ⟨x, _, hx⟩ := approximate_oddPowerSine n y ε 0 hε
  refine ⟨x, ?_⟩
  rw [dist_comm, dist_pi_lt_iff hε]
  simpa only [Real.dist_eq] using hx

end Real
