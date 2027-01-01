/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.CooperativeParasiteInvasion
import Domains.Biology.PopulationGenetics.Haldane
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the invasion threshold of cooperative parasites

The host graphs have `n + 1` hosts of degree `deg n = 2 * ⌊√(n + 1)⌋`, so the degree is even,
positive and of order `(n + 1) ^ (1 / 2)`. A single parasite infects a host with probability
`rate x v = x / (v + 1)`, so `rate x (v n) * v n → x`. The tests apply
`WantedExt.Biology.CooperativeParasiteInvasionWanted.tendsto_invasionProb` in each regime:

* with `⌊√⌊√⌊√(n + 1)⌋⌋⌋` offspring, far fewer than `√(deg n)`, invasion fails;
* with `⌊c * √(deg n)⌋` offspring, invasion fails for `c = 1`, `x = 1 / 4` (offspring mean `3 / 4`),
  and has a positive limiting probability, the same for every fraction, for `c = 2`, `x = 1 / 2`
  (offspring mean `5 / 2`);
* with `deg n` offspring, far more than `√(deg n)`, every host is infected with probability tending
  to one.
-/

open Filter Topology ProbabilityTheory
open scoped NNReal

namespace DomainsTest.Biology.Epidemiology.CooperativeParasiteInvasion

open WantedExt.Biology.CooperativeParasiteInvasionWanted

/-- The degree of the host graph with `n + 1` hosts. -/
def deg (n : ℕ) : ℕ := 2 * Nat.sqrt (n + 1)

/-- The probability that a single parasite infects a host, for `v` offspring. -/
noncomputable def rate (x : ℝ≥0) (hx : x ≤ 1) (v : ℕ) : unitInterval :=
  ⟨x / (v + 1), by positivity, by
    have h : (x : ℝ) ≤ 1 := by exact_mod_cast hx
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) v]⟩

theorem deg_pos (n : ℕ) : 0 < deg n :=
  Nat.mul_pos two_pos (Nat.sqrt_pos.2 n.succ_pos)

theorem deg_even (n : ℕ) : Even ((n + 1) * deg n) := (even_two_mul _).mul_left _

theorem tendsto_natSqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (b * b)).mono fun _ h => Nat.le_sqrt.2 h

theorem tendsto_natSqrt_succ : Tendsto (fun n => Nat.sqrt (n + 1)) atTop atTop :=
  tendsto_natSqrt.comp (tendsto_add_atTop_nat 1)

theorem tendsto_deg : Tendsto deg atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ two_pos) tendsto_natSqrt_succ

theorem tendsto_sqrt_deg : Tendsto (fun n => Real.sqrt (deg n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_deg)

theorem isTheta_deg : Asymptotics.IsTheta atTop (fun n => (deg n : ℝ))
    (fun n => ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
  simp_rw [← Real.sqrt_eq_rpow]
  refine ⟨Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_),
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)⟩
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), deg,
      Nat.cast_mul, Nat.cast_ofNat]
    linarith [Real.nat_sqrt_le_real_sqrt (a := n + 1)]
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), deg,
      Nat.cast_mul, Nat.cast_ofNat, one_mul]
    have h1 : (1 : ℝ) ≤ Nat.sqrt (n + 1) := by exact_mod_cast Nat.sqrt_pos.2 n.succ_pos
    linarith [Real.real_sqrt_le_nat_sqrt_succ (a := n + 1)]

theorem tendsto_rate {x : ℝ≥0} (hx : x ≤ 1) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    Tendsto (fun n => (rate x hx (v n) : ℝ) * v n) atTop (𝓝 (x : ℝ)) := by
  have h := ((tendsto_natCast_div_add_atTop (1 : ℝ)).comp hv).const_mul (x : ℝ)
  rw [mul_one] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, rate]
  ring

/-! ### Few offspring -/

/-- Far fewer offspring than the square root of the degree. -/
def few (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt (n + 1)))

theorem tendsto_few : Tendsto few atTop atTop :=
  tendsto_natSqrt.comp (tendsto_natSqrt.comp tendsto_natSqrt_succ)

theorem few_sq_le (n : ℕ) : (few n : ℝ) ^ 2 ≤ Real.sqrt (deg n) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : few n * few n ≤ Nat.sqrt (Nat.sqrt (n + 1)) := Nat.sqrt_le _
  have h2 : (few n * few n) * (few n * few n) ≤ deg n :=
    (Nat.mul_le_mul h1 h1).trans ((Nat.sqrt_le _).trans (Nat.le_mul_of_pos_left _ two_pos))
  calc ((few n : ℝ) ^ 2) ^ 2 = ((few n * few n) * (few n * few n) : ℕ) := by push_cast; ring
    _ ≤ deg n := by exact_mod_cast h2

theorem few_isLittleO : Asymptotics.IsLittleO atTop (fun n => (few n : ℝ))
    (fun n => Real.sqrt (deg n)) := by
  refine Asymptotics.IsLittleO.trans_isBigO (g := fun n => (few n : ℝ) ^ 2) ?_
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_))
  · have h := (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two).comp_tendsto
      (tendsto_natCast_atTop_atTop.comp tendsto_few)
    simpa [Function.comp_def] using h
  · rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
    exact few_sq_le n

/-- Even the critical rate `x = 1` does not help: half of the hosts are not reached. -/
theorem few_offspring_fail :
    Tendsto (fun n => invasionProb (deg n) (few n) (rate 1 le_rfl (few n)) (Fin.last n) (1 / 2))
      atTop (𝓝 0) :=
  (tendsto_invasionProb deg few (fun n => rate 1 le_rfl (few n)) Fin.last (1 / 2) 1 deg_pos
    deg_even (by norm_num) le_rfl isTheta_deg tendsto_few (tendsto_rate le_rfl tendsto_few)).1
    few_isLittleO (1 / 2) (by norm_num) (by norm_num)

/-! ### Offspring numbers of the order of the square root of the degree -/

/-- About `c * √(deg n)` offspring. -/
noncomputable def crit (c : ℝ≥0) (n : ℕ) : ℕ := ⌊(c : ℝ) * Real.sqrt (deg n)⌋₊

theorem tendsto_crit {c : ℝ≥0} (hc : 0 < c) : Tendsto (crit c) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_sqrt_deg.const_mul_atTop (NNReal.coe_pos.2 hc))

theorem crit_isEquivalent {c : ℝ≥0} (hc : 0 < c) :
    Asymptotics.IsEquivalent atTop (fun n => (crit c n : ℝ))
      (fun n => (c : ℝ) * Real.sqrt (deg n)) :=
  Asymptotics.isEquivalent_nat_floor.comp_tendsto
    (tendsto_sqrt_deg.const_mul_atTop (NNReal.coe_pos.2 hc))

/-- The second regime of the threshold theorem for the degrees `deg n`. -/
theorem crit_limits {c x : ℝ≥0} (hc : 0 < c) (hx : x ≤ 1) :
    (∀ u : ℝ, 0 < u → u ≤ 1 →
      Tendsto (fun n => invasionProb (deg n) (crit c n) (rate x hx (crit c n)) (Fin.last n) u) atTop
        (𝓝 (1 - MathlibExt.Probability.GaltonWatson.extinctionProb
          (poissonMeasure (c ^ 2 / 2 + x))))) ∧
    (c ^ 2 / 2 + x ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      Tendsto (fun n => invasionProb (deg n) (crit c n) (rate x hx (crit c n)) (Fin.last n) u) atTop
        (𝓝 0)) := by
  have h := (tendsto_invasionProb deg (crit c) (fun n => rate x hx (crit c n)) Fin.last (1 / 2) x
    deg_pos deg_even (by norm_num) hx isTheta_deg (tendsto_crit hc)
    (tendsto_rate hx (tendsto_crit hc))).2.1 c hc (crit_isEquivalent hc)
  exact ⟨h.1, fun hm => (h.2 hm).2⟩

/-- For `c = 1` and `x = 1 / 4` the offspring mean is `3 / 4`: invasion of a tenth of the hosts
fails. -/
theorem subcritical_fail (hx : (1 / 4 : ℝ≥0) ≤ 1) :
    Tendsto (fun n => invasionProb (deg n) (crit 1 n) (rate (1 / 4) hx (crit 1 n)) (Fin.last n)
      (1 / 10)) atTop (𝓝 0) :=
  ((crit_limits one_pos hx).2 (by
    rw [← NNReal.coe_le_coe]
    norm_num)) (1 / 10) (by norm_num) (by norm_num)

/-- A Galton–Watson process with Poisson offspring of mean `5 / 2` survives with positive
probability. -/
theorem survival_pos : 0 < 1 - MathlibExt.Probability.GaltonWatson.extinctionProb
    (poissonMeasure ((2 : ℝ≥0) ^ 2 / 2 + 1 / 2)) := by
  set m : ℝ≥0 := 2 ^ 2 / 2 + 1 / 2 with hm
  have hm1 : 1 < m := by
    rw [hm, ← NNReal.coe_lt_coe]
    norm_num
  have h1 : poissonMeasure m {1} ≠ 1 := by
    intro h
    have h2 : (poissonMeasure m).real {1} = 1 := by
      rw [MeasureTheory.measureReal_def, h, ENNReal.toReal_one]
    rw [poissonMeasure_real_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      Real.exp_neg, inv_mul_eq_div, div_eq_one_iff_eq (Real.exp_pos _).ne'] at h2
    linarith [Real.add_one_le_exp (m : ℝ)]
  have hle := (MathlibExt.Probability.GaltonWatson.isLeast_extinctionProb (poissonMeasure m)).1.1.2
  have hne : MathlibExt.Probability.GaltonWatson.extinctionProb (poissonMeasure m) ≠ 1 := by
    rw [Ne, MathlibExt.Probability.GaltonWatson.extinctionProb_eq_one_iff _ h1,
      MathlibExt.Biology.PopulationGenetics.Haldane.mean_poissonMeasure, not_le]
    exact_mod_cast hm1
  exact sub_pos.2 (lt_of_le_of_ne hle hne)

/-- For `c = 2` and `x = 1 / 2` a hundredth of the hosts and all hosts are infected with the same
positive limiting probability. -/
theorem supercritical_invasion (hx : (1 / 2 : ℝ≥0) ≤ 1) :
    ∃ p : ℝ, 0 < p ∧
      Tendsto (fun n => invasionProb (deg n) (crit 2 n) (rate (1 / 2) hx (crit 2 n)) (Fin.last n)
        (1 / 100)) atTop (𝓝 p) ∧
      Tendsto (fun n => invasionProb (deg n) (crit 2 n) (rate (1 / 2) hx (crit 2 n)) (Fin.last n)
        1) atTop (𝓝 p) :=
  ⟨_, survival_pos, (crit_limits two_pos hx).1 (1 / 100) (by norm_num) (by norm_num),
    (crit_limits two_pos hx).1 1 one_pos le_rfl⟩

/-! ### Many offspring -/

theorem deg_isLittleO : Asymptotics.IsLittleO atTop (fun n => Real.sqrt (deg n))
    (fun n => (deg n : ℝ)) := by
  have h := (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two).comp_tendsto
    tendsto_sqrt_deg
  simpa [Function.comp_def, Real.sq_sqrt] using h

/-- With as many offspring as half-edges at a host, every host is infected, even if a single
parasite never infects a host. -/
theorem many_offspring_invade :
    Tendsto (fun n => invasionProb (deg n) (deg n) (rate 0 zero_le_one (deg n)) (Fin.last n) 1)
      atTop (𝓝 1) :=
  (tendsto_invasionProb deg deg (fun n => rate 0 zero_le_one (deg n)) Fin.last (1 / 2) 0 deg_pos
    deg_even (by norm_num) zero_le_one isTheta_deg tendsto_deg
    (tendsto_rate zero_le_one tendsto_deg)).2.2 deg_isLittleO

end DomainsTest.Biology.Epidemiology.CooperativeParasiteInvasion
