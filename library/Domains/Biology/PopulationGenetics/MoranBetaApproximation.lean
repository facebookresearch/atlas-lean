/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import MathlibExt.Analysis.Convex.NewtonMinimization
import MathlibExt.Analysis.SpecialFunctions.Bernstein.Voronovskaya
import MathlibExt.MeasureTheory.Function.LipschitzIffAbsContBoundedDeriv
import MathlibExt.Probability.Distributions.BetaVariance
import MathlibExt.Probability.Distributions.BetaMoments
import MathlibExt.Probability.Distributions.BetaMeasurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Beta approximation of the two-allele Moran stationary law

This module defines Ewens' two-allele Moran chain on `{0, …, 2n}`
(`WantedExt.Biology.MoranBetaApproximationWanted.moranDown`,
`WantedExt.Biology.MoranBetaApproximationWanted.moranUp`,
`WantedExt.Biology.MoranBetaApproximationWanted.moranStep`), its stationarity predicate
`WantedExt.Biology.MoranBetaApproximationWanted.moranStationary`, the law
`WantedExt.Biology.MoranBetaApproximationWanted.lawW` of `W = I/(2n)`, the smooth metric
`WantedExt.Biology.MoranBetaApproximationWanted.smoothDist2` over the test class
`WantedExt.Biology.MoranBetaApproximationWanted.memSmoothTest`, and the constants
`WantedExt.Biology.MoranBetaApproximationWanted.doblerBetaConst` and
`WantedExt.Biology.MoranBetaApproximationWanted.moranBetaConst`.

## Main results

* `WantedExt.Biology.MoranBetaApproximationWanted.moran_beta_approximation_rate`: under the
  scaling `v = a/(2n)`, `u = b/(2n)` with `0 < a ≤ 2n` and `0 < b ≤ 2n`, a stationary
  probability law gives `E[W] = a/(a+b)`, the stated variance of `W`, and
  `ab/(4n(a+b)(1+a+b)^2) ≤ d₂(W, Beta(a,b)) ≤ K(a,b)/n`.

## Proof outline

Stationarity applied to the first two powers gives the mean and the variance. A test function
equal to `x^2/2` on `[0,1]` gives the lower bound. For the upper bound, `W` is compared with the
beta-binomial law on `{0, …, 2n}`: the solution of its discrete Poisson equation has second
differences bounded by a maximum principle, giving an error of at most `1/(16n)`, and Bernstein
sampling of a test function against `Beta(a,b)` gives another `1/(16n)`; finally
`1/6 ≤ K(a,b)`.

## References

* J. Fulman, "Beta approximation for the two alleles Moran model by Stein's method",
  Statistics and Probability Letters 208 (2024), 110051.
-/

@[expose] public section

namespace WantedExt.Biology.MoranBetaApproximationWanted

open MeasureTheory ProbabilityTheory

/-- Downward transition probability `p(i,i-1) = (i(2n-i)(1-v) + u·i^2)/(2n)^2` of Ewens' two-allele
Moran chain on `{0, …, 2n}`, counting copies of one allele, with mutation probabilities `u` (away
from it) and `v` (toward it), for `0 ≤ u, v ≤ 1` (Ewens, as in Fulman (2024)). At `i = 0` the
formula gives `0`, as there is no state below `0`. -/
noncomputable def moranDown (n : ℕ) (u v : ℝ) (i : Fin (2 * n + 1)) : ℝ :=
  ((i : ℝ) * (2 * (n : ℝ) - (i : ℝ)) * (1 - v) + u * (i : ℝ) ^ 2)
    / (2 * (n : ℝ)) ^ 2

/-- Upward transition probability `p(i,i+1) = (i(2n-i)(1-u) + v·(2n-i)^2)/(2n)^2` of Ewens'
two-allele Moran chain, with mutation probabilities `u` and `v` for `0 ≤ u, v ≤ 1` (Ewens, as in
Fulman (2024)). At `i = 2n` the formula gives `0`, as there is no state above `2n`. -/
noncomputable def moranUp (n : ℕ) (u v : ℝ) (i : Fin (2 * n + 1)) : ℝ :=
  ((i : ℝ) * (2 * (n : ℝ) - (i : ℝ)) * (1 - u)
    + v * (2 * (n : ℝ) - (i : ℝ)) ^ 2) / (2 * (n : ℝ)) ^ 2

/-- One-step transition probability `p(i,j)` of Ewens' two-allele Moran chain, with mutation
probabilities `u` and `v` for `0 ≤ u, v ≤ 1` (Ewens, as in Fulman (2024)): `moranDown` one step
below `i`, `moranUp` one step above `i`, `1 - p(i,i-1) - p(i,i+1)` at `i` itself, and `0` elsewhere,
so rows sum to one by construction. -/
noncomputable def moranStep (n : ℕ) (u v : ℝ) (i j : Fin (2 * n + 1)) : ℝ :=
  if (j : ℕ) + 1 = (i : ℕ) then moranDown n u v i
  else if (i : ℕ) + 1 = (j : ℕ) then moranUp n u v i
  else if j = i then 1 - moranDown n u v i - moranUp n u v i
  else 0

/-- Stationarity of a finite measure `π` under one step of Ewens' two-allele Moran chain, with
mutation probabilities `u` and `v` for `0 ≤ u, v ≤ 1` (Ewens, as in Fulman (2024)): for every `j`,
`∑ i, π({i}) p(i,j) = π({j})`. -/
def moranStationary (n : ℕ) (u v : ℝ) (π : Measure (Fin (2 * n + 1))) : Prop :=
  ∀ j, ∑ i, π.real {i} * moranStep n u v i j = π.real {j}

/-- The law of `W = I/(2n)` for `I ~ π`, the pushforward of `π` under `i ↦ i/(2n)`. -/
noncomputable def lawW (n : ℕ) (π : Measure (Fin (2 * n + 1))) : Measure ℝ :=
  π.map fun (i : Fin (2 * n + 1)) => (i : ℝ) / (2 * (n : ℝ))

/-- Membership in the Stein test-function class `H₂`: `h` is differentiable on `ℝ` with Lipschitz
continuous derivative, and the essential-supremum norms of `h'` and `h''` are at most `1`. Since
`h'` is Lipschitz, `h''` exists Lebesgue almost everywhere; `h''` is taken to be `0` where it does
not exist. -/
def memSmoothTest (h : ℝ → ℝ) : Prop :=
  Differentiable ℝ h ∧
  (∃ L, LipschitzWith L (deriv h)) ∧
  (∀ᵐ x ∂(volume : Measure ℝ), ‖deriv h x‖ ≤ 1) ∧
  (∀ᵐ x ∂(volume : Measure ℝ), ‖deriv (deriv h) x‖ ≤ 1)

/-- The smooth (`d₂`) metric `d₂(μ,ν) = sup_{h ∈ H₂} |∫ h dμ - ∫ h dν|`. Fulman (2024), following
Döbler and Peccati, defines `d₂(X,Y) = sup_{h ∈ H₂} |E h(X) - E h(Y)|` for random variables `X` and
`Y`. Here the supremum is taken in the reals, with value `0` when the set is unbounded above, and
the integral of a non-integrable `h` is `0`. -/
noncomputable def smoothDist2 (μ ν : Measure ℝ) : ℝ :=
  sSup ((fun h : ℝ → ℝ => |∫ x, h x ∂μ - ∫ x, h x ∂ν|) '' {h | memSmoothTest h})

/-- Döbler's Beta–Stein constant `C(a,b)` (Döbler (2015), Theorem 4.4, as specialised in Fulman
(2024), Theorem 2.1): `4` for `a = b` with `0 < a < 1`, `2a√π·Γ(a)/Γ(a+1/2)` for `a = b` with
`a ≥ 1`, and for `a ≠ b` the value `2(a+b)` times `Γ(a)Γ(b)/Γ(a+b)` if `a, b ≤ 1`, `a⁻¹` if
`a ≤ 1 < b`, `b⁻¹` if `b ≤ 1 < a`, and `a⁻¹b⁻¹·Γ(a+b)/(Γ(a)Γ(b))` if `a, b > 1`. For `a, b > 0`
every case agrees with the source; for `a = b ≤ 0` the value is `0`. -/
noncomputable def doblerBetaConst (a b : ℝ) : ℝ :=
  if a = b then
    if 0 < a ∧ a < 1 then 4
    else if 1 ≤ a then
      2 * a * Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2)
    else 0
  else
    2 * (a + b) *
      (if a ≤ 1 ∧ b ≤ 1 then Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)
        else if a ≤ 1 ∧ 1 < b then a⁻¹
        else if 1 < a ∧ b ≤ 1 then b⁻¹
        else a⁻¹ * b⁻¹ * (Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b)))

/-- The explicit constant `K(a,b) = ((9a+6b)·C(a,b) + C(a+1,b+1) + (a+b)·C(a+1,b+1)·C(a,b))/12` with
Döbler's Beta–Stein constants, which bounds `n·d₂(W, Beta(a,b))` from above (Fulman, Theorem 1.1;
see `moran_beta_approximation_rate`). -/
noncomputable def moranBetaConst (a b : ℝ) : ℝ :=
  ((9 * a + 6 * b) * doblerBetaConst a b + doblerBetaConst (a + 1) (b + 1)
    + (a + b) * doblerBetaConst (a + 1) (b + 1) * doblerBetaConst a b) / 12

private lemma step_apply (n : ℕ) (u v : ℝ) (i : Fin (2 * n + 1)) (f : ℝ → ℝ) :
    ∑ j, moranStep n u v i j * f j =
      f i + moranDown n u v i * (f (i - 1 : ℝ) - f i) +
        moranUp n u v i * (f (i + 1 : ℝ) - f i) := by
  classical
  let lo : Fin (2 * n + 1) := ⟨i.val - 1, by omega⟩
  let hi : Fin (2 * n + 1) := ⟨min (i.val + 1) (2 * n), by omega⟩
  have hlo (j : Fin (2 * n + 1)) :
      (if j.val + 1 = i.val then moranDown n u v i * f j else 0) =
        if j = lo then moranDown n u v i * f ((i : ℝ) - 1) else 0 := by
    by_cases hz : i.val = 0
    · simp [moranDown, hz]
    · have he : j.val + 1 = i.val ↔ j = lo := by
        rw [Fin.ext_iff]; dsimp [lo]; omega
      by_cases hj : j = lo
      · subst j
        simp [he, lo, Nat.cast_sub (show 1 ≤ i.val by omega)]
      · simp [he, hj]
  have hhi (j : Fin (2 * n + 1)) :
      (if i.val + 1 = j.val then moranUp n u v i * f j else 0) =
        if j = hi then moranUp n u v i * f ((i : ℝ) + 1) else 0 := by
    by_cases hz : i.val = 2 * n
    · simp [moranUp, hz]
    · have hm : i.val + 1 ≤ 2 * n := by omega
      have he : i.val + 1 = j.val ↔ j = hi := by
        rw [Fin.ext_iff]; dsimp [hi]; omega
      by_cases hj : j = hi
      · subst j
        simp [hi, min_eq_left hm]
      · simp [he, hj]
  have hsplit (j : Fin (2 * n + 1)) :
      moranStep n u v i j * f j =
        (if j.val + 1 = i.val then moranDown n u v i * f j else 0) +
        (if i.val + 1 = j.val then moranUp n u v i * f j else 0) +
        (if j = i then (1 - moranDown n u v i - moranUp n u v i) * f i else 0) := by
    unfold moranStep
    split_ifs <;> first | subst j; simp_all | omega | simp_all
  simp_rw [hsplit, hlo, hhi, Finset.sum_add_distrib]
  simp
  ring

private lemma generator_integral {n : ℕ} {a b : ℝ} {π : Measure (Fin (2 * n + 1))}
    [IsProbabilityMeasure π] (hN : 0 < 2 * (n : ℝ))
    (hs : moranStationary n (b / (2 * n)) (a / (2 * n)) π) (f : ℝ → ℝ) :
    let N := 2 * (n : ℝ)
    let c := 1 - (a + b) / N
    ∫ i, ((N - i) * (a + c * i) * (f (i + 1) - f i) +
      i * (b + c * (N - i)) * (f (i - 1) - f i)) ∂π = 0 := by
  intro N c
  let u := b / N
  let v := a / N
  have hsum : ∑ i, π.real {i} * (∑ j, moranStep n u v i j * f j) =
      ∑ j, π.real {j} * f j := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * f j) (hs j)
  have hdiff : ∑ i, π.real {i} * ((∑ j, moranStep n u v i j * f j) - f i) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsum, sub_self]
  rw [integral_fintype .of_finite, ← mul_zero (N ^ 2), ← hdiff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [step_apply]
  simp only [smul_eq_mul, moranDown, moranUp, u, v, c, N]
  have hn : (n : ℝ) ≠ 0 := by intro h; simp [h] at hN
  field_simp [hn]
  ring

private lemma stationary_moments {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha2 : a ≤ 2 * (n : ℝ)) {π : Measure (Fin (2 * n + 1))} [IsProbabilityMeasure π]
    (hs : moranStationary n (b / (2 * n)) (a / (2 * n)) π) :
    let N := 2 * (n : ℝ)
    let X := fun i : Fin (2 * n + 1) => (i : ℝ) / N
    (∫ i, X i ∂π) = a / (a + b) ∧
      variance X π = N * a * b / ((a + b) ^ 2 * (N + (a + b) * (N - 1))) := by
  intro N X
  have hN : 0 < N := ha.trans_le ha2
  have hn : 0 < n := by by_contra! hz; simp [N, Nat.eq_zero_of_le_zero hz] at hN
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [N]
    linarith
  have hspos := add_pos ha hb
  let s := a + b
  let D := N + s * (N - 1)
  have hD : 0 < D := add_pos_of_pos_of_nonneg hN (mul_nonneg hspos.le (sub_nonneg.mpr hN1))
  let E := ∫ i, X i ∂π
  let Q := ∫ i, X i ^ 2 ∂π
  have hi (g : Fin (2 * n + 1) → ℝ) : Integrable g π := .of_finite
  have hm := generator_integral hN hs (fun x => x / N)
  have hq := generator_integral hN hs (fun x => (x / N) ^ 2)
  change (∫ i, _ ∂π) = 0 at hm hq
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hm' : a - s * E = 0 := by
    rw [← hm]
    dsimp only [E]
    calc
      _ = ∫ i, a - s * X i ∂π := by rw [integral_sub (hi _) (hi _), integral_const_mul]; simp
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with i
        dsimp [X, s, N]
        field_simp [hn']
        ring
  have hq' : (2 * N * (a + 1) - 3 * a - b) * E + a - 2 * D * Q = 0 := by
    rw [← mul_zero N, ← hq]
    dsimp only [E, Q]
    calc
      _ = ∫ i, (2 * N * (a + 1) - 3 * a - b) * X i + a - 2 * D * X i ^ 2 ∂π := by
        rw [integral_sub (hi _) (hi _), integral_add (hi _) (hi _), integral_const_mul,
          integral_const_mul]; simp
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with i
        dsimp [X, s, D, N]
        field_simp [hn']
        ring
  have hmE : E = a / s := (eq_div_iff hspos.ne').mpr (by linarith)
  refine ⟨hmE, ?_⟩
  rw [variance_eq_sub (.of_discrete : MemLp X 2 π)]
  change Q - E ^ 2 = N * a * b / (s ^ 2 * D)
  have hQ : Q = ((2 * N * (a + 1) - 3 * a - b) * E + a) / (2 * D) :=
    (eq_div_iff (by positivity)).mpr (by linarith)
  rw [hQ, hmE]
  have hs0 : s ≠ 0 := hspos.ne'
  field_simp [hs0, hD.ne']
  dsimp only [D, s]
  ring

private lemma quadratic_test :
    ∃ h, memSmoothTest h ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, h x = x ^ 2 / 2 := by
  let g (x : ℝ) := min (max x 0) 1
  have hg : LipschitzWith 1 g := (LipschitzWith.id.max_const 0).min_const 1
  let h (x : ℝ) := ∫ t in 0..x, g t
  have hd (x : ℝ) : HasDerivAt h (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have he : deriv h = g := funext fun x => (hd x).deriv
  refine ⟨h, ⟨fun x => (hd x).differentiableAt, ⟨1, he ▸ hg⟩, ?_, ?_⟩, ?_⟩
  · rw [he]
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by dsimp [g]; grind, min_le_right _ _⟩
  · rw [he]
    exact ae_of_all _ fun _ => norm_deriv_le_of_lipschitz hg
  · intro x hx
    calc
      h x = ∫ t in 0..x, t := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hx.1]
        exact fun t ht => by simp [g, max_eq_left ht.1, min_eq_left (ht.2.trans hx.2)]
      _ = _ := by rw [integral_id]; ring

private lemma lower_of_bounded {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha2 : a ≤ 2 * (n : ℝ)) {π : Measure (Fin (2 * n + 1))} [IsProbabilityMeasure π]
    (hs : moranStationary n (b / (2 * n)) (a / (2 * n)) π)
    (hbounded : BddAbove ((fun h : ℝ → ℝ =>
      |∫ x, h x ∂lawW n π - ∫ x, h x ∂betaMeasure a b|) '' {h | memSmoothTest h})) :
    a * b / (4 * n * (a + b) * (1 + a + b) ^ 2) ≤ smoothDist2 (lawW n π) (betaMeasure a b) := by
  obtain ⟨h, hh, hval⟩ := quadratic_test
  obtain ⟨hm, hv⟩ := stationary_moments ha hb ha2 hs
  let N := 2 * (n : ℝ)
  let X := fun i : Fin (2 * n + 1) => (i : ℝ) / N
  have hN : 0 < N := ha.trans_le ha2
  have hn : 0 < n := by by_contra! hz; simp [N, Nat.eq_zero_of_le_zero hz] at hN
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [N]
    linarith
  have hX (i) : X i ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).mpr ?_⟩
    dsimp [N]
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hπ : ∫ x, h x ∂lawW n π = (∫ i, X i ^ 2 ∂π) / 2 := by
    rw [lawW, integral_map (measurable_of_finite _).aemeasurable
      hh.1.continuous.aestronglyMeasurable]
    change (∫ i, h (X i) ∂π) = _
    simp_rw [hval _ (hX _), integral_div]
  have hβ : ∫ x, h x ∂betaMeasure a b = (a * (a + 1) / ((a + b) * (a + b + 1))) / 2 := by
    rw [← integral_sq_betaMeasure ha hb, ← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_mem_Ioo_betaMeasure a b] with x hx
    exact hval x ⟨hx.1.le, hx.2.le⟩
  change variance X π = _ at hv
  rw [variance_eq_sub (.of_discrete : MemLp X 2 π)] at hv
  change (∫ i, X i ∂π) = _ at hm
  rw [hm] at hv
  have htest : |∫ x, h x ∂lawW n π - ∫ x, h x ∂betaMeasure a b| ≤
      smoothDist2 (lawW n π) (betaMeasure a b) := le_csSup hbounded ⟨h, hh, rfl⟩
  rw [hπ, hβ] at htest
  apply le_trans _ ((le_abs_self _).trans htest)
  let s := a + b
  let D := N + s * (N - 1)
  have hs' : 0 < s := add_pos ha hb
  have hD : 0 < D := add_pos_of_pos_of_nonneg hN (mul_nonneg hs'.le (sub_nonneg.mpr hN1))
  have hsq : ∫ i, X i ^ 2 ∂π = N * a * b / (s ^ 2 * D) + (a / s) ^ 2 :=
    (sub_eq_iff_eq_add.mp hv)
  rw [hsq]
  have he : (N * a * b / (s ^ 2 * D) + (a / s) ^ 2) / 2 -
      a * (a + 1) / (s * (s + 1)) / 2 = a * b / (2 * s * (s + 1) * D) := by
    field_simp [hs'.ne', hD.ne', (show 0 < s + 1 by positivity).ne']
    dsimp [s, D]
    ring
  rw [he]
  apply div_le_div_of_nonneg_left (mul_nonneg ha.le hb.le) (by positivity)
  have hle : D ≤ N * (s + 1) := by dsimp [D]; nlinarith
  calc
    2 * s * (s + 1) * D ≤ 2 * s * (s + 1) * (N * (s + 1)) := by gcongr
    _ = _ := by dsimp [s, N]; ring

open MathlibExt.MeasureTheory.LipschitzIffAbsContBoundedDerivWanted in
private lemma smooth_remainder {h : ℝ → ℝ} (hh : memSmoothTest h) (x y : ℝ) :
    |h y - h x - deriv h x * (y - x)| ≤ (y - x) ^ 2 / 2 := by
  obtain ⟨hd, ⟨L, hL⟩, _, h₂⟩ := hh
  have hl : LipschitzWith 1 (deriv h) := by
    apply (lipschitzWith_iff_absolutelyContinuous_and_ae_norm_deriv_le _ _).2
    exact ⟨fun _ _ => hL.lipschitzOnWith.absolutelyContinuousOnInterval, h₂⟩
  have hLip (u v : ℝ) : ‖fderiv ℝ h u - fderiv ℝ h v‖ ≤ 1 * ‖u - v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro t
    simp only [sub_apply, fderiv_eq_deriv_mul, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hl.norm_sub_le _ _) (norm_nonneg _)
  have ht := MathlibExt.Analysis.Convex.NewtonMinimization.norm_sub_sub_le_of_lipschitz_fderiv
    (fun u => (hd u).hasFDerivAt) hLip x (y - x)
  rw [add_sub_cancel, fderiv_eq_deriv_mul, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at ht
  linarith

open scoped unitInterval in
private lemma bernstein_error {N : ℕ} (hN : N ≠ 0) {h : ℝ → ℝ} (hh : memSmoothTest h) (x : I) :
    |(∑ i : Fin (N + 1), bernstein N i x * h (bernstein.z i)) - h x| ≤ 1 / (8 * N) := by
  let z (i : Fin (N + 1)) : ℝ := bernstein.z i
  let w (i : Fin (N + 1)) := bernstein N i x
  let R i := h (z i) - h x - deriv h x * (z i - x)
  have he : (∑ i, w i * h (z i)) - h x = ∑ i, w i * R i := by
    have hr (i) : w i * R i = w i * h (z i) - h x * w i +
        deriv h x * (((x : ℝ) - z i) * w i) := by dsimp [R]; ring
    simp_rw [hr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [w, z, bernstein.mean hN]
  change |(∑ i, w i * h (z i)) - h x| ≤ _
  rw [he]
  calc
    _ ≤ ∑ i, |w i * R i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (((x : ℝ) - z i) ^ 2 * w i) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (bernstein_nonneg : 0 ≤ w i)]
      have ht := mul_le_mul_of_nonneg_left (smooth_remainder hh x (z i))
        (bernstein_nonneg : 0 ≤ w i)
      dsimp only [R]
      linarith only [ht, show w i * ((z i - x) ^ 2 / 2) =
        ((x - z i : ℝ) ^ 2 * w i) / 2 by ring]
    _ = (x : ℝ) * (1 - x) / N / 2 := by rw [← Finset.sum_div, bernstein.variance hN]
    _ ≤ _ := by
      have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      field_simp
      nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]

private lemma beta_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable g (betaMeasure a b) := by
  let := isProbabilityMeasureBeta ha hb
  have hμ : ∀ᵐ x ∂betaMeasure a b, x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_mem_Ioo_betaMeasure a b).mono fun _ hx => ⟨hx.1.le, hx.2.le⟩
  have hi := hg.continuousOn.integrableOn_compact (μ := betaMeasure a b) isCompact_Icc
    (K := Set.Icc (0 : ℝ) 1)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hi

private lemma mixture_error {N : ℕ} (hN : N ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {h : ℝ → ℝ} (hh : memSmoothTest h) :
    |(∑ i ∈ Finset.range (N + 1), betaBinomialPMF N a b i * h (i / (N : ℝ))) -
      ∫ x, h x ∂betaMeasure a b| ≤ 1 / (8 * N) := by
  let := isProbabilityMeasureBeta ha hb
  let p (i : Fin (N + 1)) (x : ℝ) := (N.choose i : ℝ) * (x ^ i.val * (1 - x) ^ (N - i.val))
  let g (x : ℝ) := ∑ i : Fin (N + 1), p i x * h ((i : ℝ) / N)
  have hc (i) : Continuous (p i) := by unfold p; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hpm (i) : ∫ x, p i x ∂betaMeasure a b = betaBinomialPMF N a b i := by
    dsimp only [p]
    rw [integral_const_mul, integral_pow_mul_one_sub_pow_betaMeasure ha hb,
      choose_mul_beta_div_beta_eq_betaBinomialPMF ha hb]
  have he : (∫ x, g x ∂betaMeasure a b) =
      ∑ i ∈ Finset.range (N + 1), betaBinomialPMF N a b i * h (i / (N : ℝ)) := by
    unfold g
    rw [integral_finsetSum]
    · simp_rw [integral_mul_const, hpm]
      rw [Finset.sum_range]
    · exact fun i _ => (beta_integrable ha hb (hc i)).mul_const _
  rw [← he, ← integral_sub (beta_integrable ha hb hg) (beta_integrable ha hb hh.1.continuous)]
  have hbnd : ∀ᵐ x ∂betaMeasure a b, ‖g x - h x‖ ≤ 1 / (8 * N) := by
    filter_upwards [ae_mem_Ioo_betaMeasure a b] with x hx
    have ht := bernstein_error hN hh ⟨x, hx.1.le, hx.2.le⟩
    simpa [g, p, bernstein.z, bernstein_apply, Real.norm_eq_abs, mul_assoc] using ht
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hbnd

private lemma beta_antitone {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c) :
    beta a c ≤ beta a b := by
  have hi (v : ℝ) (hv : 0 < v) : Integrable (betaPDFReal a v) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_betaPDFReal ha hv]
    norm_num
  have hc := hb.trans_le hbc
  have h := integral_mono ((hi c hc).const_mul (beta a c)) ((hi b hb).const_mul (beta a b))
    (show ∀ x, beta a c * betaPDFReal a c x ≤ beta a b * betaPDFReal a b x by
      intro x
      by_cases hx : 0 < x ∧ x < 1
      · simp only [betaPDFReal, ite_eq_left hx, ← mul_assoc,
          mul_one_div_cancel (beta_pos ha hb).ne',
          mul_one_div_cancel (beta_pos ha hc).ne', one_mul]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.1.le _)
        exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hx.2) (by linarith [hx.1])
          (sub_le_sub_right hbc 1)
      · simp [betaPDFReal, hx])
  simpa [integral_const_mul, integral_betaPDFReal ha hb, integral_betaPDFReal ha hc] using h

private lemma constant_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 / 6 ≤ moranBetaConst a b := by
  have hC : 0 ≤ doblerBetaConst a b := by
    unfold doblerBetaConst
    split_ifs <;> positivity
  have h1 (v : ℝ) (hv : 0 < v) : beta v 1 = 1 / v := by
    simp [beta, Real.Gamma_add_one hv.ne']
    field_simp [(Real.Gamma_pos_of_pos hv).ne']
  have hbig {u v : ℝ} (hu : 1 < u) (hv : 1 < v) : 2 ≤ doblerBetaConst u v := by
    have hu' : 0 < u := by linarith
    have hv' : 0 < v := by linarith
    by_cases huv : u = v
    · subst v
      have h := beta_antitone (a := u) (b := 1 / 2) (c := 1) hu' (by norm_num) (by norm_num)
      rw [h1 u hu'] at h
      have hc : doblerBetaConst u u = 2 * u * beta u (1 / 2) := by
        rw [beta, Real.Gamma_one_half_eq]
        simp [doblerBetaConst, hu.le, not_lt.mpr hu.le]
        ring
      rw [hc]
      calc
        2 = 2 * u * (1 / u) := by field_simp
        _ ≤ _ := by gcongr
    · have h := beta_antitone hu' zero_lt_one hv.le
      rw [h1 u hu'] at h
      have h' : beta u v * u ≤ 1 := (le_div_iff₀ hu').mp h
      have hc : doblerBetaConst u v = 2 * (u + v) / (v * (beta u v * u)) := by
        simp [doblerBetaConst, huv, not_le.mpr hu, not_le.mpr hv, beta, div_eq_mul_inv,
          mul_inv_rev]
        ring_nf
        simp
      rw [hc, le_div_iff₀ (mul_pos hv' (mul_pos (beta_pos hu' hv') hu'))]
      nlinarith [mul_le_mul_of_nonneg_left h' hv'.le]
  have hbig' := hbig (u := a + 1) (v := b + 1) (by linarith) (by linarith)
  unfold moranBetaConst
  nlinarith [mul_nonneg (by positivity : 0 ≤ 9 * a + 6 * b) hC,
    mul_nonneg (mul_nonneg (add_pos ha hb).le (by linarith : 0 ≤ doblerBetaConst (a+1) (b+1))) hC]

private def birth (N a x : ℝ) : ℝ := (N - x) * (a + x)

private def death (N b x : ℝ) : ℝ := x * (b + (N - x))

private lemma beta_binomial_balance {N k : ℕ} (hk : k < N) (a b : ℝ) :
    betaBinomialPMF N a b k * birth N a k =
      betaBinomialPMF N a b (k + 1) * death N b (k + 1) := by
  let m := N - (k + 1)
  have hm : N - k = m + 1 := by dsimp [m]; omega
  have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N k)
  push_cast [Nat.cast_sub hk.le] at hc
  have hm' : (m : ℝ) = N - (k + 1) := by simp [m, Nat.cast_sub hk]
  unfold betaBinomialPMF birth death
  rw [hm, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
  change _ = (N.choose (k + 1) : ℝ) * _ * (Polynomial.eval b (ascPochhammer ℝ m)) / _ * _
  rw [hm']
  linear_combination -(Polynomial.eval a (ascPochhammer ℝ k) *
    Polynomial.eval b (ascPochhammer ℝ m) * (a + k) * (b + (N - (k + 1))) /
    Polynomial.eval (a + b) (ascPochhammer ℝ N)) * hc

private lemma poisson_differences (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (F : ℕ → ℝ) :
    let w := betaBinomialPMF N a b
    let H := ∑ k ∈ Finset.range (N + 1), w k * F k
    ∃ d : ℕ → ℝ, ∀ k ≤ N,
      birth N a k * d k - death N b k * d (k - 1) = F k - H := by
  intro w H
  let L (k : ℕ) := ∑ j ∈ Finset.range k, w j * (F j - H)
  let d (k : ℕ) := L (k + 1) / (w k * birth N a k)
  have hw (k : ℕ) (hk : k ≤ N) : 0 < w k := by
    change 0 < betaBinomialPMF N a b k
    unfold betaBinomialPMF
    exact div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk))
      (ascPochhammer_pos k a ha)) (ascPochhammer_pos _ b hb))
      (ascPochhammer_pos _ _ (add_pos ha hb))
  have hL : L (N + 1) = 0 := by
    simp only [L, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show ∑ k ∈ Finset.range (N + 1), w k = 1 from sum_betaBinomialPMF N ha hb]
    simp [H]
  have hup (k) (hk : k ≤ N) : w k * birth N a k * d k = L (k + 1) := by
    rcases hk.eq_or_lt with rfl | hlt
    · simp [birth, hL]
    · have hkn : (k : ℝ) < N := by exact_mod_cast hlt
      have hu : 0 < birth N a k := mul_pos (sub_pos.mpr hkn) (by positivity)
      exact mul_div_cancel₀ _ (mul_pos (hw k hk) hu).ne'
  refine ⟨d, fun k hk => ?_⟩
  have hdown : w k * death N b k * d (k - 1) = L k := by
    cases k with
    | zero => simp [death, L]
    | succ k =>
      rw [Nat.succ_sub_one, Nat.cast_succ, ← beta_binomial_balance (by omega : k < N)]
      exact hup k (by omega)
  have hrec : L (k + 1) = L k + w k * (F k - H) := Finset.sum_range_succ _ _
  apply mul_left_cancel₀ (hw k hk).ne'
  linear_combination hup k hk - hdown - hrec.symm

private lemma second_difference_bound {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F d : ℕ → ℝ} {H B : ℝ}
    (hP : ∀ k ≤ N, birth N a k * d k - death N b k * d (k - 1) = F k - H)
    (hF : ∀ k, |F (k + 2) - 2 * F (k + 1) + F k| ≤ B) :
    ∀ k, k + 2 ≤ N → |d (k + 1) - d k| ≤ B / (2 * (a + b + 1)) := by
  let e k := d (k + 1) - d k
  let S := Finset.range (N - 1)
  have hS (k) : k ∈ S ↔ k + 2 ≤ N := by simp [S]; omega
  obtain ⟨k, hk, hmax⟩ := S.exists_max_image (fun k => |e k|) ⟨0, (hS 0).2 hN⟩
  have hk' := (hS k).1 hk
  let U := birth N a (k + 2)
  let D := death N b k
  let A := 2 * (a + b + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hU : 0 ≤ U := by
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk')) (by positivity)
  have hD : 0 ≤ D := by
    apply mul_nonneg (Nat.cast_nonneg _) (add_nonneg hb.le (sub_nonneg.mpr ?_))
    exact_mod_cast (by omega : k ≤ N)
  have he : (A + U + D) * e k =
      U * e (k + 1) + D * e (k - 1) - (F (k + 2) - 2 * F (k + 1) + F k) := by
    have h₀ := hP k (by omega)
    have h₁ := hP (k + 1) (by omega)
    have h₂ := hP (k + 2) hk'
    dsimp only [A, U, D, e, birth, death] at *
    cases k <;> push_cast at * <;>
      linear_combination -h₀ + 2 * h₁ - h₂
  have hUp : U * |e (k + 1)| ≤ U * |e k| := by
    by_cases hm : k + 3 ≤ N
    · exact mul_le_mul_of_nonneg_left (hmax _ ((hS _).2 hm)) hU
    · have hz : (N : ℝ) = k + 2 := by exact_mod_cast (by omega : N = k + 2)
      simp [U, birth, hz]
  have hDn : D * |e (k - 1)| ≤ D * |e k| :=
    mul_le_mul_of_nonneg_left (hmax _ ((hS _).2 (by omega))) hD
  have hcalc : (A + U + D) * |e k| ≤ U * |e k| + D * |e k| + B := by
    calc
      _ = |(A + U + D) * e k| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A + U + D)]
      _ ≤ |U * e (k + 1) + D * e (k - 1)| + |F (k + 2) - 2 * F (k + 1) + F k| := by
        rw [he]; exact abs_sub _ _
      _ ≤ _ := by
        have hadd := abs_add_le (U * e (k + 1)) (D * e (k - 1))
        rw [abs_mul, abs_mul D, abs_of_nonneg hU, abs_of_nonneg hD] at hadd
        linarith [hF k]
  intro j hj
  exact (hmax _ ((hS _).2 hj)).trans ((le_div_iff₀ hA).2 (by linarith))

private lemma stationary_difference {n : ℕ} {a b : ℝ} {π : Measure (Fin (2 * n + 1))}
    [IsProbabilityMeasure π] (hN : 0 < 2 * (n : ℝ))
    (hs : moranStationary n (b / (2 * n)) (a / (2 * n)) π) (d : ℕ → ℝ) :
    let N := 2 * (n : ℝ)
    (∫ i, birth N a i * d i - death N b i * d (i.val - 1) ∂π) =
      ∫ i, ((a + b) / N * (i * (N - i))) * (d i - d (i.val - 1)) ∂π := by
  intro N
  let G (k : ℕ) := ∑ j ∈ Finset.range k, d j
  let f (x : ℝ) := if x < 0 then -d 0 else G ⌊x⌋₊
  have hcast (k : ℕ) : f k = G k := by simp [f, Nat.cast_nonneg]
  have hp (k : ℕ) : f (k + 1 : ℝ) - f k = d k := by
    rw [← Nat.cast_add_one, hcast, hcast]
    simp [G, Finset.sum_range_succ]
  have hm (k : ℕ) : f (k - 1 : ℝ) - f k = -d (k - 1) := by
    cases k with
    | zero => norm_num [f, G]
    | succ k =>
      rw [Nat.cast_succ, add_sub_cancel_right, ← Nat.cast_succ, hcast, hcast]
      simp [G, Finset.sum_range_succ]
  apply sub_eq_zero.mp
  rw [← integral_sub (.of_finite) (.of_finite), ← generator_integral hN hs f]
  apply integral_congr_ae
  filter_upwards with i
  rw [hp, hm]
  dsimp [N, birth, death]
  ring

private lemma grid_second_difference {N : ℕ} {h : ℝ → ℝ} (hh : memSmoothTest h) (k : ℕ) :
    |h ((k + 2 : ℕ) / (N : ℝ)) - 2 * h ((k + 1 : ℕ) / (N : ℝ)) + h (k / (N : ℝ))| ≤
      1 / (N : ℝ) ^ 2 := by
  let x := ((k : ℝ) + 1) / N
  have ht := abs_le.mp (smooth_remainder hh x (x + 1 / N))
  have hu := abs_le.mp (smooth_remainder hh x (x - 1 / N))
  rw [add_sub_cancel_left] at ht
  rw [sub_sub_cancel_left] at hu
  have hy : x + 1 / N = (k + 2 : ℕ) / (N : ℝ) := by push_cast; dsimp [x]; ring
  have hz : x - 1 / N = k / (N : ℝ) := by dsimp [x]; ring
  have hx : ((k + 1 : ℕ) : ℝ) / N = x := by push_cast; rfl
  rw [← hy, hx, ← hz, abs_le]
  constructor <;> linarith only [ht.1, ht.2, hu.1, hu.2,
    show (1 / (N : ℝ)) ^ 2 = 1 / (N : ℝ) ^ 2 by ring,
    show (-(1 / (N : ℝ))) ^ 2 = (1 / (N : ℝ)) ^ 2 by ring]

private lemma test_bound {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha2 : a ≤ 2 * (n : ℝ)) {π : Measure (Fin (2 * n + 1))} [IsProbabilityMeasure π]
    (hs : moranStationary n (b / (2 * n)) (a / (2 * n)) π) {h : ℝ → ℝ} (hh : memSmoothTest h) :
    |∫ x, h x ∂lawW n π - ∫ x, h x ∂betaMeasure a b| ≤ moranBetaConst a b / n := by
  let N := 2 * n
  have hn : 0 < n := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at ha2; linarith
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have heN : (N : ℝ) = 2 * (n : ℝ) := by simp [N]
  let F (k : ℕ) := h (k / (N : ℝ))
  let H := ∑ k ∈ Finset.range (N + 1), betaBinomialPMF N a b k * F k
  obtain ⟨d, hd⟩ := poisson_differences N ha hb F
  have hc := second_difference_bound hN ha hb hd (grid_second_difference (N := N) hh)
  let R (i : Fin (N + 1)) :=
    (a + b) / N * ((i : ℝ) * (N - i)) * (d i - d (i.val - 1))
  have hR (i : Fin (N + 1)) : |R i| ≤ 1 / (8 * N) := by
    have hi : (i : ℝ) ≤ N := by exact_mod_cast i.is_le
    by_cases he : i.val = 0 ∨ i.val = N
    · rcases he with he | he <;> simp [R, he]
    have hk : (i.val - 1) + 2 ≤ N := by have := i.isLt; omega
    have hdiff := hc (i.val - 1) hk
    rw [show i.val - 1 + 1 = i.val by omega] at hdiff
    have hp : 0 ≤ (a + b) / N * ((i : ℝ) * (N - i)) :=
      mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hi))
    have hw : (i : ℝ) * (N - i) ≤ (N : ℝ) ^ 2 / 4 := by nlinarith [sq_nonneg ((i : ℝ) - N / 2)]
    dsimp only [R]
    rw [abs_mul, abs_of_nonneg hp]
    calc
      _ ≤ (a + b) / N * ((N : ℝ) ^ 2 / 4) * (1 / (N : ℝ) ^ 2 / (2 * (a + b + 1))) := by
        gcongr
      _ ≤ _ := by field_simp; linarith
  have he : (∫ i, F i.val ∂π) - H = ∫ i, R i ∂π := by
    calc
      _ = ∫ i, F i.val - H ∂π := by rw [integral_sub (.of_finite) (.of_finite)]; simp
      _ = ∫ i, birth N a i * d i - death N b i * d (i.val - 1) ∂π := by
        apply integral_congr_ae
        exact ae_of_all _ fun i => (hd i i.is_le).symm
      _ = _ := by
        dsimp only [R]
        rw [heN]
        exact stationary_difference (ha.trans_le ha2) hs d
  have hcmp : |(∫ i, F i.val ∂π) - H| ≤ 1 / (8 * N) := by
    rw [he]
    have hr : ∀ᵐ i ∂π, ‖R i‖ ≤ 1 / (8 * N) :=
      ae_of_all _ fun i => (Real.norm_eq_abs _).symm ▸ hR i
    simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hr
  have hmix := mixture_error (by omega : N ≠ 0) ha hb hh
  rw [lawW, integral_map (measurable_of_finite _).aemeasurable
    hh.1.continuous.aestronglyMeasurable]
  rw [← heN]
  calc
    _ ≤ |(∫ i, F i.val ∂π) - H| + |H - ∫ x, h x ∂betaMeasure a b| :=
      abs_sub_le _ _ _
    _ ≤ 1 / (8 * N) + 1 / (8 * N) := add_le_add hcmp hmix
    _ ≤ (1 / 6) / n := by
      rw [heN]
      have : (0 : ℝ) < n := by positivity
      field_simp
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_right (constant_lower ha hb) (Nat.cast_nonneg _)

/-- **Beta approximation of the two-allele Moran stationary law, with sharp rate `1/n`.**
Let `π` be a stationary probability law of Ewens' two-allele Moran chain on
`{0, …, 2n}` with mutation scaled as `v = a/(2n)` and `u = b/(2n)` for fixed `a, b > 0`,
let `I ~ π` and `W = I/(2n)`. Then `E[W] = a/(a+b)`,
`Var(W) = 2abn/((a+b)^2·(2n + a(2n-1) + b(2n-1)))`, and the smooth distance of `W` to a
`Beta(a,b)` law (Mathlib's `ProbabilityTheory.betaMeasure`) satisfies
`d₂(W, Beta(a,b)) ≤ K(a,b)/n` and `d₂(W, Beta(a,b)) ≥ ab/(4n(a+b)(1+a+b)^2)`, so the
rate `1/n` is sharp.

The hypotheses `0 < a ≤ 2n` and `0 < b ≤ 2n` are the source's `0 ≤ u, v ≤ 1` under the
scaling (with strict positivity from `a, b > 0`); they force `n ≥ 1`, make every
transition probability nonnegative, and make the chain irreducible, so the stationarity
hypothesis pins down the unique stationary law.

Source: Jason Fulman, "Beta approximation for the two alleles Moran model by Stein's
method", Statistics and Probability Letters 208 (2024), 110051,
https://doi.org/10.1016/j.spl.2024.110051. Numbering as in the preprint
arXiv:2307.13835v1, https://arxiv.org/abs/2307.13835v1: Theorem 1.1, Theorem 2.1
(Döbler), Corollary 2.3 and Proposition 2.4. -/
public theorem moran_beta_approximation_rate (n : ℕ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ha2 : a ≤ 2 * (n : ℝ)) (hb2 : b ≤ 2 * (n : ℝ))
    (π : Measure (Fin (2 * n + 1))) [IsProbabilityMeasure π]
    (hstat : moranStationary n (b / (2 * (n : ℝ))) (a / (2 * (n : ℝ))) π) :
    (∫ i, (i : ℝ) / (2 * (n : ℝ)) ∂π = a / (a + b)) ∧
    (variance (fun (i : Fin (2 * n + 1)) => (i : ℝ) / (2 * (n : ℝ))) π =
      2 * a * b * (n : ℝ) / ((a + b) ^ 2
        * (2 * (n : ℝ) + a * (2 * (n : ℝ) - 1) + b * (2 * (n : ℝ) - 1)))) ∧
    (smoothDist2 (lawW n π) (betaMeasure a b) ≤ moranBetaConst a b / (n : ℝ)) ∧
    (a * b / (4 * (n : ℝ) * (a + b) * (1 + a + b) ^ 2)
      ≤ smoothDist2 (lawW n π) (betaMeasure a b))
    := by
  have _hb2 := hb2
  obtain ⟨hm, hv⟩ := stationary_moments ha hb ha2 hstat
  have hbound := fun h (hh : memSmoothTest h) => test_bound ha hb ha2 hstat hh
  have hbdd : BddAbove ((fun h : ℝ → ℝ =>
      |∫ x, h x ∂lawW n π - ∫ x, h x ∂betaMeasure a b|) '' {h | memSmoothTest h}) :=
    ⟨_, by rintro _ ⟨h, hh, rfl⟩; exact hbound h hh⟩
  refine ⟨hm, ?_, ?_, lower_of_bounded ha hb ha2 hstat hbdd⟩
  · rw [hv]
    ring
  · obtain ⟨h, hh, _⟩ := quadratic_test
    refine csSup_le ⟨_, h, hh, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hbound g hg

end WantedExt.Biology.MoranBetaApproximationWanted
