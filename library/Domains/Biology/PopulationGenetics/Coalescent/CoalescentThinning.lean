/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Simulating the coalescent with a variable population size by thinning

Consider a sample of `n` lineages taken at the present, time `t_n = 0`, with time measured
backwards, from a population whose effective size `N_e (t) > 0` is a deterministic function of
time. While there are `k` lineages, `C_k = C(k, 2)` pairs can coalesce, each at rate
`1 / N_e (t)`, so given `t_k` the next coalescent time `t_{k-1}` has the conditional survival
function `exp (-∫_{t_k}^t C_k / N_e)` and the density `C_k / N_e (t) · exp (-∫_{t_k}^t C_k / N_e)`:
the coalescent times are a point process with conditional intensity `C_k / N_e (t)` on
`(t_k, t_{k-1}]`.

Palacios and Minin (arXiv:1112.4138v2, §2.6 and Algorithm 1) simulate these times by thinning,
without computing the integrals, when `1 / N_e (t) ≤ λ`: starting from `k = n` and `t = 0`,
repeatedly draw `E ∼ Exp(C_k λ)` and `U ∼ Uniform(0, 1)` and set `t ← t + E`; if
`U ≤ 1 / (λ N_e (t))`, set `k ← k - 1` and `t_k ← t`; stop when `k = 1`. `thinningTime` is the
output of this algorithm, with the random numbers drawn while there are `k` lineages taken from the
sequences `E k` and `U k`. Under `∫_0^∞ du / N_e (u) = ∞` (§2.6), their Proposition 1 (Appendix A)
says that Algorithm 1 generates `t_n < ⋯ < t_1 < ∞` almost surely with
`P(t_{k-1} > t | t_k) = exp (-∫_{t_k}^t C_k / N_e)`: exactly the coalescent with population
trajectory `N_e`.

## Main definitions

* `thinningTime Ne lam n E U k`: the time `t_k` from which `k` lineages remain: `t_n = 0`, and
  for `1 ≤ k < n` the coalescence that leaves `k` lineages.

## Main results

* `thinningTime_coalescent`: general form without requiring `∫_0^∞ 1 / N_e = ∞` — almost surely
  `t_k < t_{k-1}` for `2 ≤ k ≤ n` while `t_k ≠ ⊤`, and given `t_n, …, t_k`, or given `t_k` alone,
  `t_{k-1}` exceeds `x` with probability `exp (-∫_{t_k}^x C_k / N_e)` where `t_k ≤ x` and `1`
  otherwise.
* `thinningTime_coalescent_finite`: under the divergent-integral hypothesis `∫_0^∞ 1 / N_e = ∞` of
  Palacios and Minin (arXiv:1112.4138v2, §2.6), almost surely every `t_k` (`1 ≤ k ≤ n`) is finite
  and strictly ordered `t_k < t_{k-1}` (`2 ≤ k ≤ n`), with the same conditional survival laws.

## Implementation notes

Times are in `ℝ≥0∞`: when no proposal is ever kept, the algorithm does not stop and the remaining
times are `⊤`. `thinningTime_coalescent` keeps this general setting without requiring
`∫_0^∞ 1 / N_e = ∞`, while `thinningTime_coalescent_finite` adds the §2.6 divergent-integral
hypothesis to conclude almost sure finiteness and strict ordering down to one lineage. The
algorithm draws a fresh pair `(E, U)` at each step; here the pairs drawn while there are `k`
lineages are `(E k i, U k i)`, `i = 0, 1, …`, so that all the random numbers are mutually
independent, with `E k i ∼ Exp(C_k λ)`. Each stage applies
`ProbabilityTheory.PoissonProcess.firstAccepted` started at the previous time, and its conditional
survival function is `ProbabilityTheory.PoissonProcess.condExp_lt_firstAccepted`.

## References

* J. A. Palacios and V. N. Minin, *Gaussian Process-Based Bayesian Nonparametric Inference of
  Population Trajectories from Gene Genealogies*, arXiv:1112.4138v2 (2012), §2.6 (crediting Lewis
  and Shedler 1979 and Ogata 1981 for thinning), Algorithm 1, and Appendix A, Proposition 1
  (published in *Biometrics* 69 (2013), 8–18, https://doi.org/10.1111/biom.12003 (not read;
  unverified)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess Set
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.Coalescent.CoalescentThinning

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Coalescent times by thinning.** For a sample size `n`, trajectory `Ne : ℝ → ℝ`, constant
`lam : ℝ`, and real sequences `E, U : ℕ → ℕ → Ω → ℝ`, `thinningTime Ne lam n E U k ω` is `0` for
`k ≥ n` or `k = 0`, and for `1 ≤ k < n` satisfies the backward recurrence
`t_{k-1} = firstAccepted (fun t ↦ (lam * Ne t)⁻¹) t_k (E k) (U k)` (for `2 ≤ k ≤ n`).

Explicitly, at stage `k` with finite start `t_k ω` and partial sums
`D j = E k 0 ω + ⋯ + E k j ω`, `t_{k-1} ω` is the infimum in `ℝ≥0∞` over `j : ℕ` of the candidates
`t_k ω + max(D j, 0)` (via `ENNReal.ofReal`) among indices `j` satisfying
`U k j ω ≤ (lam * Ne ((t_k ω).toReal + D j))⁻¹` (with `0⁻¹ = 0`), or `⊤` if no index satisfies the
test or if `t_k ω = ⊤`. The definition accepts arbitrary real increments `E`, marks `U`, `Ne`, and
`lam` without requiring nonnegative increments or a valid bound `1 / Ne ≤ lam`.

Source: J. A. Palacios and V. N. Minin, *Gaussian Process-Based Bayesian Nonparametric Inference of
Population Trajectories from Gene Genealogies*, arXiv:1112.4138v2 (2012), §2.6 and Algorithm 1;
the `ℝ≥0∞`-valued recursive infimum for arbitrary real increments and parameters is derived here. -/
-- When the increments `E k i ω` are nonnegative, each stage's infimum agrees with the earliest
-- accepted proposal time in index order.
noncomputable def thinningTime (Ne : ℝ → ℝ) (lam : ℝ) (n : ℕ) (E U : ℕ → ℕ → Ω → ℝ) (k : ℕ) :
    Ω → ℝ≥0∞ :=
  if h : n ≤ k ∨ k = 0 then fun _ ↦ 0
  else firstAccepted (fun t ↦ (lam * Ne t)⁻¹) (thinningTime Ne lam n E U (k + 1)) (E (k + 1))
    (U (k + 1))
termination_by n - k
decreasing_by omega

/-- For `n ≤ k`, `thinningTime Ne lam n E U k` is constantly `0` (giving the sampling time
`t_n = 0` at `k = n` and the junk value `0` for `k > n`). -/
theorem thinningTime_of_le (Ne : ℝ → ℝ) (lam : ℝ) {n : ℕ} (E U : ℕ → ℕ → Ω → ℝ) {k : ℕ}
    (hk : n ≤ k) : thinningTime Ne lam n E U k = fun _ ↦ 0 := by
  rw [thinningTime]
  simp [hk]

/-- Stage recurrence for `thinningTime`: for `2 ≤ k ≤ n`, `thinningTime Ne lam n E U (k - 1)`
equals `firstAccepted (fun t ↦ (lam * Ne t)⁻¹) (thinningTime Ne lam n E U k) (E k) (U k)`,
starting from `thinningTime Ne lam n E U k` with increment stream `E k`, mark stream `U k`, and
acceptance threshold `t ↦ (lam * Ne t)⁻¹`. -/
theorem thinningTime_sub_one (Ne : ℝ → ℝ) (lam : ℝ) {n : ℕ} (E U : ℕ → ℕ → Ω → ℝ) {k : ℕ}
    (hk : k ∈ Finset.Icc 2 n) :
    thinningTime Ne lam n E U (k - 1) =
      firstAccepted (fun t ↦ (lam * Ne t)⁻¹) (thinningTime Ne lam n E U k) (E k) (U k) := by
  rw [Finset.mem_Icc] at hk
  rw [thinningTime]
  simp only [show ¬(n ≤ k - 1 ∨ k - 1 = 0) by omega, ↓reduceDIte, show k - 1 + 1 = k by omega]

-- Measurability of the times for any σ-algebra that makes the random numbers of the stages
-- after `k` measurable.
private lemma measurable_thinningTime {Ne : ℝ → ℝ} (hNe : Measurable Ne) (lam : ℝ) (n : ℕ)
    {E U : ℕ → ℕ → Ω → ℝ} (k : ℕ) {G : MeasurableSpace Ω}
    (hE : ∀ j, k < j → j ≤ n → ∀ i, Measurable[G] (E j i))
    (hU : ∀ j, k < j → j ≤ n → ∀ i, Measurable[G] (U j i)) :
    ∀ d j, n - j = d → k ≤ j → Measurable[G] (thinningTime Ne lam n E U j) := by
  have hp : Measurable fun t ↦ (lam * Ne t)⁻¹ := (measurable_const.mul hNe).inv
  intro d
  induction d with
  | zero =>
    intro j hj _
    rw [thinningTime_of_le Ne lam E U (by omega)]
    exact measurable_const
  | succ d ih =>
    intro j hj hkj
    by_cases h0 : j = 0
    · subst h0
      rw [thinningTime]
      simp
    · have hj' : j + 1 - 1 = j := by omega
      rw [← hj', thinningTime_sub_one Ne lam E U (by rw [Finset.mem_Icc]; omega)]
      exact measurable_firstAccepted (mΩ := G) hp (ih (j + 1) (by omega) (by omega))
        (hE (j + 1) (by omega) (by omega)) (hU (j + 1) (by omega) (by omega))

-- The index of the stage of a random number: `E k i` and `U k i` belong to the stage `k`.
private def stage {n : ℕ} : (Finset.Icc 2 n × ℕ) ⊕ (Finset.Icc 2 n × ℕ) → ℕ
  | Sum.inl j => j.1
  | Sum.inr j => j.1

-- One stage of the algorithm, conditionally on a σ-algebra below that of `t_n, …, t_k` for which
-- `t_k` is measurable.
private lemma condExp_stage {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {Ne : ℝ → ℝ} {lam : ℝ} {n : ℕ}
    (hNe : Measurable Ne) (hNe_pos : ∀ t, 0 ≤ t → 0 < Ne t)
    (hNe_le : ∀ t, 0 ≤ t → (Ne t)⁻¹ ≤ lam) {E U : ℕ → ℕ → Ω → ℝ}
    (hEm : ∀ k ∈ Finset.Icc 2 n, ∀ i, Measurable (E k i))
    (hUm : ∀ k ∈ Finset.Icc 2 n, ∀ i, Measurable (U k i))
    (hE : ∀ k ∈ Finset.Icc 2 n, ∀ i, HasLaw (E k i) (expMeasure ((k.choose 2 : ℝ) * lam)) μ)
    (hU : ∀ k ∈ Finset.Icc 2 n, ∀ i, pdf.IsUniform (U k i) (Icc 0 1) μ)
    (hind : iIndepFun (fun j : (Finset.Icc 2 n × ℕ) ⊕ (Finset.Icc 2 n × ℕ) ↦
      Sum.elim (fun j ↦ E j.1 j.2) (fun j ↦ U j.1 j.2) j) μ)
    {k : ℕ} (hk : k ∈ Finset.Icc 2 n)
    (hm : m ≤ ⨆ j ∈ Finset.Icc k n,
      MeasurableSpace.comap (thinningTime Ne lam n E U j) inferInstance)
    (hkm : Measurable[m] (thinningTime Ne lam n E U k)) (x : ℝ≥0) :
    μ⟦{ω | (x : ℝ≥0∞) < thinningTime Ne lam n E U (k - 1) ω} | m⟧ =ᵐ[μ]
      fun ω ↦ if thinningTime Ne lam n E U k ω ≤ x then
        Real.exp (-∫ u in (thinningTime Ne lam n E U k ω).toReal..x, (k.choose 2 : ℝ) / Ne u)
      else 1 := by
  classical
  set F : (Finset.Icc 2 n × ℕ) ⊕ (Finset.Icc 2 n × ℕ) → Ω → ℝ :=
    fun j ↦ Sum.elim (fun j ↦ E j.1 j.2) (fun j ↦ U j.1 j.2) j with hF
  have hFm : ∀ ι, Measurable (F ι) := by
    rintro (⟨⟨j, hj⟩, i⟩ | ⟨⟨j, hj⟩, i⟩)
    exacts [hEm j hj i, hUm j hj i]
  have hk' := Finset.mem_Icc.1 hk
  have hlam : 0 < lam := (inv_pos.2 (hNe_pos 0 le_rfl)).trans_le (hNe_le 0 le_rfl)
  have hC : (0 : ℝ) < (k.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  set r : ℝ≥0 := ((k.choose 2 : ℝ) * lam).toNNReal with hr
  have hr' : (r : ℝ) = (k.choose 2 : ℝ) * lam := Real.coe_toNNReal _ (by positivity)
  have hr0 : 0 < r := by rw [← NNReal.coe_pos, hr']; positivity
  set p : ℝ → ℝ := fun t ↦ (lam * Ne t)⁻¹ with hpdef
  have hp : Measurable p := (measurable_const.mul hNe).inv
  have hp01 : ∀ y, 0 ≤ y → p y ∈ Icc 0 1 := fun y hy ↦ by
    have hN := hNe_pos y hy
    refine ⟨(inv_pos.2 (mul_pos hlam hN)).le, inv_le_one_of_one_le₀ ?_⟩
    have := hNe_le y hy
    rw [inv_le_iff_one_le_mul₀' hN] at this
    linarith
  -- The random numbers of the stage `k`, and those of the later stages.
  set A : Set ((Finset.Icc 2 n × ℕ) ⊕ (Finset.Icc 2 n × ℕ)) := {ι | stage ι = k} with hA
  set B : Set ((Finset.Icc 2 n × ℕ) ⊕ (Finset.Icc 2 n × ℕ)) := {ι | k < stage ι} with hB
  have hAB : Disjoint B A := by
    refine Set.disjoint_left.2 fun ι h1 h2 ↦ ?_
    simp only [hA, hB, mem_ofPred_eq] at h1 h2
    omega
  set GB := ⨆ ι ∈ B, MeasurableSpace.comap (F ι) inferInstance with hGB
  set GA := ⨆ ι ∈ A, MeasurableSpace.comap (F ι) inferInstance with hGA
  have hindAB : Indep GB GA μ :=
    indep_iSup_of_disjoint (fun ι ↦ (hFm ι).comap_le) hind.iIndep hAB
  have hmeasB : ∀ ι ∈ B, Measurable[GB] (F ι) := fun ι hι ↦
    (comap_measurable (F ι)).mono
      (le_iSup₂ (f := fun ι _ ↦ MeasurableSpace.comap (F ι) inferInstance) ι hι) le_rfl
  have htB : ∀ j, k ≤ j → Measurable[GB] (thinningTime Ne lam n E U j) := fun j hj ↦
    measurable_thinningTime hNe lam n k
      (fun j' hkj hjn i ↦ hmeasB (Sum.inl (⟨j', Finset.mem_Icc.2 ⟨by omega, hjn⟩⟩, i))
        (by simp [hB, stage, hkj]))
      (fun j' hkj hjn i ↦ hmeasB (Sum.inr (⟨j', Finset.mem_Icc.2 ⟨by omega, hjn⟩⟩, i))
        (by simp [hB, stage, hkj])) (n - j) j rfl hj
  have hHB : (⨆ j ∈ Finset.Icc k n, MeasurableSpace.comap (thinningTime Ne lam n E U j)
      inferInstance) ≤ GB :=
    iSup₂_le fun j hj ↦ (htB j (Finset.mem_Icc.1 hj).1).comap_le
  have hGBle : GB ≤ mΩ := iSup₂_le fun ι _ ↦ (hFm ι).comap_le
  -- The random numbers of the stage `k` as two sequences.
  have hSk : (⨆ i, MeasurableSpace.comap (Sum.elim (E k) (U k) i) inferInstance) ≤ GA := by
    refine iSup_le fun i ↦ ?_
    rcases i with i | i
    · exact le_iSup₂ (f := fun ι _ ↦ MeasurableSpace.comap (F ι) inferInstance)
        (Sum.inl (⟨k, hk⟩, i)) (by simp [hA, stage])
    · exact le_iSup₂ (f := fun ι _ ↦ MeasurableSpace.comap (F ι) inferInstance)
        (Sum.inr (⟨k, hk⟩, i)) (by simp [hA, stage])
  have hindm : Indep m (⨆ i, MeasurableSpace.comap (Sum.elim (E k) (U k) i) inferInstance) μ :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right hindAB hSk) (hm.trans hHB)
  have hindk : iIndepFun (Sum.elim (E k) (U k)) μ := by
    have hinj : Function.Injective (Sum.map (fun i : ℕ ↦ ((⟨k, hk⟩ : Finset.Icc 2 n), i))
        (fun i : ℕ ↦ ((⟨k, hk⟩ : Finset.Icc 2 n), i))) :=
      Sum.map_injective.2 ⟨Prod.mk_right_injective _, Prod.mk_right_injective _⟩
    have h := iIndepFun.precomp hinj hind
    convert h using 1
    funext i
    rcases i with i | i <;> rfl
  have hT : ∀ i, HasLaw (E k i) (expMeasure r) μ := fun i ↦ by
    rw [hr']; exact hE k hk i
  have h := condExp_lt_firstAccepted hr0 (hEm k hk) (hUm k hk) hT (hU k hk) hindk hp hp01
    ((hm.trans hHB).trans hGBle) hkm hindm x
  rw [thinningTime_sub_one Ne lam E U hk]
  refine h.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only
  split_ifs
  · congr 2
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    change (r : ℝ) * (lam * Ne u)⁻¹ = _
    rw [hr', mul_inv, div_eq_mul_inv]
    have := hlam.ne'
    field_simp
  · rfl

/-- **The thinning algorithm simulates the coalescent.** Let `Ne` be a measurable population size
trajectory with `Ne t > 0` and
`1 / Ne t ≤ lam` for `t ≥ 0`, and let the random numbers of the thinning algorithm for a sample of
`n` lineages be mutually independent and measurable, with `E k i` exponential of rate
`C(k, 2) lam` and `U k i` uniform on `[0, 1]` for `2 ≤ k ≤ n`. Write `t_k` for
`thinningTime Ne lam n E U k`, so that `t_n = 0`. Then:

* almost surely, for every `2 ≤ k ≤ n` with `t_k < ⊤`, `t_k < t_{k-1}`;
* for `2 ≤ k ≤ n` and `x ≥ 0`, given `t_n, …, t_k`, the probability that `t_{k-1} > x` is
  almost surely `exp (-∫_{t_k}^x C(k, 2) / Ne)` where `t_k ≤ x`, and `1` where `t_k > x`;
* the same holds given `t_k` alone.

Conditional probabilities are conditional expectations of indicators (`μ⟦s | m⟧`). These are the
conditional survival functions that define the coalescent with population size trajectory `Ne`,
and given `t_n, …, t_k` the conditional law of `t_{k-1}` depends only on `t_k`. A time is `⊤`
from the first stage at which no proposal is ever kept, where the algorithm does not stop.

Source: generalized from J. A. Palacios and V. N. Minin, *Gaussian Process-Based Bayesian
Nonparametric Inference of Population Trajectories from Gene Genealogies*, arXiv:1112.4138v2
(2012), §2.6, Algorithm 1, and Appendix A, Proposition 1; dropping the divergent-integral
condition (with `⊤` for non-termination) and conditioning on the full history `t_n, …, t_k` are
generalizations derived here (see `thinningTime_coalescent_finite` for the finite-termination
statement under `∫_0^∞ 1 / Ne = ∞`). -/
theorem thinningTime_coalescent {μ : Measure Ω} {Ne : ℝ → ℝ} {lam : ℝ} {n : ℕ}
    (hNe : Measurable Ne) (hNe_pos : ∀ t, 0 ≤ t → 0 < Ne t)
    (hNe_le : ∀ t, 0 ≤ t → (Ne t)⁻¹ ≤ lam) {E U : ℕ → ℕ → Ω → ℝ}
    (hEm : ∀ k ∈ Finset.Icc 2 n, ∀ i, Measurable (E k i))
    (hUm : ∀ k ∈ Finset.Icc 2 n, ∀ i, Measurable (U k i))
    (hE : ∀ k ∈ Finset.Icc 2 n, ∀ i, HasLaw (E k i) (expMeasure ((k.choose 2 : ℝ) * lam)) μ)
    (hU : ∀ k ∈ Finset.Icc 2 n, ∀ i, pdf.IsUniform (U k i) (Icc 0 1) μ)
    (hind : iIndepFun (fun j : (Finset.Icc 2 n × ℕ) ⊕ (Finset.Icc 2 n × ℕ) ↦
      Sum.elim (fun j ↦ E j.1 j.2) (fun j ↦ U j.1 j.2) j) μ) :
    (∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc 2 n, thinningTime Ne lam n E U k ω ≠ ⊤ →
      thinningTime Ne lam n E U k ω < thinningTime Ne lam n E U (k - 1) ω) ∧
    (∀ k ∈ Finset.Icc 2 n, ∀ x : ℝ≥0,
      μ⟦{ω | (x : ℝ≥0∞) < thinningTime Ne lam n E U (k - 1) ω} |
          ⨆ j ∈ Finset.Icc k n, MeasurableSpace.comap (thinningTime Ne lam n E U j) inferInstance⟧
        =ᵐ[μ] fun ω ↦ if thinningTime Ne lam n E U k ω ≤ x then
          Real.exp (-∫ u in (thinningTime Ne lam n E U k ω).toReal..x, (k.choose 2 : ℝ) / Ne u)
        else 1) ∧
    (∀ k ∈ Finset.Icc 2 n, ∀ x : ℝ≥0,
      μ⟦{ω | (x : ℝ≥0∞) < thinningTime Ne lam n E U (k - 1) ω} |
          MeasurableSpace.comap (thinningTime Ne lam n E U k) inferInstance⟧
        =ᵐ[μ] fun ω ↦ if thinningTime Ne lam n E U k ω ≤ x then
          Real.exp (-∫ u in (thinningTime Ne lam n E U k ω).toReal..x, (k.choose 2 : ℝ) / Ne u)
        else 1) := by
  refine ⟨?_, fun k hk x ↦ condExp_stage hNe hNe_pos hNe_le hEm hUm hE hU hind hk le_rfl
    ((comap_measurable _).mono (le_iSup₂ (f := fun j _ ↦
      MeasurableSpace.comap (thinningTime Ne lam n E U j) inferInstance) k
        (Finset.mem_Icc.2 ⟨le_rfl, (Finset.mem_Icc.1 hk).2⟩)) le_rfl) x,
    fun k hk x ↦ condExp_stage hNe hNe_pos hNe_le hEm hUm hE hU hind hk
      (le_iSup₂ (f := fun j _ ↦
        MeasurableSpace.comap (thinningTime Ne lam n E U j) inferInstance) k
          (Finset.mem_Icc.2 ⟨le_rfl, (Finset.mem_Icc.1 hk).2⟩))
      (comap_measurable _) x⟩
  have hlam_pos : ∀ k ∈ Finset.Icc 2 n, 0 < ((k.choose 2 : ℝ) * lam).toNNReal := fun k hk ↦ by
    have hk' := Finset.mem_Icc.1 hk
    have hlam : 0 < lam := (inv_pos.2 (hNe_pos 0 le_rfl)).trans_le (hNe_le 0 le_rfl)
    have hC : (0 : ℝ) < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    exact Real.toNNReal_pos.2 (by positivity)
  have hpos : ∀ k ∈ Finset.Icc 2 n, ∀ᵐ ω ∂μ, ∀ i, 0 < E k i ω := fun k hk ↦
    ae_interarrival_pos (hlam_pos k hk) fun i ↦ by
      rw [Real.coe_toNNReal _ (Real.toNNReal_pos.1 (hlam_pos k hk)).le]
      exact hE k hk i
  filter_upwards [(Filter.eventually_all_finset _).2 hpos] with ω hω k hk htop
  rw [thinningTime_sub_one Ne lam E U hk]
  exact lt_firstAccepted _ _ _ _ (hω k hk 0) (fun i ↦ (hω k hk i).le) htop

/-- **Almost-sure finiteness and strict ordering of the thinning times.** Let `Ne : ℝ → ℝ` be a
measurable population trajectory with `Ne t > 0` and `(Ne t)⁻¹ ≤ lam` for all `t ≥ 0` and divergent
integral `∫_0^∞ (Ne u)⁻¹ du = ∞` (expressed as `Tendsto (fun x ↦ ∫ u in 0..x, (Ne u)⁻¹) atTop
atTop`). For a sample size `n`, let the waits `E k i` (exponential of rate `C(k, 2) lam`) and marks
`U k i` (uniform on `[0, 1]`) for `2 ≤ k ≤ n` and `i : ℕ` be measurable and mutually independent.
Write `t_k` for `thinningTime Ne lam n E U k` (`t_n = 0`). Then:

* almost surely, every `t_k` for `1 ≤ k ≤ n` is finite (`t_k ≠ ⊤`) and `t_k < t_{k-1}` for all
  `2 ≤ k ≤ n` (in particular, for `n ≥ 1` the algorithm reaches one lineage in finite time);
* for `2 ≤ k ≤ n` and finite `x ≥ 0` (`x : ℝ≥0`), given `t_n, …, t_k`, the conditional probability
  that `t_{k-1} > x` is almost surely `exp (-∫_{t_k}^x C(k, 2) / Ne)` where `t_k ≤ x` and `1` where
  `t_k > x`;
* the same conditional survival identity holds given `t_k` alone.

Source: J. A. Palacios and V. N. Minin, *Gaussian Process-Based Bayesian Nonparametric Inference of
Population Trajectories from Gene Genealogies*, arXiv:1112.4138v2 (2012), §2.6, Algorithm 1, and
Appendix A, Proposition 1 (the history-conditioned `t_n, …, t_k` clause is derived here). -/
theorem thinningTime_coalescent_finite {μ : Measure Ω} {Ne : ℝ → ℝ} {lam : ℝ} {n : ℕ}
    (hNe : Measurable Ne) (hNe_pos : ∀ t, 0 ≤ t → 0 < Ne t)
    (hNe_le : ∀ t, 0 ≤ t → (Ne t)⁻¹ ≤ lam)
    (hdiv : Filter.Tendsto (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, (Ne u)⁻¹) Filter.atTop Filter.atTop)
    {E U : ℕ → ℕ → Ω → ℝ}
    (hEm : ∀ k ∈ Finset.Icc 2 n, ∀ i, Measurable (E k i))
    (hUm : ∀ k ∈ Finset.Icc 2 n, ∀ i, Measurable (U k i))
    (hE : ∀ k ∈ Finset.Icc 2 n, ∀ i, HasLaw (E k i) (expMeasure ((k.choose 2 : ℝ) * lam)) μ)
    (hU : ∀ k ∈ Finset.Icc 2 n, ∀ i, pdf.IsUniform (U k i) (Icc 0 1) μ)
    (hind : iIndepFun (fun j : (Finset.Icc 2 n × ℕ) ⊕ (Finset.Icc 2 n × ℕ) ↦
      Sum.elim (fun j ↦ E j.1 j.2) (fun j ↦ U j.1 j.2) j) μ) :
    (∀ᵐ ω ∂μ, (∀ k ∈ Finset.Icc 1 n, thinningTime Ne lam n E U k ω ≠ ⊤) ∧
      (∀ k ∈ Finset.Icc 2 n,
        thinningTime Ne lam n E U k ω < thinningTime Ne lam n E U (k - 1) ω)) ∧
    (∀ k ∈ Finset.Icc 2 n, ∀ x : ℝ≥0,
      μ⟦{ω | (x : ℝ≥0∞) < thinningTime Ne lam n E U (k - 1) ω} |
          ⨆ j ∈ Finset.Icc k n, MeasurableSpace.comap (thinningTime Ne lam n E U j) inferInstance⟧
        =ᵐ[μ] fun ω ↦ if thinningTime Ne lam n E U k ω ≤ x then
          Real.exp (-∫ u in (thinningTime Ne lam n E U k ω).toReal..x, (k.choose 2 : ℝ) / Ne u)
        else 1) ∧
    (∀ k ∈ Finset.Icc 2 n, ∀ x : ℝ≥0,
      μ⟦{ω | (x : ℝ≥0∞) < thinningTime Ne lam n E U (k - 1) ω} |
          MeasurableSpace.comap (thinningTime Ne lam n E U k) inferInstance⟧
        =ᵐ[μ] fun ω ↦ if thinningTime Ne lam n E U k ω ≤ x then
          Real.exp (-∫ u in (thinningTime Ne lam n E U k ω).toReal..x, (k.choose 2 : ℝ) / Ne u)
        else 1) := by
  have := hind.isProbabilityMeasure
  have hcoal := thinningTime_coalescent hNe hNe_pos hNe_le hEm hUm hE hU hind
  set t := thinningTime Ne lam n E U
  have ht_meas : ∀ j, 1 ≤ j → j ≤ n → Measurable (t j) := fun j hj1 hjn ↦
    measurable_thinningTime hNe lam n 1
      (fun j' hj'1 hj'n i ↦ hEm j' (Finset.mem_Icc.2 ⟨by omega, hj'n⟩) i)
      (fun j' hj'1 hj'n i ↦ hUm j' (Finset.mem_Icc.2 ⟨by omega, hj'n⟩) i)
      (n - j) j rfl hj1
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (fun u ↦ (Ne u)⁻¹) volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine Measure.integrableOn_of_bounded (M := lam) isCompact_Icc.measure_lt_top.ne
      hNe.inv.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (hNe_pos u (ha.trans hu.1)).le)]
    exact hNe_le u (ha.trans hu.1)
  have hfin_ind : ∀ d j, n - j = d → 1 ≤ j → j ≤ n → ∀ᵐ ω ∂μ, t j ω ≠ ⊤ := by
    intro d
    induction d with
    | zero =>
      intro j hj _ hjn
      have hjeq : n ≤ j := by omega
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      change thinningTime Ne lam n E U j ω ≠ ⊤
      rw [thinningTime_of_le Ne lam E U hjeq]
      exact ENNReal.zero_ne_top
    | succ d ih =>
      intro j hj hj1 hjn
      set k := j + 1 with hkdef
      have hk : k ∈ Finset.Icc 2 n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hkj : k - 1 = j := by omega
      have hk_fin : ∀ᵐ ω ∂μ, t k ω ≠ ⊤ := ih k (by omega) (by omega) (by omega)
      have htk_m : Measurable (t k) := ht_meas k (by omega) (by omega)
      have htj_m : Measurable (t j) := ht_meas j hj1 hjn
      have htk_le : MeasurableSpace.comap (t k) inferInstance ≤ mΩ := htk_m.comap_le
      set g : ℕ → Ω → ℝ := fun m ω ↦
        if t k ω ≤ ((m : ℝ≥0) : ℝ≥0∞) then
          Real.exp (-∫ u in (t k ω).toReal..((m : ℝ≥0) : ℝ), (k.choose 2 : ℝ) / Ne u)
        else 1 with hgdef
      have hgm_eq : ∀ m : ℕ,
          μ⟦{ω | ((m : ℝ≥0) : ℝ≥0∞) < t j ω} |
            MeasurableSpace.comap (t k) inferInstance⟧ =ᵐ[μ] g m := fun m ↦ by
        simpa only [t, g, hkj] using hcoal.2.2 k hk (m : ℝ≥0)
      have hint_gm : ∀ m : ℕ,
          ∫ ω, g m ω ∂μ = (μ {ω | ((m : ℝ≥0) : ℝ≥0∞) < t j ω}).toReal := fun m ↦ by
        rw [← integral_congr_ae (hgm_eq m), integral_condExp htk_le,
          integral_indicator_const _ (measurableSet_lt measurable_const htj_m), smul_eq_mul,
          mul_one, Measure.real_def]
      have hmeas_g : ∀ m : ℕ, AEStronglyMeasurable (g m) μ := fun m ↦
        (stronglyMeasurable_condExp.mono htk_le).aestronglyMeasurable.congr (hgm_eq m)
      have hbound_g : ∀ m : ℕ, ∀ᵐ ω ∂μ, ‖g m ω‖ ≤ (1 : ℝ) := fun m ↦
        Filter.Eventually.of_forall fun ω ↦ by
          simp only [hgdef]
          split_ifs with hle
          · have ham : (t k ω).toReal ≤ ((m : ℝ≥0) : ℝ) := by
              simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hle
            have hI_nonneg :
                0 ≤ ∫ u in (t k ω).toReal..((m : ℝ≥0) : ℝ), (k.choose 2 : ℝ) / Ne u := by
              refine intervalIntegral.integral_nonneg ham fun u hu ↦ ?_
              exact div_nonneg (Nat.cast_nonneg _)
                (hNe_pos u (ENNReal.toReal_nonneg.trans hu.1)).le
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.2 (neg_nonpos.2 hI_nonneg)
          · norm_num
      have hlim_g : ∀ᵐ ω ∂μ, Filter.Tendsto (fun m : ℕ ↦ g m ω) Filter.atTop (nhds 0) := by
        filter_upwards [hk_fin] with ω hω
        set a : ℝ := (t k ω).toReal
        have ha : 0 ≤ a := ENNReal.toReal_nonneg
        have hC : (0 : ℝ) < (k.choose 2 : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : 2 ≤ k)
        have hbase : Filter.Tendsto
            (fun m : ℕ ↦ Real.exp (-((k.choose 2 : ℝ) *
              ((∫ u in (0 : ℝ)..(m : ℝ), (Ne u)⁻¹) - ∫ u in (0 : ℝ)..a, (Ne u)⁻¹))))
            Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun m : ℕ ↦ ∫ u in (0 : ℝ)..(m : ℝ), (Ne u)⁻¹)
              Filter.atTop Filter.atTop := hdiv.comp tendsto_natCast_atTop_atTop
          have h2 : Filter.Tendsto
              (fun m : ℕ ↦ (∫ u in (0 : ℝ)..(m : ℝ), (Ne u)⁻¹) - ∫ u in (0 : ℝ)..a, (Ne u)⁻¹)
              Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_add_const_right _ (-(∫ u in (0 : ℝ)..a, (Ne u)⁻¹)) h1
          have h3 : Filter.Tendsto
              (fun m : ℕ ↦ (k.choose 2 : ℝ) *
                ((∫ u in (0 : ℝ)..(m : ℝ), (Ne u)⁻¹) - ∫ u in (0 : ℝ)..a, (Ne u)⁻¹))
              Filter.atTop Filter.atTop := Filter.Tendsto.const_mul_atTop hC h2
          exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h3)
        refine hbase.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil a)] with m hm
        have ham : a ≤ (m : ℝ) := (Nat.le_ceil a).trans (Nat.cast_le.2 hm)
        have hle : t k ω ≤ ((m : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hω, ENNReal.coe_natCast, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal ham
        simp only [hgdef, hle, ↓reduceIte, NNReal.coe_natCast]
        congr 2
        have hmul : (∫ u in a..(m : ℝ), (k.choose 2 : ℝ) / Ne u) =
            (k.choose 2 : ℝ) * ∫ u in a..(m : ℝ), (Ne u)⁻¹ := by
          simp_rw [div_eq_mul_inv]
          exact intervalIntegral.integral_const_mul _ _
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hint 0 a le_rfl ha) (hint a (m : ℝ) ha ham)
        rw [hmul]
        congr 1
        linarith
      have htend : Filter.Tendsto
          (fun m : ℕ ↦ (μ {ω | ((m : ℝ≥0) : ℝ≥0∞) < t j ω}).toReal) Filter.atTop (nhds 0) := by
        have h := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          hmeas_g (integrable_const 1) hbound_g hlim_g
        simp_rw [hint_gm, integral_zero] at h
        exact h
      have htop_le : ∀ m : ℕ,
          (μ {ω | t j ω = ⊤}).toReal ≤ (μ {ω | ((m : ℝ≥0) : ℝ≥0∞) < t j ω}).toReal := fun m ↦ by
        refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω ↦ ?_)
        change ((m : ℝ≥0) : ℝ≥0∞) < t j ω
        rw [show t j ω = ⊤ from hω]
        exact ENNReal.coe_lt_top
      have htop_toReal : (μ {ω | t j ω = ⊤}).toReal = 0 :=
        le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall htop_le))
          ENNReal.toReal_nonneg
      have htop_zero : μ {ω | t j ω = ⊤} = 0 :=
        (ENNReal.toReal_eq_zero_iff _).1 htop_toReal |>.resolve_right (measure_ne_top μ _)
      rw [ae_iff]
      simpa using htop_zero
  have hfin_all : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc 1 n, t k ω ≠ ⊤ :=
    (Filter.eventually_all_finset _).2 fun k hk ↦ by
      have hk' := Finset.mem_Icc.1 hk
      exact hfin_ind (n - k) k rfl hk'.1 hk'.2
  refine ⟨?_, hcoal.2.1, hcoal.2.2⟩
  filter_upwards [hfin_all, hcoal.1] with ω hfin hlt
  exact ⟨hfin, fun k hk ↦ hlt k hk (hfin k (Finset.mem_Icc.2
    ⟨by have := (Finset.mem_Icc.1 hk).1; omega, (Finset.mem_Icc.1 hk).2⟩))⟩

end Domains.Biology.PopulationGenetics.Coalescent.CoalescentThinning
