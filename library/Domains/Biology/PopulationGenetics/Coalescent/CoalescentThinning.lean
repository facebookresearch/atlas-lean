/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Simulating the coalescent with a variable population size by thinning

Consider a sample of `n` lineages taken at the present, time `t_n = 0`, with time measured
backwards, from a population whose effective size `N_e (t) > 0` is a deterministic function of
time. While there are `k` lineages, `C_k = C(k, 2)` pairs can coalesce, each at rate
`1 / N_e (t)`, so given `t_k` the next coalescent time `t_{k-1}` has the conditional survival
function `exp (-∫_{t_k}^t C_k / N_e)` and the density `C_k / N_e (t) · exp (-∫_{t_k}^t C_k / N_e)`:
the coalescent times are a point process with conditional intensity `C_k / N_e (t)` on
`(t_k, t_{k-1}]`.

Palacios and Minin (2013, Algorithm 1) simulate these times by thinning, without computing the
integrals, when `1 / N_e (t) ≤ λ`: starting from `k = n` and `t = 0`, repeatedly draw
`E ∼ Exp(C_k λ)` and `U ∼ Uniform(0, 1)` and set `t ← t + E`; if `U ≤ 1 / (λ N_e (t))`, set
`k ← k - 1` and `t_k ← t`; stop when `k = 1`. `thinningTime` is the output of this algorithm,
with the random numbers drawn while there are `k` lineages taken from the sequences `E k` and
`U k`. Their Proposition 1 (Appendix A) says that the algorithm generates `t_n < ⋯ < t_1` with
`P(t_{k-1} > t | t_k) = exp (-∫_{t_k}^t C_k / N_e)`: exactly the coalescent with population size
trajectory `N_e`.

## Main definitions

* `thinningTime Ne lam n E U k`: the time `t_k` from which `k` lineages remain: `t_n = 0`, and
  for `1 ≤ k < n` the coalescence that leaves `k` lineages.

## Main results

* `thinningTime_coalescent`: almost surely `t_k < t_{k-1}` for `2 ≤ k ≤ n` while the times are
  finite, and given `t_n, …, t_k`, or given `t_k` alone, `t_{k-1}` exceeds `x` with probability
  `exp (-∫_{t_k}^x C_k / N_e)` for `t_k ≤ x`.

## Implementation notes

Times are in `ℝ≥0∞`: when no proposal is ever kept, the algorithm does not stop and the remaining
times are `⊤`. Palacios and Minin assume `∫_0^∞ 1 / N_e = ∞` so that the algorithm stops; the
statements here do not need it. The algorithm
draws a fresh pair `(E, U)` at each step; here the pairs drawn while there are `k` lineages are
`(E k i, U k i)`, `i = 0, 1, …`, so that all the random numbers are mutually independent, with
`E k i ∼ Exp(C_k λ)`. Each stage is the first point kept by thinning
(`ProbabilityTheory.PoissonProcess.firstAccepted`) started at the previous time, and its
conditional survival function is `ProbabilityTheory.PoissonProcess.condExp_lt_firstAccepted`
(Lewis–Shedler thinning from a start that is independent of the stage's random numbers).

## References

* J. A. Palacios and V. N. Minin, *Gaussian process-based Bayesian nonparametric inference of
  population size trajectories from gene genealogies*, Biometrics 69 (2013), 8–18,
  https://doi.org/10.1111/biom.12003; arXiv:1112.4138, Algorithm 1 and Proposition 1 (Appendix A)
  (not read; unverified).
* P. A. W. Lewis and G. S. Shedler, *Simulation of nonhomogeneous Poisson processes by thinning*,
  Naval Research Logistics Quarterly 26 (1979), 403–413,
  https://doi.org/10.1002/nav.3800260304 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess Set
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.Coalescent.CoalescentThinning

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Coalescent times by thinning.** For a sample of `n`
lineages, a population size trajectory `Ne` and a bound `lam` on `1 / Ne`,
`thinningTime Ne lam n E U k ω` is the time `t_k` from which `k` lineages remain, for
`1 ≤ k ≤ n`: `t_n = 0` is the sampling time, and for `k < n`, `t_k` is the coalescence at which
the algorithm passes from `k + 1` to `k` lineages; `t_{k-1}` is the first proposal kept after
`t_k` (`ProbabilityTheory.PoissonProcess.firstAccepted`) when the proposals are made at
`t_k + E k 0 + ⋯ + E k j` and proposal `j` at time `t` is kept when `U k j ≤ 1 / (lam Ne(t))`
(with `1 / 0 = 0`).
It is `⊤` from the first stage at which no proposal is ever kept. The value is `0` for `k ≥ n`
and for `k = 0`, which is not a time of the algorithm.

Source: J. A. Palacios and V. N. Minin, *Gaussian process-based Bayesian nonparametric inference of
population size trajectories from gene genealogies*, Biometrics 69 (2013), 8–18 (Algorithm 1)
(not read; unverified). -/
noncomputable def thinningTime (Ne : ℝ → ℝ) (lam : ℝ) (n : ℕ) (E U : ℕ → ℕ → Ω → ℝ) (k : ℕ) :
    Ω → ℝ≥0∞ :=
  if h : n ≤ k ∨ k = 0 then fun _ ↦ 0
  else firstAccepted (fun t ↦ (lam * Ne t)⁻¹) (thinningTime Ne lam n E U (k + 1)) (E (k + 1))
    (U (k + 1))
termination_by n - k
decreasing_by omega

/-- The sample is taken at time `0`, and so are the junk values beyond it. -/
theorem thinningTime_of_le (Ne : ℝ → ℝ) (lam : ℝ) {n : ℕ} (E U : ℕ → ℕ → Ω → ℝ) {k : ℕ}
    (hk : n ≤ k) : thinningTime Ne lam n E U k = fun _ ↦ 0 := by
  rw [thinningTime]
  simp [hk]

/-- The stage with `k` lineages starts at `t_k` and uses the random numbers `E k` and `U k`. -/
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

Source: J. A. Palacios and V. N. Minin, *Gaussian process-based Bayesian nonparametric inference of
population size trajectories from gene genealogies*, Biometrics 69 (2013), 8–18 (Algorithm 1;
arXiv:1112.4138, Proposition 1 in Appendix A) (not read; unverified). -/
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

end Domains.Biology.PopulationGenetics.Coalescent.CoalescentThinning
