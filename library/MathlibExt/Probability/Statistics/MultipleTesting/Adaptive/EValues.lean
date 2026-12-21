/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import MathlibExt.Probability.SupermartingaleOptionalStopping
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# E-values and e-processes: error control under optional stopping, FWER and FDR

An **e-value** for a null hypothesis is a nonnegative statistic `E` with `E_P[E] ≤ 1` under the
null `P`. Large values are evidence against the null; by Markov's inequality the test "reject
when `E ≥ 1 / α`" has type-I error at most `α`. An **e-process** is a nonnegative adapted
process `(E n)` whose value at every bounded stopping time is an e-value; nonnegative
supermartingales started at mean at most one (**test supermartingales**) are the main example.

This file formalizes the e-value branch of error control for repeated looks and multiple
endpoints:

* `IsEValue`, `IsEValue.measure_ge_le` (Markov: `μ {c ≤ E} ≤ 1 / c`) and the calibration
  `IsEValue.isValidPValue`: `(max E 1)⁻¹` is a valid p-value.
* `IsEProcess`; `IsTestSupermartingale.isEProcess`: a test supermartingale is an e-process
  (bounded optional stopping); `IsEProcess.isEValue_stoppedValue`: validity under optional
  stopping.
* **Ville's inequality for e-processes**: `IsEProcess.measure_exists_le_ge_le` (finite
  horizon) and `IsEProcess.measure_exists_ge_le` (`μ {∃ n, c ≤ E n} ≤ 1 / c`, time-uniform).
  Consequently the e-process evaluated at an *arbitrary* random time, not necessarily a
  stopping time, rejects with probability at most `α` (`IsEProcess.measure_ge_at_le`) and
  yields a valid p-value (`IsEProcess.isValidPValue_at`).
* **FWER** (e-Bonferroni): rejecting endpoint `i` at look `n` when `E i n ≥ m / α` controls the
  probability of *ever* rejecting a true null, over all looks and all endpoints, at
  `α |H0| / m ≤ α` (`measure_exists_mem_exists_eBonferroniRejections_le`), under arbitrary
  dependence across endpoints.
* **FDR** (e-BH, Wang–Ramdas): every *self-consistent* rejection set (each rejected `i`
  satisfies `E i ≥ m / (α |R|)`) with a measurable false discovery proportion has an integrable
  FDP and FDR at most `α |H0| / m` under arbitrary dependence
  (`integral_falseDiscoveryProportion_le_of_isEBHSelfConsistent`; the bound on the lower
  integral of the FDP, `lintegral_falseDiscoveryProportion_le_of_isEBHSelfConsistent`, needs no
  measurability). The e-BH procedure is self-consistent (`eBHRejections_isEBHSelfConsistent`)
  and its FDP is measurable when every statistic `E i` is
  (`measurable_falseDiscoveryProportion_eBHRejections`), so it controls the FDR
  (`integral_falseDiscoveryProportion_eBHRejections_le`); applying it to e-processes stopped at
  a common bounded stopping time keeps the guarantee
  (`integral_falseDiscoveryProportion_eBHRejections_stoppedValue_le`).

## Comparison with alpha spending

`AlphaSpending.lean` controls the type-I error of `K` *pre-planned* looks by splitting a
budget `α` across them and applying a union bound to per-look p-values. The e-process
guarantee here needs no look schedule: the event bounded is "some look `n ∈ ℕ` rejects", so
the number and timing of looks may depend on the data, and the trial may be continued past any
planned horizon. The price is that a single e-value threshold `1 / α` is typically more
conservative than a p-value threshold at a fixed sample size.

## Implementation notes

E-values are real-valued and nonnegative; their expectation is taken as a lower Lebesgue
integral `∫⁻ ofReal E`, so the condition `E[E] ≤ 1` needs no separate integrability hypothesis.
For a false discovery proportion the lower integral is the expectation only when the FDP is
measurable, so the FDR theorems assume measurability of the procedure and derive integrability
of the FDP from the finite lower-integral bound.
`IsEValue.of_integral_le_one` converts from the Bochner form. Ville's inequality for
nonnegative supermartingales in the measure-real form is `Supermartingale.ville_maximal_ineq`
in `Sequential/Ville.lean`; the version here is stated for e-processes, which need not be
supermartingales, and is proved by the same hitting-time argument directly from the
stopping-time definition.

## References

* J. Ville, *Étude critique de la notion de collectif*, Gauthier-Villars (1939).
* V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist. 49
  (2021), 1736–1754 (e-to-p calibration, e-Bonferroni).
* R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc. Ser. B
  84 (2022), 822–852 (e-BH, self-consistency).
* A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability: fork-convexity,
  supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022), 83–109 (e-processes).
* P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86 (2024),
  1091–1128.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MultipleTesting

open MeasureTheory Filter

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {m : ℕ}

/-! ### E-values -/

/-- `E` is an **e-value** under `μ`: a nonnegative measurable statistic with
`E_μ[E] ≤ 1` (expectation as a lower Lebesgue integral).

Source: Vovk and Wang (2021); Grünwald, de Heide and Koolen (2024). -/
structure IsEValue (μ : Measure Ω) (E : Ω → ℝ) : Prop where
  /-- An e-value is nonnegative. -/
  nonneg : ∀ ω, 0 ≤ E ω
  /-- An e-value is measurable. -/
  measurable : Measurable E
  /-- An e-value has expectation at most one under the null. -/
  lintegral_le_one : ∫⁻ ω, ENNReal.ofReal (E ω) ∂μ ≤ 1

namespace IsEValue

variable {E : Ω → ℝ}

/-- A nonnegative measurable integrable statistic with Bochner expectation at most one is an
e-value. -/
theorem of_integral_le_one (hnonneg : ∀ ω, 0 ≤ E ω) (hmeas : Measurable E)
    (hint : Integrable E μ) (hle : ∫ ω, E ω ∂μ ≤ 1) : IsEValue μ E where
  nonneg := hnonneg
  measurable := hmeas
  lintegral_le_one := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg)]
    exact ENNReal.ofReal_le_one.2 hle

/-- **Markov inequality for e-values.** An e-value under $P$ is a nonnegative measurable statistic
$E$ with $\mathbb{E}[E] \le 1$. If $E$ is an e-value and $c > 0$, then $P(E \ge c) \le 1/c$. -/
theorem measure_ge_le (hE : IsEValue μ E) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ E ω} ≤ ENNReal.ofReal c⁻¹ := by
  calc μ {ω | c ≤ E ω} ≤ μ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (E ω)} :=
        measure_mono fun ω hω => ENNReal.ofReal_le_ofReal hω
    _ ≤ (∫⁻ ω, ENNReal.ofReal (E ω) ∂μ) / ENNReal.ofReal c :=
        meas_ge_le_lintegral_div hE.measurable.ennreal_ofReal.aemeasurable
          (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
    _ ≤ 1 / ENNReal.ofReal c := by gcongr; exact hE.lintegral_le_one
    _ = ENNReal.ofReal c⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos hc]

end IsEValue

/-- **E-to-p calibration, tail form.** If `μ` is a probability measure and
`μ {c ≤ X} ≤ 1 / c` for every `c > 1`, then `(max X 1)⁻¹` is a valid p-value. -/
theorem isValidPValue_inv_max_one [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : ∀ c : ℝ, 1 < c → μ {ω | c ≤ X ω} ≤ ENNReal.ofReal c⁻¹) :
    IsValidPValue μ (fun ω => (max (X ω) 1)⁻¹) := by
  rintro t ⟨ht0, ht1⟩
  have hpos (ω : Ω) : 0 < max (X ω) 1 := one_pos.trans_le (le_max_right _ _)
  rcases ht1.lt_or_eq with ht1 | rfl
  · rcases ht0.lt_or_eq with ht0 | rfl
    · have hinv : 1 < t⁻¹ := (one_lt_inv₀ ht0).2 ht1
      have hsub : {ω | (max (X ω) 1)⁻¹ ≤ t} ⊆ {ω | t⁻¹ ≤ X ω} := by
        intro ω hω
        have h1 : t⁻¹ ≤ max (X ω) 1 := (inv_le_comm₀ (hpos ω) ht0).1 hω
        rcases le_max_iff.1 h1 with h | h
        · exact h
        · exact absurd h (not_le.2 hinv)
      calc μ {ω | (max (X ω) 1)⁻¹ ≤ t} ≤ μ {ω | t⁻¹ ≤ X ω} := measure_mono hsub
        _ ≤ ENNReal.ofReal t⁻¹⁻¹ := hX _ hinv
        _ = ENNReal.ofReal t := by rw [inv_inv]
    · have hempty : {ω | (max (X ω) 1)⁻¹ ≤ 0} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact inv_pos.2 (hpos ω)
      rw [hempty, measure_empty]
      exact bot_le
  · rw [ENNReal.ofReal_one]
    exact prob_le_one

/-- **E-to-p calibration.** For an e-value `E` under a probability measure, `(max E 1)⁻¹` is a
valid p-value.

Source: Vovk and Wang (2021) (the calibrator `e ↦ min (1, 1 / e)`). -/
theorem IsEValue.isValidPValue [IsProbabilityMeasure μ] {E : Ω → ℝ} (hE : IsEValue μ E) :
    IsValidPValue μ (fun ω => (max (E ω) 1)⁻¹) :=
  isValidPValue_inv_max_one fun _ hc => hE.measure_ge_le (one_pos.trans hc)

/-! ### Union bound and e-Bonferroni -/

/-- Union bound with a common per-event bound. -/
theorem measure_biUnion_le_card_mul {ι : Type*} (s : Finset ι) (A : ι → Set Ω) {c : ℝ}
    (h : ∀ i ∈ s, μ (A i) ≤ ENNReal.ofReal c) :
    μ (⋃ i ∈ s, A i) ≤ ENNReal.ofReal (s.card * c) := by
  calc μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) := measure_biUnion_finset_le s A
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal c := Finset.sum_le_sum h
    _ = ENNReal.ofReal (s.card * c) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]

/-- For `α ≥ 0` and a set `H0 : Finset (Fin m)` of indices among `0, …, m - 1`, the level
`α |H0| / m` is at most `α`; for `m = 0` it is `0`. -/
theorem mul_card_div_le_alpha {α : ℝ} (hα : 0 ≤ α) (H0 : Finset (Fin m)) :
    α * H0.card / m ≤ α := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hα
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hm']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_finset_fin_le H0) hα

/-- **E-Bonferroni procedure.** Among $m$ e-values $e_i$, the e-Bonferroni procedure at level
$\alpha$ rejects those with $m \le \alpha e_i$; for $\alpha > 0$ this reads $e_i \ge m/\alpha$. -/
noncomputable def eBonferroniRejections (α : ℝ) (e : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i => (m : ℝ) ≤ α * e i

/-- **E-Bonferroni controls the familywise error rate.** Let $\mu$ be a measure, not necessarily
a probability measure. An e-value under $\mu$ is a nonnegative measurable statistic $E$ with
$\int E \, d\mu \le 1$. If every true-null statistic $E_i$, $i \in H_0$, is an e-value and
$\alpha > 0$, the $\mu$-measure of the event that e-Bonferroni rejects some true null is at most
$\alpha|H_0|/m$, with no dependence assumption. For $m = 0$ the bound is $0$.

Source: Vovk and Wang (2021), §2, Proposition 2.2, for the single-e-value tail bound. The stated
familywise bound follows here by the union bound. -/
theorem measure_exists_mem_eBonferroniRejections_le {α : ℝ} (hα : 0 < α)
    (E : Fin m → Ω → ℝ) (H0 : Finset (Fin m)) (hnull : ∀ i ∈ H0, IsEValue μ (E i)) :
    μ {ω | ∃ i ∈ H0, i ∈ eBonferroniRejections α (fun j => E j ω)} ≤
      ENNReal.ofReal (α * H0.card / m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Finset.eq_empty_of_isEmpty H0]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hset : {ω | ∃ i ∈ H0, i ∈ eBonferroniRejections α (fun j => E j ω)} =
      ⋃ i ∈ H0, {ω | (m : ℝ) / α ≤ E i ω} := by
    ext ω
    simp [eBonferroniRejections, div_le_iff₀' hα]
  rw [hset]
  refine (measure_biUnion_le_card_mul H0 _ (c := α / m)
    fun i hi => ?_).trans_eq ?_
  · simpa [inv_div] using (hnull i hi).measure_ge_le (div_pos hm' hα)
  · congr 1
    ring

/-! ### E-processes and test supermartingales -/

/-- `E` is an **e-process** for the filtration `𝒢` under `μ`: a nonnegative adapted process
whose value at every bounded stopping time is an e-value.

Source: Ramdas, Ruf, Larsson and Koolen (2022). -/
structure IsEProcess (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (E : ℕ → Ω → ℝ) : Prop where
  /-- An e-process is nonnegative. -/
  nonneg : ∀ n ω, 0 ≤ E n ω
  /-- An e-process is adapted. -/
  stronglyAdapted : StronglyAdapted 𝒢 E
  /-- At every bounded stopping time the stopped value has expectation at most one. -/
  lintegral_stoppedValue_le_one : ∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝒢 τ →
    ∀ N : ℕ, (∀ ω, τ ω ≤ N) → ∫⁻ ω, ENNReal.ofReal (stoppedValue E τ ω) ∂μ ≤ 1

/-- `M` is a **test supermartingale** for `𝒢` under `μ`: a nonnegative supermartingale with
`E[M 0] ≤ 1`. -/
structure IsTestSupermartingale (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (M : ℕ → Ω → ℝ) :
    Prop where
  /-- A test supermartingale is a supermartingale. -/
  supermartingale : Supermartingale M 𝒢 μ
  /-- A test supermartingale is nonnegative. -/
  nonneg : ∀ n ω, 0 ≤ M n ω
  /-- A test supermartingale starts with expectation at most one. -/
  integral_zero_le_one : ∫ ω, M 0 ω ∂μ ≤ 1

/-- **A test supermartingale is an e-process.** On a finite measure space, every test
supermartingale (nonnegative supermartingale with $\mathbb{E}[M_0] \le 1$) is an e-process:
$\mathbb{E}[M_\tau] \le 1$ for every bounded stopping time $\tau$. -/
theorem IsTestSupermartingale.isEProcess [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : IsTestSupermartingale μ 𝒢 M) : IsEProcess μ 𝒢 M where
  nonneg := hM.nonneg
  stronglyAdapted := hM.supermartingale.stronglyAdapted
  lintegral_stoppedValue_le_one τ hτ N hbdd := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_stoppedValue ℕ hτ hM.supermartingale.integrable hbdd)
      (ae_of_all _ fun ω => hM.nonneg _ ω)]
    exact ENNReal.ofReal_le_one.2
      ((hM.supermartingale.expected_stoppedValue_le hτ hbdd).trans hM.integral_zero_le_one)

/-- An e-value measurable at time `0`, held constant in time, is an e-process. -/
theorem IsEValue.isEProcess_const {𝒢 : Filtration ℕ m0} {E : Ω → ℝ} (hE : IsEValue μ E)
    (hmeas : Measurable[𝒢 0] E) : IsEProcess μ 𝒢 (fun _ => E) where
  nonneg _ := hE.nonneg
  stronglyAdapted n := (hmeas.mono (𝒢.mono (Nat.zero_le n)) le_rfl).stronglyMeasurable
  lintegral_stoppedValue_le_one _ _ _ _ := hE.lintegral_le_one

namespace IsEProcess

variable {𝒢 : Filtration ℕ m0} {E : ℕ → Ω → ℝ}

/-- Each time slice of an e-process is measurable. -/
theorem measurable (hE : IsEProcess μ 𝒢 E) (n : ℕ) : Measurable (E n) :=
  ((hE.stronglyAdapted n).mono (𝒢.le n)).measurable

/-- The value of an e-process at a stopping time is measurable. -/
theorem measurable_stoppedValue (hE : IsEProcess μ 𝒢 E) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝒢 τ) : Measurable (stoppedValue E τ) :=
  (MeasureTheory.measurable_stoppedValue
    hE.stronglyAdapted.isStronglyProgressive_of_discrete hτ).mono hτ.measurableSpace_le le_rfl

/-- **Validity under optional stopping.** The value of an e-process at a bounded stopping time
is an e-value. -/
theorem isEValue_stoppedValue (hE : IsEProcess μ 𝒢 E) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝒢 τ) {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N) :
    IsEValue μ (stoppedValue E τ) where
  nonneg ω := hE.nonneg _ ω
  measurable := hE.measurable_stoppedValue hτ
  lintegral_le_one := hE.lintegral_stoppedValue_le_one τ hτ N hbdd

/-- Each time slice of an e-process is an e-value. -/
theorem isEValue (hE : IsEProcess μ 𝒢 E) (n : ℕ) : IsEValue μ (E n) :=
  hE.isEValue_stoppedValue (isStoppingTime_const 𝒢 n) (N := n) fun _ => le_rfl

/-- **Ville's inequality for e-processes, finite horizon.** For `c > 0` and every horizon `N`,
`μ {∃ n ≤ N, c ≤ E n} ≤ 1 / c`. The proof stops the process at the first time it reaches
`c` (capped at `N`) and applies Markov's inequality to the stopped e-value. -/
theorem measure_exists_le_ge_le (hE : IsEProcess μ 𝒢 E) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    μ {ω | ∃ n ≤ N, c ≤ E n ω} ≤ ENNReal.ofReal c⁻¹ := by
  set τ : Ω → WithTop ℕ := fun ω => (hittingBtwn E (Set.Ici c) 0 N ω : ℕ)
  have hτ : IsStoppingTime 𝒢 τ :=
    hE.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbdd (ω : Ω) : τ ω ≤ N := WithTop.coe_le_coe.2 (hittingBtwn_le ω)
  calc μ {ω | ∃ n ≤ N, c ≤ E n ω} ≤ μ {ω | c ≤ stoppedValue E τ ω} := by
        refine measure_mono ?_
        rintro ω ⟨n, hn, h⟩
        exact stoppedValue_hittingBtwn_mem (s := Set.Ici c) ⟨n, ⟨Nat.zero_le n, hn⟩, h⟩
    _ ≤ ENNReal.ofReal c⁻¹ := (hE.isEValue_stoppedValue hτ hbdd).measure_ge_le hc

/-- **Ville’s inequality for e-processes.** An e-process for a filtration under $P$ is a nonnegative
adapted process $(E_n)$ whose value at every bounded stopping time is an e-value (nonnegative,
expectation at most $1$). Then for every $c > 0$, $P(\exists n : E_n \ge c) \le 1/c$.

Source: Ramdas, Ruf, Larsson and Koolen (2022), arXiv:2009.03167v3, §4.4, Proposition 11(2), for
the threshold test of an e-process; here only bounded-stopping-time validity is assumed. -/
theorem measure_exists_ge_le (hE : IsEProcess μ 𝒢 E) {c : ℝ} (hc : 0 < c) :
    μ {ω | ∃ n, c ≤ E n ω} ≤ ENNReal.ofReal c⁻¹ := by
  have hmono : Monotone fun N : ℕ => {ω | ∃ n ≤ N, c ≤ E n ω} := by
    rintro N N' hNN' ω ⟨n, hn, h⟩
    exact ⟨n, hn.trans hNN', h⟩
  have hunion : ⋃ N : ℕ, {ω | ∃ n ≤ N, c ≤ E n ω} = {ω | ∃ n, c ≤ E n ω} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, n, _, h⟩
      exact ⟨n, h⟩
    · rintro ⟨n, h⟩
      exact ⟨n, n, le_rfl, h⟩
  rw [← hunion]
  exact le_of_tendsto' (tendsto_measure_iUnion_atTop hmono)
    fun N => hE.measure_exists_le_ge_le N hc

/-- **Anytime validity.** The e-process evaluated at an *arbitrary* random time `T` (not
necessarily a stopping time) reaches `c > 0` with probability at most `1 / c`. -/
theorem measure_ge_at_le (hE : IsEProcess μ 𝒢 E) (T : Ω → ℕ) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ E (T ω) ω} ≤ ENNReal.ofReal c⁻¹ :=
  (measure_mono (s := {ω | c ≤ E (T ω) ω}) (t := {ω | ∃ n, c ≤ E n ω})
    fun ω hω => ⟨T ω, hω⟩).trans (hE.measure_exists_ge_le hc)

/-- **Anytime-valid p-value.** At any random time `T`, `(max (E T) 1)⁻¹` is a valid p-value. -/
theorem isValidPValue_at [IsProbabilityMeasure μ] (hE : IsEProcess μ 𝒢 E) (T : Ω → ℕ) :
    IsValidPValue μ (fun ω => (max (E (T ω) ω) 1)⁻¹) :=
  isValidPValue_inv_max_one fun _ hc => hE.measure_ge_at_le T (one_pos.trans hc)

end IsEProcess

/-- **FWER over all looks and all endpoints (e-Bonferroni for e-processes).** Let `μ` be a
measure, not necessarily a probability measure, and `α > 0`. Endpoint `i` is rejected at look `n`
when `E i n ≥ m / α`. If every true-null endpoint carries an e-process for a common filtration
`𝒢`, the `μ`-measure of the event that some true null is *ever* rejected, at any look `n ∈ ℕ`, is
at most `α |H0| / m`. The looks need not be pre-planned, and the endpoints may be arbitrarily
dependent. -/
theorem measure_exists_mem_exists_eBonferroniRejections_le {α : ℝ} (hα : 0 < α)
    {𝒢 : Filtration ℕ m0} (E : Fin m → ℕ → Ω → ℝ) (H0 : Finset (Fin m))
    (hnull : ∀ i ∈ H0, IsEProcess μ 𝒢 (E i)) :
    μ {ω | ∃ i ∈ H0, ∃ n, i ∈ eBonferroniRejections α (fun j => E j n ω)} ≤
      ENNReal.ofReal (α * H0.card / m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Finset.eq_empty_of_isEmpty H0]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hset : {ω | ∃ i ∈ H0, ∃ n, i ∈ eBonferroniRejections α (fun j => E j n ω)} =
      ⋃ i ∈ H0, {ω | ∃ n, (m : ℝ) / α ≤ E i n ω} := by
    ext ω
    simp [eBonferroniRejections, div_le_iff₀' hα]
  rw [hset]
  refine (measure_biUnion_le_card_mul H0 _ (c := α / m)
    fun i hi => ?_).trans_eq ?_
  · simpa [inv_div] using (hnull i hi).measure_exists_ge_le (div_pos hm' hα)
  · congr 1
    ring

/-- **FWER at most `α` over all looks and endpoints.** For a measure `μ`, not necessarily a
probability measure, and `α > 0`, if every true-null endpoint carries an e-process for a common
filtration `𝒢`, the `μ`-measure of the event that e-Bonferroni ever rejects some true null, at
any look, is at most `α`. -/
theorem measure_exists_mem_exists_eBonferroniRejections_le_alpha {α : ℝ} (hα : 0 < α)
    {𝒢 : Filtration ℕ m0} (E : Fin m → ℕ → Ω → ℝ) (H0 : Finset (Fin m))
    (hnull : ∀ i ∈ H0, IsEProcess μ 𝒢 (E i)) :
    μ {ω | ∃ i ∈ H0, ∃ n, i ∈ eBonferroniRejections α (fun j => E j n ω)} ≤
      ENNReal.ofReal α :=
  (measure_exists_mem_exists_eBonferroniRejections_le hα E H0 hnull).trans
    (ENNReal.ofReal_le_ofReal (mul_card_div_le_alpha hα.le H0))

/-! ### FDR: self-consistent rejection sets and e-BH -/

/-- **Self-consistent rejection sets for e-values.** A rejection set $R$ is self-consistent for
e-values $e_1, \dots, e_m$ at level $\alpha$ if every $i \in R$ has $m \le \alpha|R|e_i$. For
$\alpha > 0$ and nonempty $R$ this reads $e_i \ge m/(\alpha|R|)$.

Source: Wang and Ramdas (2022). -/
def IsEBHSelfConsistent (α : ℝ) (e : Fin m → ℝ) (R : Finset (Fin m)) : Prop :=
  ∀ i ∈ R, (m : ℝ) ≤ α * R.card * e i

/-- The number of e-values clearing the e-BH threshold for `k` rejections, `m ≤ α k e i`
(for `α > 0` and `k ≥ 1`, `e i ≥ m / (α k)`). -/
noncomputable def eBHCount (α : ℝ) (e : Fin m → ℝ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i => (m : ℝ) ≤ α * k * e i).card

/-- The **e-BH index**: the largest `k ∈ {0, …, m}` such that at least `k` e-values satisfy
`m ≤ α k e i` (`k = 0` always qualifies). -/
noncomputable def eBHIndex (α : ℝ) (e : Fin m → ℝ) : ℕ :=
  ((Finset.range (m + 1)).filter fun k : ℕ => k ≤ eBHCount α e k).max' ⟨0, by simp⟩

/-- The **e-BH rejections**: the e-values with `m ≤ α k̂ e i`, `k̂ = eBHIndex α e` (for `α > 0`
and `k̂ ≥ 1`, `e i ≥ m / (α k̂)`; nothing is rejected when `k̂ = 0`).

Source: Wang and Ramdas (2022). -/
noncomputable def eBHRejections (α : ℝ) (e : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i => (m : ℝ) ≤ α * eBHIndex α e * e i

/-- The e-BH index lies in the set of qualifying indices it maximizes over. -/
theorem eBHIndex_mem (α : ℝ) (e : Fin m → ℝ) :
    eBHIndex α e ∈ (Finset.range (m + 1)).filter fun k : ℕ => k ≤ eBHCount α e k :=
  Finset.max'_mem _ _

/-- The e-BH index is at most `m`. -/
theorem eBHIndex_le (α : ℝ) (e : Fin m → ℝ) : eBHIndex α e ≤ m := by
  have h := eBHIndex_mem α e
  simp only [Finset.mem_filter, Finset.mem_range] at h
  omega

/-- The e-BH procedure rejects at least `eBHIndex α e` hypotheses. -/
theorem eBHIndex_le_card_eBHRejections (α : ℝ) (e : Fin m → ℝ) :
    eBHIndex α e ≤ (eBHRejections α e).card := by
  have h := eBHIndex_mem α e
  simp only [Finset.mem_filter] at h
  exact h.2

/-- **Maximality of the e-BH index.** For real inputs $e_1, \dots, e_m$ and a real level $\alpha$,
let $\hat k$ be the largest $j \in \{0, \dots, m\}$ such that at least $j$ of the $e_i$ satisfy
$m \le \alpha je_i$. If $k \le m$ and at least $k$ inputs satisfy $m \le \alpha ke_i$, then
$k \le \hat k$. -/
theorem le_eBHIndex {α : ℝ} {e : Fin m → ℝ} {k : ℕ} (hk : k ≤ m) (h : k ≤ eBHCount α e k) :
    k ≤ eBHIndex α e :=
  Finset.le_max' _ k (by simpa [Nat.lt_succ_iff] using ⟨hk, h⟩)

/-- **The e-BH rejection set is self-consistent.** -/
theorem eBHRejections_isEBHSelfConsistent (α : ℝ) (e : Fin m → ℝ) :
    IsEBHSelfConsistent α e (eBHRejections α e) := by
  intro i hi
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast i.pos
  simp only [eBHRejections, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hk : (eBHIndex α e : ℝ) ≤ (eBHRejections α e).card := by
    exact_mod_cast eBHIndex_le_card_eBHRejections α e
  have hk0 : (0 : ℝ) ≤ eBHIndex α e := Nat.cast_nonneg _
  have hae : 0 ≤ α * e i := by
    by_contra h
    push Not at h
    have : α * eBHIndex α e * e i ≤ 0 := by nlinarith
    linarith
  calc (m : ℝ) ≤ α * eBHIndex α e * e i := hi
    _ = eBHIndex α e * (α * e i) := by ring
    _ ≤ (eBHRejections α e).card * (α * e i) := mul_le_mul_of_nonneg_right hk hae
    _ = α * (eBHRejections α e).card * e i := by ring

/-- **Pointwise FDP bound for self-consistent sets.** For `α ≥ 0`, if `R` is self-consistent and
the true-null e-values are nonnegative, `FDP ≤ (α / m) ∑_{i ∈ H0} e i`. -/
theorem falseDiscoveryProportion_le_of_isEBHSelfConsistent {α : ℝ} (hα : 0 ≤ α)
    {e : Fin m → ℝ} {R : Finset (Fin m)} (hR : IsEBHSelfConsistent α e R)
    (H0 : Finset (Fin m)) (he : ∀ i ∈ H0, 0 ≤ e i) :
    falseDiscoveryProportion H0 R ≤ α / m * ∑ i ∈ H0, e i := by
  rw [fdp_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs with hiR
  · have hm' : (0 : ℝ) < m := by exact_mod_cast i.pos
    have hcard : (1 : ℝ) ≤ R.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hiR⟩
    rw [max_eq_left hcard, div_le_iff₀ (by linarith)]
    calc (1 : ℝ) = m / m := (div_self hm'.ne').symm
      _ ≤ (α * R.card * e i) / m := by gcongr; exact hR i hiR
      _ = α / m * e i * R.card := by ring
  · exact mul_nonneg (div_nonneg hα (Nat.cast_nonneg _)) (he i hi)

/-- **False discovery bound for self-consistent procedures, lower-integral form.** A rejection set
$R$ is self-consistent for e-values $e_1, \dots, e_m$ at level $\alpha$ if $m \le \alpha|R|e_i$ for
every $i \in R$. If every true-null statistic is an e-value and $R(\omega)$ is self-consistent for
every outcome, $\alpha \ge 0$, then the lower integral of the false discovery proportion is at most
$\alpha|H_0|/m$, with no assumption on the joint law. For $m = 0$ the bound is $0$.

Source: Wang and Ramdas (2022), §5, Proposition 2 and (12), for the FDR bound and its pointwise
argument. Here the lower-integral bound allows arbitrary rejection maps. -/
theorem lintegral_falseDiscoveryProportion_le_of_isEBHSelfConsistent {α : ℝ} (hα : 0 ≤ α)
    (E : Fin m → Ω → ℝ) (H0 : Finset (Fin m)) (hnull : ∀ i ∈ H0, IsEValue μ (E i))
    (R : Ω → Finset (Fin m)) (hR : ∀ ω, IsEBHSelfConsistent α (fun j => E j ω) (R ω)) :
    ∫⁻ ω, ENNReal.ofReal (falseDiscoveryProportion H0 (R ω)) ∂μ ≤
      ENNReal.ofReal (α * H0.card / m) := by
  have hαm : (0 : ℝ) ≤ α / m := div_nonneg hα (Nat.cast_nonneg _)
  calc ∫⁻ ω, ENNReal.ofReal (falseDiscoveryProportion H0 (R ω)) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (α / m) * ∑ i ∈ H0, ENNReal.ofReal (E i ω) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i hi => (hnull i hi).nonneg ω,
          ← ENNReal.ofReal_mul hαm]
        exact ENNReal.ofReal_le_ofReal (falseDiscoveryProportion_le_of_isEBHSelfConsistent hα
          (hR ω) H0 fun i hi => (hnull i hi).nonneg ω)
    _ = ENNReal.ofReal (α / m) * ∑ i ∈ H0, ∫⁻ ω, ENNReal.ofReal (E i ω) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' H0 fun i hi => (hnull i hi).measurable.ennreal_ofReal.aemeasurable]
    _ ≤ ENNReal.ofReal (α / m) * ∑ _i ∈ H0, 1 := by
        gcongr with i hi
        exact (hnull i hi).lintegral_le_one
    _ = ENNReal.ofReal (α * H0.card / m) := by
        rw [Finset.sum_const, nsmul_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hαm]
        congr 1
        ring

/-- A nonnegative a.e.-measurable function whose lower integral is at most `ofReal b` is
integrable, and its Bochner integral is at most `b`. -/
theorem integrable_and_integral_le_of_lintegral_ofReal_le {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    (hfm : AEMeasurable f μ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal b) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ b := by
  have hi : Integrable f μ :=
    ⟨hfm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf)).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf) hi.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hb h

/-- **False discovery rate control for self-consistent procedures.** Let $\mu$ be a measure, not
necessarily a probability measure. A rejection set $R$ is self-consistent for real numbers
$e_1, \dots, e_m$ at a real level $\alpha$ if $m \le \alpha|R|e_i$ for every $i \in R$. If
$H_0 \subseteq \{1, \dots, m\}$ is the set of true nulls and every true-null statistic is an
e-value under $\mu$, $R(\omega)$ is self-consistent for every outcome, $\alpha \ge 0$, and the
false discovery proportion is $\mu$-almost everywhere measurable, then it is $\mu$-integrable and
$\int \mathrm{FDP} \, d\mu \le \alpha|H_0|/m$, under arbitrary dependence. When $\mu$ is a
probability measure, this integral is the false discovery rate.

Source: R. Wang and A. Ramdas, *False discovery rate control with e-values* (2022), §5, Proposition
2 and equation (12), stated for self-consistent e-testing procedures (Borel functions of the
e-values); author copy https://sas.uwaterloo.ca/~wang/papers/2021Wang-Ramdas-JRSSB.pdf. -/
theorem integral_falseDiscoveryProportion_le_of_isEBHSelfConsistent {α : ℝ} (hα : 0 ≤ α)
    (E : Fin m → Ω → ℝ) (H0 : Finset (Fin m)) (hnull : ∀ i ∈ H0, IsEValue μ (E i))
    (R : Ω → Finset (Fin m)) (hR : ∀ ω, IsEBHSelfConsistent α (fun j => E j ω) (R ω))
    (hRm : AEMeasurable (fun ω => falseDiscoveryProportion H0 (R ω)) μ) :
    Integrable (fun ω => falseDiscoveryProportion H0 (R ω)) μ ∧
      ∫ ω, falseDiscoveryProportion H0 (R ω) ∂μ ≤ α * H0.card / m :=
  integrable_and_integral_le_of_lintegral_ofReal_le
    (fun _ => falseDiscoveryProportion_nonneg _ _) hRm (by positivity)
    (lintegral_falseDiscoveryProportion_le_of_isEBHSelfConsistent hα E H0 hnull R hR)

/-- **False discovery bound for e-BH, lower-integral form.** For e-values $e_1, \dots, e_m$ and a
level $\alpha$, let $\hat k$ be the largest $k \le m$ such that at least $k$ of the $e_i$ satisfy
$m \le \alpha ke_i$; the e-BH procedure rejects all $i$ with $m \le \alpha\hat ke_i$ (for
$\alpha > 0$ and $\hat k \ge 1$, $e_i \ge m/(\alpha\hat k)$; nothing when $\hat k = 0$). If every
true-null statistic is an e-value and $\alpha \ge 0$, the lower integral of the e-BH false discovery
proportion is at most $\alpha|H_0|/m$. For $m = 0$ the bound is $0$.

Source: Wang and Ramdas (2022), §5, Proposition 2 and (12), for self-consistency and the
probability-space FDR bound; the lower-integral formulation is an extension. -/
theorem lintegral_falseDiscoveryProportion_eBHRejections_le {α : ℝ} (hα : 0 ≤ α)
    (E : Fin m → Ω → ℝ) (H0 : Finset (Fin m)) (hnull : ∀ i ∈ H0, IsEValue μ (E i)) :
    ∫⁻ ω, ENNReal.ofReal (falseDiscoveryProportion H0 (eBHRejections α fun j => E j ω)) ∂μ ≤
      ENNReal.ofReal (α * H0.card / m) :=
  lintegral_falseDiscoveryProportion_le_of_isEBHSelfConsistent hα E H0 hnull _
    fun _ => eBHRejections_isEBHSelfConsistent α _

/-- The e-BH index as a finite supremum, the form used to prove measurability. -/
theorem eBHIndex_eq_sup (α : ℝ) (e : Fin m → ℝ) :
    eBHIndex α e = (Finset.range (m + 1)).sup
      (fun k => if k ≤ eBHCount α e k then k else 0) := by
  classical
  apply le_antisymm
  · have h := Finset.le_sup (f := fun (k : ℕ) => if k ≤ eBHCount α e k then k else 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (eBHIndex_le α e)))
    have hmem := eBHIndex_mem α e
    simp only [Finset.mem_filter] at hmem
    simpa [hmem.2] using h
  · apply Finset.sup_le
    intro k hk
    split_ifs with h
    · exact le_eBHIndex (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) h
    · exact Nat.zero_le _

/-- The number of measurable e-values clearing the e-BH threshold for `k` rejections is a
measurable function. -/
theorem measurable_eBHCount {α : ℝ} {E : Fin m → Ω → ℝ} (hE : ∀ i, Measurable (E i)) (k : ℕ) :
    Measurable fun ω => eBHCount α (fun j => E j ω) k := by
  classical
  simp only [eBHCount, Finset.card_filter]
  exact Finset.measurable_sum _ fun j _ => Measurable.ite
    (measurableSet_le measurable_const ((hE j).const_mul _)) measurable_const measurable_const

/-- The e-BH index of measurable e-values is a measurable function. -/
theorem measurable_eBHIndex {α : ℝ} {E : Fin m → Ω → ℝ} (hE : ∀ i, Measurable (E i)) :
    Measurable fun ω => eBHIndex α (fun j => E j ω) := by
  classical
  simp_rw [eBHIndex_eq_sup]
  have h : ∀ s : Finset ℕ, Measurable (fun ω => s.sup
      (fun k => if k ≤ eBHCount α (fun j => E j ω) k then k else 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sup_insert]
      exact (Measurable.ite (measurableSet_le measurable_const (measurable_eBHCount hE k))
        measurable_const measurable_const).max ih
  exact h _

/-- The false discovery proportion of the e-BH rejection set is a measurable function of
measurable e-values. Every coordinate, true null or not, enters the e-BH index. -/
theorem measurable_falseDiscoveryProportion_eBHRejections {α : ℝ} {E : Fin m → Ω → ℝ}
    (hE : ∀ i, Measurable (E i)) (H0 : Finset (Fin m)) :
    Measurable fun ω => falseDiscoveryProportion H0 (eBHRejections α fun j => E j ω) := by
  classical
  have hK : Measurable fun ω => α * (eBHIndex α (fun j => E j ω) : ℝ) :=
    measurable_const.mul (measurable_from_nat.comp (measurable_eBHIndex hE))
  have hS (i : Fin m) :
      MeasurableSet {ω | (m : ℝ) ≤ α * (eBHIndex α (fun j => E j ω) : ℝ) * E i ω} :=
    measurableSet_le measurable_const (hK.mul (hE i))
  have hcount (s : Finset (Fin m)) : Measurable fun ω =>
      ((s.filter fun i => (m : ℝ) ≤ α * (eBHIndex α (fun j => E j ω) : ℝ) * E i ω).card :
        ℝ) := by
    simp_rw [Finset.natCast_card_filter]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hS i) measurable_const measurable_const
  have heq : (fun ω => falseDiscoveryProportion H0 (eBHRejections α fun j => E j ω)) =
      fun ω => ((H0.filter fun i =>
          (m : ℝ) ≤ α * (eBHIndex α (fun j => E j ω) : ℝ) * E i ω).card : ℝ) /
        max ((Finset.univ.filter fun i =>
          (m : ℝ) ≤ α * (eBHIndex α (fun j => E j ω) : ℝ) * E i ω).card : ℝ) 1 := by
    funext ω
    unfold falseDiscoveryProportion eBHRejections
    congr 3
    ext i
    simp [and_comm]
  rw [heq]
  exact (hcount H0).div ((hcount Finset.univ).max measurable_const)

/-- **e-BH controls the FDR under arbitrary dependence.** For a measure `μ`, not necessarily a
probability measure: if `α ≥ 0`, every true-null statistic is an e-value and every false-null
statistic is measurable, the e-BH FDP is integrable and `∫ FDP ∂μ ≤ α`. When `μ` is a
probability measure, this integral is the FDR.

Source: Wang and Ramdas (2022). -/
theorem integral_falseDiscoveryProportion_eBHRejections_le {α : ℝ} (hα : 0 ≤ α)
    (E : Fin m → Ω → ℝ) (H0 : Finset (Fin m)) (hnull : ∀ i ∈ H0, IsEValue μ (E i))
    (hE : ∀ i ∉ H0, Measurable (E i)) :
    Integrable (fun ω => falseDiscoveryProportion H0 (eBHRejections α fun j => E j ω)) μ ∧
      ∫ ω, falseDiscoveryProportion H0 (eBHRejections α fun j => E j ω) ∂μ ≤ α := by
  have hmeas : ∀ i, Measurable (E i) := fun i =>
    if hi : i ∈ H0 then (hnull i hi).measurable else hE i hi
  obtain ⟨hint, hle⟩ := integral_falseDiscoveryProportion_le_of_isEBHSelfConsistent hα E H0
    hnull _ (fun _ => eBHRejections_isEBHSelfConsistent α _)
    (measurable_falseDiscoveryProportion_eBHRejections hmeas H0).aemeasurable
  exact ⟨hint, hle.trans (mul_card_div_le_alpha hα H0)⟩

/-- **E-BH at a stopping time, lower-integral form.** For e-values $e_1, \dots, e_m$ and a level
$\alpha$, let $\hat k$ be the largest $k \le m$ such that at least $k$ of the $e_i$ satisfy
$m \le \alpha ke_i$; the e-BH procedure rejects all $i$ with $m \le \alpha\hat ke_i$ (for
$\alpha > 0$ and $\hat k \ge 1$, $e_i \ge m/(\alpha\hat k)$; nothing when $\hat k = 0$). If every
true-null endpoint carries an e-process for a common filtration, $\tau$ is a bounded stopping time
and $\alpha \ge 0$, then e-BH applied to the stopped values $E_{i,\tau}$ has lower-integral false
discovery proportion at most $\alpha|H_0|/m$. -/
theorem lintegral_falseDiscoveryProportion_eBHRejections_stoppedValue_le {α : ℝ}
    (hα : 0 ≤ α) {𝒢 : Filtration ℕ m0} (E : Fin m → ℕ → Ω → ℝ) (H0 : Finset (Fin m))
    (hnull : ∀ i ∈ H0, IsEProcess μ 𝒢 (E i)) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ)
    {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N) :
    ∫⁻ ω, ENNReal.ofReal
        (falseDiscoveryProportion H0 (eBHRejections α fun j => stoppedValue (E j) τ ω)) ∂μ ≤
      ENNReal.ofReal (α * H0.card / m) :=
  lintegral_falseDiscoveryProportion_eBHRejections_le hα (fun j => stoppedValue (E j) τ) H0
    fun i hi => (hnull i hi).isEValue_stoppedValue hτ hbdd

/-- **e-BH at a stopping time.** For a measure `μ`, not necessarily a probability measure: if
every true-null endpoint carries an e-process for a common filtration, `τ` is a bounded stopping
time, the false-null stopped values `E i τ` are measurable and `α ≥ 0`, then the e-BH procedure
applied to the stopped values has an integrable FDP and `∫ FDP ∂μ ≤ α`. When `μ` is a
probability measure, this bounds the FDR: the analyst may choose when to stop, using all data
so far. -/
theorem integral_falseDiscoveryProportion_eBHRejections_stoppedValue_le {α : ℝ}
    (hα : 0 ≤ α) {𝒢 : Filtration ℕ m0} (E : Fin m → ℕ → Ω → ℝ) (H0 : Finset (Fin m))
    (hnull : ∀ i ∈ H0, IsEProcess μ 𝒢 (E i)) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ)
    {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N) (hE : ∀ i ∉ H0, Measurable (stoppedValue (E i) τ)) :
    Integrable (fun ω =>
        falseDiscoveryProportion H0 (eBHRejections α fun j => stoppedValue (E j) τ ω)) μ ∧
      ∫ ω, falseDiscoveryProportion H0 (eBHRejections α fun j => stoppedValue (E j) τ ω) ∂μ ≤
        α :=
  integral_falseDiscoveryProportion_eBHRejections_le hα (fun j => stoppedValue (E j) τ) H0
    (fun i hi => (hnull i hi).isEValue_stoppedValue hτ hbdd) hE

end MathlibExt.Probability.Statistics.MultipleTesting
