/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultistageNeutralOccupancy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for neutral-phase occupancy and arrival laws in multistage carcinogenesis

A concrete homeostatic phase with two founders and rates `1, 2` (independent exponential holding
times as coordinates of a product measure), its occupancy probabilities and binomial type count,
the Laplace transform of Lemma 1 at `λ = u_0`, the shifted clone limit, and the clone size at age
`0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process
open Domains.Biology.CancerGenomics.MultistageNeutralOccupancy

open scoped NNReal

namespace DomainsTest.Biology.CancerGenomics.MultistageNeutralOccupancy

/-- Rates `u 0 = 1`, `u 1 = 2`, …. -/
noncomputable def u : ℕ → ℝ := fun i ↦ (i : ℝ) + 1

/-- The law of the holding times of one founder: independent exponentials of rates `1` and `2`. -/
noncomputable def lineageLaw : Measure (Fin 2 → ℝ) :=
  Measure.pi fun i : Fin 2 ↦ expMeasure (u i)

/-- Two independent founders. -/
noncomputable def P : Measure (Fin 2 → Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ lineageLaw

/-- The holding times, extended by `0` beyond type `1`. -/
noncomputable def W : Fin 2 → ℕ → (Fin 2 → Fin 2 → ℝ) → ℝ :=
  fun n i ω ↦ if h : i < 2 then ω n ⟨i, h⟩ else 0

instance (i : Fin 2) : IsProbabilityMeasure (expMeasure (u i)) :=
  isProbabilityMeasure_expMeasure (by unfold u; positivity)

instance : IsProbabilityMeasure lineageLaw := by
  unfold lineageLaw
  infer_instance

instance : IsProbabilityMeasure P := by
  unfold P
  infer_instance

lemma W_eq (n : Fin 2) (i : Fin 2) : W n i = fun ω ↦ ω n i := by
  funext ω
  simp [W, i.isLt]

lemma hasLaw_W (n : Fin 2) (i : Fin 2) : HasLaw (W n i) (expMeasure (u i)) P := by
  rw [W_eq]
  exact ((measurePreserving_eval (fun i : Fin 2 ↦ expMeasure (u i)) i).comp
    (measurePreserving_eval (fun _ : Fin 2 ↦ lineageLaw) n)).hasLaw

/-- **Non-vacuity of `IsNeutralPhase`.** Two founders whose holding times in types `0` and `1` are
independent exponential coordinates of rates `1` and `2` form a homeostatic phase with `k = 1`. -/
theorem isNeutralPhase : IsNeutralPhase P 2 1 u W where
  rate_pos i _ := by unfold u; positivity
  rate_injOn i _ j _ h := by simpa [u] using h
  measurable n i hi := by
    rw [show i = ((⟨i, by omega⟩ : Fin 2) : ℕ) from rfl, W_eq]
    fun_prop
  hasLaw n i hi := hasLaw_W n ⟨i, by omega⟩
  iIndepFun_stages n := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hasLaw_W n i).aemeasurable]
    have hmap : (fun ω (i : Fin (1 + 1)) ↦ W n i ω) = Function.eval n := by
      funext ω i
      simp [W, i.isLt]
    have hP : P.map (Function.eval n) = lineageLaw :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ lineageLaw) n).map_eq
    rw [hmap, hP]
    simp_rw [fun i : Fin 2 ↦ (hasLaw_W n i).map_eq]
    rfl
  iIndepFun_lineages := by
    have h := iIndepFun_pi (μ := fun _ : Fin 2 ↦ lineageLaw) (X := fun _ x ↦ x)
      fun _ ↦ aemeasurable_id
    convert h using 2 with n
    · funext ω i
      simp [W, i.isLt]
    · rfl

lemma hypoexpOccupancy_u_one (t : ℝ) : hypoexpOccupancy u 1 t = exp (-t) - exp (-(2 * t)) := by
  have h0 : (range 2).erase 0 = {1} := by decide
  have h1 : (range 2).erase 1 = {0} := by decide
  simp [hypoexpOccupancy, sum_range_succ, h0, h1, u]
  norm_num
  ring

/-- Each founder is in type `1` at time `t ≥ 0` with probability `e^{-t} - e^{-2t}`. -/
example (n : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | arrivalTime W n 1 ω ≤ t ∧ t < arrivalTime W n 2 ω} =
      ENNReal.ofReal (exp (-t) - exp (-(2 * t))) := by
  rw [isNeutralPhase.measure_occupancy n le_rfl ht, hypoexpOccupancy_u_one]

/-- Each founder is still in type `0` at time `t ≥ 0` with probability `e^{-t}`. -/
example (n : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | arrivalTime W n 0 ω ≤ t ∧ t < arrivalTime W n 1 ω} = ENNReal.ofReal (exp (-t)) := by
  rw [isNeutralPhase.measure_occupancy n (Nat.zero_le 1) ht]
  simp [hypoexpOccupancy, u]

/-- The type-`1` population at time `t ≥ 0` is `Binomial(2, e^{-t} - e^{-2t})`. -/
example {t : ℝ} (ht : 0 ≤ t) {q : unitInterval} (hq : (q : ℝ) = exp (-t) - exp (-(2 * t))) :
    HasLaw (typeCount W 1 t) (binomial 2 q) P :=
  isNeutralPhase.hasLaw_typeCount le_rfl ht (by rw [hq, hypoexpOccupancy_u_one])

/-- Both founders are in type `1` at time `t ≥ 0` with probability `(e^{-t} - e^{-2t})^2`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | typeCount W 1 t ω = 2} = (exp (-t) - exp (-(2 * t))) ^ 2 := by
  rw [isNeutralPhase.measureReal_typeCount_eq le_rfl ht 2, hypoexpOccupancy_u_one]
  simp

/-- The mean type-`1` population is `2 (e^{-t} - e^{-2t})`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (typeCount W 1 t ω : ℝ) ∂P = 2 * (exp (-t) - exp (-(2 * t))) := by
  rw [isNeutralPhase.integral_typeCount le_rfl ht, hypoexpOccupancy_u_one]
  norm_num

/-- Armitage–Doll for the mean type-`1` population with rates `1, 2`: it lies within `4 t²` below
the leading term `2 t`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2 * t - ∫ ω, (typeCount W 1 t ω : ℝ) ∂P ∧
      2 * t - ∫ ω, (typeCount W 1 t ω : ℝ) ∂P ≤ 4 * t ^ 2 := by
  obtain ⟨h0, h1⟩ := isNeutralPhase.integral_typeCount_armitageDoll le_rfl ht (m := 2)
    fun i hi ↦ by interval_cases i <;> norm_num [u]
  norm_num [u] at h0 h1
  exact ⟨by linarith, by linarith⟩

/-- `₂F₁(1, 1; 2; -θ) = log (1 + θ) / θ` for `θ > 0`. -/
lemma euler2F1One_one_neg {θ : ℝ} (hθ : 0 < θ) : euler2F1One 1 (-θ) = log (1 + θ) / θ := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ log (1 + θ * x) / θ)
      (x ^ ((1 : ℝ) - 1) / (1 - -θ * x)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hpos : 0 < 1 + θ * x := by nlinarith [hx.1]
    have h := ((((hasDerivAt_id x).const_mul θ).const_add 1).log hpos.ne').div_const θ
    convert h using 1
    · rfl
    · have hne : 1 + θ * x ≠ 0 := hpos.ne'
      have hθ' : θ ≠ 0 := hθ.ne'
      rw [sub_self, rpow_zero, neg_mul, sub_neg_eq_add]
      simp only [id]
      field_simp
  rw [euler2F1One, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp
  · refine (continuousOn_of_forall_continuousAt fun x hx ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hpos : 1 - -θ * x ≠ 0 := by nlinarith [hx.1]
    simp only [sub_self, rpow_zero]
    exact continuousAt_const.div (by fun_prop) hpos

/-- **Lemma 1 at `λ = u_0` with one homeostatic type.** With `k = 0` and growth rate
`λ_1 = u_0`, an exponential limit `V` of rate `1` independent of `τ'_1` gives
`E[e^{-θ X_1}] = ₂F₁(1, 1; 2; -θ) = log (1 + θ) / θ` for `θ > 0`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {N : ℕ} {v : ℕ → ℝ}
    {T : Fin N → ℕ → Ω → ℝ} (h : IsNeutralPhase Q N 0 v T) (n : Fin N) {V : Ω → ℝ}
    (hV : HasLaw V (expMeasure 1) Q) (hVτ : IndepFun V (arrivalTime T n 1) Q) {θ : ℝ}
    (hθ : 0 < θ) :
    ∫ ω, exp (-(θ * (V ω * exp (-(v 0 * arrivalTime T n 1 ω))))) ∂Q = log (1 + θ) / θ := by
  rw [h.integral_exp_neg_mul_limit n hV hVτ (h.rate_pos 0 le_rfl) hθ.le]
  simp [hypoexpCoeff, div_self (h.rate_pos 0 le_rfl).ne', euler2F1One_one_neg hθ]

/-- Before the arrival of type `k + 1` the first growing type is absent. -/
example (Z : Fin 2 → (Fin 2 → Fin 2 → ℝ) → ℝ → ℕ) (ω : Fin 2 → Fin 2 → ℝ) {t : ℝ}
    (ht : t < arrivalTime W 0 2 ω) : firstGrowingCount W 1 Z 0 t ω = 0 := by
  simp [firstGrowingCount, not_le.2 ht]

/-- The shifted clone limit: for the deterministic clone `Z(s) = ⌊e^s⌋₊`, which satisfies
`e^{-s} Z(s) → 1`, the first growing type of each lineage satisfies
`e^{-t} N^{*′}_2(t) → e^{-τ'_2}`. -/
example (n : Fin 2) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ exp (-(1 * t)) *
        (firstGrowingCount W 1 (fun _ _ s ↦ ⌊exp s⌋₊) n t ω : ℝ)) atTop
      (𝓝 (1 * exp (-(1 * arrivalTime W n 2 ω)))) := by
  refine ae_tendsto_firstGrowingCount (V := fun _ ↦ 1) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlo : ∀ s : ℝ, 1 - exp (-s) ≤ exp (-(1 * s)) * (⌊exp s⌋₊ : ℝ) := fun s ↦ by
    have h1 := Nat.lt_floor_add_one (exp s)
    rw [one_mul]
    have : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-s)]
  have hhi : ∀ s : ℝ, exp (-(1 * s)) * (⌊exp s⌋₊ : ℝ) ≤ 1 := fun s ↦ by
    have h1 := Nat.floor_le (exp_pos s).le
    rw [one_mul]
    have : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-s)]
  have hlim : Tendsto (fun s : ℝ ↦ 1 - exp (-s)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub tendsto_exp_neg_atTop_nhds_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlo hhi

/-- A clone of the first growing type has one cell at age `0` when its first clock is positive. -/
example (b d : ℝ≥0) (ω : ℕ → (ℕ → ℕ) × ℝ) (hω : ∀ j, 0 < (ω j).2) : cloneSize b d ω 0 = 1 := by
  have hq := EventJumpHold.holdRate_pos (cloneRate b d) (cloneRate_nonneg b d)
  have h₂ : (0 : ℝ) < JumpHold.jumpTime (EventJumpHold.holdRate (cloneRate b d)) 1 ω 1 := by
    simp only [JumpHold.jumpTime, sum_range_one, JumpHold.holdingTime]
    exact div_pos (hω 0) (hq _)
  exact JumpHold.path_eq_ctmcJumpChain hq (fun j ↦ (hω j).le) (k := 0)
    (by simp [JumpHold.jumpTime]) h₂

end DomainsTest.Biology.CancerGenomics.MultistageNeutralOccupancy
