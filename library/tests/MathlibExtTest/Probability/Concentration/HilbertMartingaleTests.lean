/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.HilbertMartingale
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the norm of a martingale in a Hilbert space

* The zero martingale: the mean of `cosh (λ ‖M_n‖)` is `1`, below the product of the
  `cosh (λ b_j)`.
* One step `±β e` on two equally likely points, with `β > 0`, a unit vector `e`, the bound `β` for
  the first increment and `0` for the others: the largest norm up to time `1` is at least `β` with
  probability `1`, against the bound `2 e^{-1/2}`.
* The walk in the plane `ℂ` whose two steps are independent and uniform among the four unit
  vectors: the largest norm up to time `2` is at least `2` with probability `1/4`, against the
  bound `2 e^{-1}`.
* For `E = ℝ` the bound on the largest norm gives the two-sided form of Azuma's bound on the last
  value.
-/

open MeasureTheory ProbabilityTheory Real Finset

open MathlibExt.Probability.Concentration.HilbertMartingale

namespace MathlibExtTest.Probability.Concentration.HilbertMartingale

/-! ### The zero martingale -/

-- The zero martingale: the mean of `cosh (λ ‖M_n‖)` is `1`, at most the product of the
-- `cosh (λ b_j)` for any bounds `b_j ≥ 0`.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k) (l : ℝ) (n : ℕ) :
    ∫ ω, cosh (l * ‖(0 : ℕ → Ω → E) n ω‖) ∂μ = 1 ∧
      ∫ ω, cosh (l * ‖(0 : ℕ → Ω → E) n ω‖) ∂μ ≤ ∏ j ∈ range n, cosh (l * b j) := by
  refine ⟨by simp, ?_⟩
  exact ((supermartingale_cosh_norm (martingale_zero E ℱ μ) (ae_of_all _ fun _ ↦ rfl)
    (fun k ↦ ae_of_all _ fun _ ↦ by simpa using hb k) l).2 n).1

/-! ### One step -/

/-- The filtration that knows nothing at time `0` and everything afterwards. -/
private def stepFiltration (Ω : Type*) [m : MeasurableSpace Ω] : Filtration ℕ m where
  seq k := if k = 0 then ⊥ else m
  mono' i j hij := by
    simp only
    split_ifs with hi hj hj
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' k := by
    split_ifs
    · exact bot_le
    · exact le_rfl

/-- At time `0` the filtration knows nothing. -/
private theorem stepFiltration_zero (Ω : Type*) [m : MeasurableSpace Ω] :
    (stepFiltration Ω : ℕ → MeasurableSpace Ω) 0 = ⊥ := by
  change (if (0 : ℕ) = 0 then (⊥ : MeasurableSpace Ω) else m) = ⊥
  rw [ite_eq_left rfl]

/-- After time `0` the filtration knows everything. -/
private theorem stepFiltration_pos (Ω : Type*) [m : MeasurableSpace Ω] {k : ℕ} (hk : k ≠ 0) :
    (stepFiltration Ω : ℕ → MeasurableSpace Ω) k = m := by
  change (if k = 0 then (⊥ : MeasurableSpace Ω) else m) = m
  rw [ite_eq_right hk]

/-- The fair law on `Bool`. -/
private noncomputable abbrev fair : Measure Bool := uniformOn Set.univ

/-- Each point has probability `1/2`. -/
private theorem fair_real_singleton (x : Bool) : fair.real {x} = 1 / 2 := by
  rw [Measure.real, uniformOn_univ]
  simp

-- One step `±β e`: the largest norm up to time `1` is at least `β` with probability `1`, and the
-- bound of the theorem is `2 e^{-1/2}`, which is at least `1`.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (e : E) (he : ‖e‖ = 1) {β : ℝ} (hβ : 0 < β) :
    let f : Bool → E := fun ω ↦ if ω then β • e else -(β • e)
    let M : ℕ → Bool → E := fun k ↦ fair[f | stepFiltration Bool k]
    let b : ℕ → ℝ := fun k ↦ if k = 0 then β else 0
    fair.real {ω | ∃ k ≤ 1, β ≤ ‖M k ω‖} = 1 ∧
      fair.real {ω | ∃ k ≤ 1, β ≤ ‖M k ω‖} ≤ 2 * exp (-β ^ 2 / (2 * ∑ j ∈ range 1, b j ^ 2)) ∧
      2 * exp (-β ^ 2 / (2 * ∑ j ∈ range 1, b j ^ 2)) = 2 * exp (-(1 / 2)) := by
  intro f M b
  have hf : ∀ ω, ‖f ω‖ = β := fun ω ↦ by
    cases ω <;> simp [f, norm_smul, he, abs_of_pos hβ]
  have hmean : ∫ ω, f ω ∂fair = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp [fair_real_singleton, f]
  have hM0 : M 0 = 0 := by
    change fair[f | (stepFiltration Bool : ℕ → MeasurableSpace Bool) 0] = 0
    rw [stepFiltration_zero, condExp_bot, hmean]
    rfl
  have hMk : ∀ k, 1 ≤ k → M k = f := fun k hk ↦ by
    change fair[f | (stepFiltration Bool : ℕ → MeasurableSpace Bool) k] = f
    rw [stepFiltration_pos Bool (by omega : k ≠ 0)]
    exact condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete Integrable.of_finite
  have hM : Martingale M (stepFiltration Bool) fair := martingale_condExp f _ fair
  have hb : ∀ k, ∀ᵐ ω ∂fair, ‖M (k + 1) ω - M k ω‖ ≤ b k := fun k ↦ ae_of_all _ fun ω ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hM0, hMk 1 le_rfl, hf, b]
    · simp [hMk (k + 1) (by omega), hMk k hk, b, (Nat.pos_iff_ne_zero.1 hk)]
  have hset : {ω | ∃ k ≤ 1, β ≤ ‖M k ω‖} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨1, le_rfl, by rw [hMk 1 le_rfl, hf]⟩
  have hB : ∑ j ∈ range 1, b j ^ 2 = β ^ 2 := by simp [b]
  refine ⟨by rw [hset]; exact probReal_univ, ?_, ?_⟩
  · exact measureReal_exists_norm_ge_le hM (ae_of_all _ fun ω ↦ by rw [hM0]; rfl) hb 1 hβ.le
      (by rw [hB]; positivity)
  · rw [hB]
    congr 2
    field_simp

-- The bound `2 e^{-1/2}` of the previous test is at least the probability `1`.
example : (1 : ℝ) ≤ 2 * exp (-(1 / 2)) := by
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul]
  have h := exp_one_lt_d9
  have : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  nlinarith [exp_pos (1 / 2)]

/-! ### A walk in the plane -/

/-- The fair law on four points. -/
private noncomputable abbrev fair4 : Measure (Fin 4) := uniformOn Set.univ

/-- Two independent fair draws. -/
private noncomputable abbrev fair44 : Measure (Fin 4 × Fin 4) := fair4.prod fair4

/-- The four unit steps of the plane `ℂ`. -/
private noncomputable def step : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

private theorem sum_step : ∑ a, step a = 0 := by simp [step, Fin.sum_univ_four]

private theorem norm_step (a : Fin 4) : ‖step a‖ = 1 := by fin_cases a <;> simp [step]

/-- Two steps of the walk reach norm `2` exactly when they are equal. -/
private theorem two_le_norm_step_add_iff (a c : Fin 4) : 2 ≤ ‖step a + step c‖ ↔ a = c := by
  have key : 2 ≤ ‖step a + step c‖ ↔ 4 ≤ ‖step a + step c‖ ^ 2 := by
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith [norm_nonneg (step a + step c)]
  rw [key, Complex.sq_norm, Complex.normSq_apply]
  fin_cases a <;> fin_cases c <;> simp [step] <;> norm_num

/-- The filtration of the walk: nothing, the first step, both steps. -/
private def walkFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4 × Fin 4)) where
  seq k := if k = 0 then ⊥ else if k = 1 then MeasurableSpace.comap Prod.fst inferInstance
    else inferInstance
  mono' i j hij := by
    simp only
    split_ifs <;> first | exact le_rfl | exact bot_le | omega | exact measurable_fst.comap_le
  le' k := by
    split_ifs <;> first | exact bot_le | exact measurable_fst.comap_le | exact le_rfl

/-- Under two independent draws the second one is independent of the first. -/
private theorem indep_snd_fst : Indep (MeasurableSpace.comap Prod.snd inferInstance)
    (MeasurableSpace.comap Prod.fst inferInstance) fair44 := by
  have h : IndepFun Prod.snd Prod.fst fair44 := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have e1 : Prod.snd ⁻¹' s ∩ Prod.fst ⁻¹' t = t ×ˢ s := by
      ext ⟨a, c⟩; simp [and_comm]
    have e2 : Prod.snd ⁻¹' s = (Set.univ : Set (Fin 4)) ×ˢ s := by ext ⟨a, c⟩; simp
    have e3 : Prod.fst ⁻¹' t = t ×ˢ (Set.univ : Set (Fin 4)) := by ext ⟨a, c⟩; simp
    rw [e1, e2, e3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
      one_mul, mul_one, mul_comm]
  exact h

/-- Each pair of draws has probability `1/16`. -/
private theorem fair44_real_singleton (x : Fin 4 × Fin 4) : fair44.real {x} = 1 / 16 := by
  rw [← Prod.mk.eta (p := x), ← Set.singleton_prod_singleton, Measure.real, Measure.prod_prod,
    uniformOn_univ, uniformOn_univ]
  simp
  norm_num

-- The plane walk with two steps among the four unit vectors: the largest norm up to time `2` is
-- at least `2` with probability `1/4`, against the bound `2 e^{-1}` of the theorem.
example :
    let g : Fin 4 × Fin 4 → ℂ := fun ω ↦ step ω.1 + step ω.2
    let M : ℕ → Fin 4 × Fin 4 → ℂ := fun k ↦ fair44[g | walkFiltration k]
    let b : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else 0
    fair44.real {ω | ∃ k ≤ 2, 2 ≤ ‖M k ω‖} = 1 / 4 ∧
      fair44.real {ω | ∃ k ≤ 2, 2 ≤ ‖M k ω‖} ≤ 2 * exp (-2 ^ 2 / (2 * ∑ j ∈ range 2, b j ^ 2)) ∧
      2 * exp (-2 ^ 2 / (2 * ∑ j ∈ range 2, b j ^ 2)) = 2 * exp (-1) := by
  intro g M b
  have hmeanfst : ∫ ω, step ω.1 ∂fair44 = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [fair44_real_singleton, Fintype.sum_prod_type, ← smul_sum, sum_const, card_univ,
      Fintype.card_fin]
    simp [sum_step]
  have hmeansnd : ∫ ω, step ω.2 ∂fair44 = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [fair44_real_singleton, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, Complex.real_smul]
    rw [← mul_sum, sum_step, mul_zero, smul_zero]
  have hint1 : Integrable (fun ω : Fin 4 × Fin 4 ↦ step ω.1) fair44 := Integrable.of_finite
  have hint2 : Integrable (fun ω : Fin 4 × Fin 4 ↦ step ω.2) fair44 := Integrable.of_finite
  have hM0 : M 0 = 0 := by
    change fair44[g | (if (0 : ℕ) = 0 then ⊥ else if (0 : ℕ) = 1 then
      MeasurableSpace.comap Prod.fst inferInstance else inferInstance :
        MeasurableSpace (Fin 4 × Fin 4))] = 0
    rw [ite_eq_left rfl, condExp_bot]
    funext ω
    rw [integral_add hint1 hint2, hmeanfst, hmeansnd, add_zero]
    rfl
  have hMk : ∀ k, 2 ≤ k → M k = g := fun k hk ↦ by
    change fair44[g | (if k = 0 then ⊥ else if k = 1 then MeasurableSpace.comap Prod.fst
      inferInstance else inferInstance : MeasurableSpace (Fin 4 × Fin 4))] = g
    rw [ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ 1)]
    exact condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete Integrable.of_finite
  have hM1 : M 1 =ᵐ[fair44] fun ω ↦ step ω.1 := by
    change fair44[g | (if (1 : ℕ) = 0 then ⊥ else if (1 : ℕ) = 1 then
      MeasurableSpace.comap Prod.fst inferInstance else inferInstance :
        MeasurableSpace (Fin 4 × Fin 4))] =ᵐ[fair44] _
    rw [ite_eq_right one_ne_zero, ite_eq_left rfl]
    have hadd := condExp_add hint1 hint2 (MeasurableSpace.comap Prod.fst inferInstance)
    have hfst : fair44[fun ω : Fin 4 × Fin 4 ↦ step ω.1 | MeasurableSpace.comap Prod.fst
        inferInstance] = fun ω ↦ step ω.1 :=
      condExp_of_stronglyMeasurable measurable_fst.comap_le
        ((StronglyMeasurable.of_discrete (f := step)).comp_measurable (comap_measurable _))
        hint1
    have hsnd := condExp_indep_eq measurable_snd.comap_le measurable_fst.comap_le
      ((StronglyMeasurable.of_discrete (f := step)).comp_measurable (comap_measurable Prod.snd))
      indep_snd_fst
    filter_upwards [hadd, hsnd] with ω h1 h2
    change fair44[(fun ω : Fin 4 × Fin 4 ↦ step ω.1) + fun ω ↦ step ω.2 |
      MeasurableSpace.comap Prod.fst inferInstance] ω = step ω.1
    rw [h1, Pi.add_apply, hfst]
    simp only [Function.comp_def] at h2
    rw [h2, hmeansnd, add_zero]
  have hM : Martingale M walkFiltration fair44 := martingale_condExp g _ fair44
  have hb : ∀ k, ∀ᵐ ω ∂fair44, ‖M (k + 1) ω - M k ω‖ ≤ b k := by
    intro k
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · filter_upwards [hM1] with ω h
        simp [hM0, h, norm_step, b]
      · filter_upwards [hM1] with ω h
        rw [hMk 2 le_rfl, h]
        simp [g, norm_step, b]
    · exact ae_of_all _ fun ω ↦ by
        simp [hMk (k + 1) (by omega), hMk k hk, b, show ¬ k ≤ 1 by omega]
  have hB : ∑ j ∈ range 2, b j ^ 2 = 2 := by
    rw [sum_range_succ, sum_range_succ, sum_range_zero]
    simp [b]
    norm_num
  have hdiag : fair44.real {ω | ω.1 = ω.2} = 1 / 4 := by
    have h := sum_measureReal_singleton (μ := fair44)
      (univ.filter fun ω : Fin 4 × Fin 4 ↦ ω.1 = ω.2)
    simp only [fair44_real_singleton, sum_const, coe_filter, mem_univ, true_and] at h
    rw [← h]
    have : (univ.filter fun ω : Fin 4 × Fin 4 ↦ ω.1 = ω.2).card = 4 := by decide
    rw [this]
    norm_num
  have hev : {ω | ∃ k ≤ 2, 2 ≤ ‖M k ω‖} =ᵐ[fair44] {ω | ω.1 = ω.2} := by
    filter_upwards [hM1] with ω h
    rw [← two_le_norm_step_add_iff]
    constructor
    · rintro ⟨k, hk, hk2⟩
      interval_cases k
      · simp [hM0] at hk2; linarith
      · rw [h, norm_step] at hk2; linarith
      · rwa [hMk 2 le_rfl] at hk2
    · intro h2
      exact ⟨2, le_rfl, by rw [hMk 2 le_rfl]; exact h2⟩
  refine ⟨by rw [measureReal_congr hev, hdiag], ?_, ?_⟩
  · exact measureReal_exists_norm_ge_le hM (ae_of_all _ fun ω ↦ by rw [hM0]; rfl) hb 2
      (by norm_num) (by rw [hB]; norm_num)
  · rw [hB]
    norm_num

/-! ### The real line -/

-- For `E = ℝ` the bound on the largest norm gives the two-sided form of Azuma's bound on the
-- last value: `P(|M_n| ≥ t) ≤ 2 exp (-t² / (2 B_n))`.
example {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {b : ℕ → ℝ} (hM : Martingale M ℱ μ)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0) (hb : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ b k) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hB : 0 < ∑ j ∈ range n, b j ^ 2) :
    μ.real {ω | t ≤ |M n ω|} ≤ 2 * exp (-t ^ 2 / (2 * ∑ j ∈ range n, b j ^ 2)) := by
  have hsub : {ω | t ≤ |M n ω|} ⊆ {ω | ∃ k ≤ n, t ≤ ‖M k ω‖} := fun ω hω ↦ ⟨n, le_rfl, hω⟩
  refine (measureReal_mono hsub).trans ?_
  exact measureReal_exists_norm_ge_le hM h0 (fun k ↦ (hb k).mono fun ω h ↦ by
    rwa [Real.norm_eq_abs]) n ht hB

end MathlibExtTest.Probability.Concentration.HilbertMartingale
