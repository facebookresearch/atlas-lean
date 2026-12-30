/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.SwingsOfBoundedMartingale
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic

/-!
# Tests: swings of a martingale with values in [0, 1]

The tests construct the fair-walk and two-coin examples and verify their required properties. The
other tests specialize the results under the stated assumptions on the process, the probability
space or the numerical parameters.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Martingale.SwingsOfBoundedMartingale

namespace MathlibExtTest.Probability.Martingale.SwingsOfBoundedMartingale

/-! ### A constant martingale -/

-- A constant process, in particular a constant martingale, has no swing of positive size.
theorem constant_no_swings {Ω : Type*} (c d : ℝ) (hd : 0 < d) (T : ℕ) (ω : Ω) :
    swingCount (fun _ _ ↦ c) d T ω = 0 := by
  simp [swingCount, hd]

-- For the constant martingale `1/2`, the mean squared distance from the start is `0`, which is
-- below `p (1 - p) = 1/4`, and the end value is not almost surely `0` or `1`.
theorem constant_half_not_extreme {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (T : ℕ) :
    ¬ ∀ᵐ ω ∂μ, (fun _ _ ↦ (1 / 2 : ℝ)) T ω = 0 ∨ (fun _ _ ↦ (1 / 2 : ℝ)) T ω = 1 := by
  have h := (total_of_squares (martingale_const ℱ μ (1 / 2 : ℝ))
    (fun _ ↦ ae_of_all _ fun _ ↦ ⟨by norm_num, by norm_num⟩) (ae_of_all _ fun _ ↦ rfl) T).2.2
  intro hae
  have := h.2 hae
  norm_num at this

/-! ### Degenerate parameters -/

-- Started at `p = 0`, a martingale with values in `[0, 1]` has mean number of swings `0` for `d >
-- 0`.
theorem start_zero_no_swings {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1) (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0) (T : ℕ) {d : ℝ}
    (hd : 0 < d) : ∫ ω, (swingCount M d T ω : ℝ) ∂μ = 0 := by
  have h := (mean_number_of_swings hM h01 h0 T hd).1
  simp only [sub_zero, zero_mul, zero_div] at h
  exact le_antisymm h (integral_nonneg fun _ ↦ Nat.cast_nonneg _)

-- For `d > 1` a process with values almost surely in `[0, 1]` has almost surely no swing of size
-- `d`.
theorem large_d_no_swings {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {M : ℕ → Ω → ℝ} (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1) (T : ℕ) {d : ℝ} (hd : 1 < d) :
    ∀ᵐ ω ∂μ, swingCount M d T ω = 0 := by
  filter_upwards [ae_all_iff.2 h01] with ω h
  simp only [swingCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ ht
  have h1 := h t
  have h2 := h (t + 1)
  have : |M (t + 1) ω - M t ω| ≤ 1 :=
    abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  linarith

/-! ### The fair walk -/

-- The fair walk on `{0, 1/2, 1}` from `1/2`: for `d = 1/2` its mean number of swings tends to `1`.
theorem fair_walk_two : ∃ W : ℕ → (ℕ → Bool) → ℝ,
    Martingale W (Filtration.piLE (X := fun _ : ℕ ↦ Bool))
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) ∧
    Tendsto (fun T : ℕ ↦ ∫ ω, (swingCount W (1 / 2) T ω : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦
      uniformOn (Set.univ : Set Bool))) atTop (𝓝 1) := by
  obtain ⟨W, hW, -, -, -, hlim⟩ := fair_walk 2 1 (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one] at hlim
  rw [show (1 : ℝ) * (2 - 1) = 1 by norm_num] at hlim
  exact ⟨W, hW, hlim⟩

-- The fair walk on `{0, 1/3, 2/3, 1}` from `1/3`: for `d = 1/3` its mean number of swings stays at
-- most `p (1 - p)/d^2 = 2` and tends to `2`.
theorem fair_walk_three : ∃ W : ℕ → (ℕ → Bool) → ℝ,
    Martingale W (Filtration.piLE (X := fun _ : ℕ ↦ Bool))
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) ∧
    (∀ T, ∫ ω, (swingCount W (1 / 3) T ω : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦
      uniformOn (Set.univ : Set Bool)) ≤ 2) ∧
    Tendsto (fun T : ℕ ↦ ∫ ω, (swingCount W (1 / 3) T ω : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦
      uniformOn (Set.univ : Set Bool))) atTop (𝓝 2) := by
  obtain ⟨W, hW, h01, h0, -, hlim⟩ := fair_walk 3 1 (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one] at h0 hlim
  rw [show (1 : ℝ) * (3 - 1) = 2 by norm_num] at hlim
  refine ⟨W, hW, fun T ↦ ?_, hlim⟩
  have h := (mean_number_of_swings hW (fun t ↦ ae_of_all _ (h01 t)) (ae_of_all _ h0) T
    (d := 1 / 3) (by norm_num)).1
  exact h.trans_eq (by norm_num)

-- One step from `1/2` to `0` or `1`, with `d = 1/2`: the mean number of swings up to time `1`
-- is `1 = p (1 - p)/d^2`, the mean squared distance from the start is `p (1 - p) = 1/4`, and
-- the value at time `1` is `0` or `1`.
theorem one_step_attains : ∃ W : ℕ → (ℕ → Bool) → ℝ,
    Martingale W (Filtration.piLE (X := fun _ : ℕ ↦ Bool))
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) ∧
    (∀ ω, W 0 ω = 1 / 2) ∧ (∀ ω, W 1 ω = 0 ∨ W 1 ω = 1) ∧
    ∫ ω, (swingCount W (1 / 2) 1 ω : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦
      uniformOn (Set.univ : Set Bool)) = (1 / 2) * (1 - 1 / 2) / (1 / 2) ^ 2 ∧
    ∫ ω, (W 1 ω - 1 / 2) ^ 2 ∂(Measure.infinitePi fun _ : ℕ ↦
      uniformOn (Set.univ : Set Bool)) = (1 / 2) * (1 - 1 / 2) := by
  obtain ⟨W, hW, h01, h0, hstep, -⟩ := fair_walk 2 1 (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one] at h0 hstep
  have h1 : ∀ ω, W 1 ω = 0 ∨ W 1 ω = 1 := fun ω ↦ by
    have := hstep 0 ω (by rw [h0]; norm_num) (by rw [h0]; norm_num)
    rw [h0, zero_add] at this
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 this with h | h
    · right; linarith
    · left; linarith
  have hwalk := (swings_of_a_walk hW (fun t ↦ ae_of_all _ (h01 t)) (ae_of_all _ h0)
    (d := 1 / 2) (by norm_num)).1 1 (fun t ht ↦ ae_of_all _ fun ω h h' ↦ by
      obtain rfl : t = 0 := by omega
      exact hstep 0 ω h h')
  have hzero : ∫ ω, W 1 ω * (1 - W 1 ω) ∂(Measure.infinitePi fun _ : ℕ ↦
      uniformOn (Set.univ : Set Bool)) = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
    rcases h1 ω with h | h <;> simp [h]
  have hsq := (total_of_squares hW (fun t ↦ ae_of_all _ (h01 t)) (ae_of_all _ h0) 1).2.2.2
    (ae_of_all _ h1)
  refine ⟨W, hW, h0, h1, ?_, hsq⟩
  rw [hzero] at hwalk
  have e : (1 / 2 : ℝ) * (1 - 1 / 2) / (1 / 2) ^ 2 = 1 := by norm_num
  rw [e]
  linarith

/-! ### A lead that is lost: the bound is reached -/

-- Two fair coins.
private noncomputable abbrev coins : Measure (Bool × Bool) :=
  (uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool))

-- Nothing is known at time `0`, the first coin at time `1`, both coins from time `2` on.
private def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq t := if t = 0 then ⊥ else if t = 1 then MeasurableSpace.comap Prod.fst inferInstance
    else inferInstance
  mono' s t hst := by
    beta_reduce
    split_ifs <;> first | omega | exact bot_le | exact le_rfl |
      exact (measurable_fst.comap_le)
  le' t := by
    split_ifs
    · exact bot_le
    · exact measurable_fst.comap_le
    · exact le_rfl

-- The probability of success: `1/4` at first, `1/2` or `0` after the first coin, and `1` exactly
-- when both coins show `true`.
private noncomputable def lead : ℕ → Bool × Bool → ℝ
  | 0, _ => 1 / 4
  | 1, ω => if ω.1 then 1 / 2 else 0
  | _ + 2, ω => if ω.1 && ω.2 then 1 else 0

-- The indicator of `true`.
private noncomputable def ind (b : Bool) : ℝ := if b then 1 else 0

-- A fair coin shows `true` with probability `1/2`.
private lemma integral_ind : ∫ b, ind b ∂(uniformOn (Set.univ : Set Bool)) = 1 / 2 := by
  rw [integral_fintype .of_finite, Fintype.sum_bool, measureReal_def, measureReal_def,
    uniformOn_univ, uniformOn_univ]
  simp [ind]

-- The probability of success is a martingale for the two coins.
private lemma martingale_lead : Martingale lead coinFiltration coins := by
  have hint : ∀ t, Integrable (lead t) coins := fun t ↦ Integrable.of_finite
  refine martingale_nat (fun t ↦ ?_) hint fun t ↦ ?_
  · rcases t with _ | _ | t
    · exact stronglyMeasurable_const
    · change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] _
      exact ((measurable_of_countable (fun b : Bool ↦ if b then (1 / 2 : ℝ) else 0)).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
    · change StronglyMeasurable[(inferInstance : MeasurableSpace (Bool × Bool))] (lead (t + 2))
      exact (measurable_of_countable (lead (t + 2))).stronglyMeasurable
  · rcases t with _ | _ | t
    · change lead 0 =ᵐ[coins] coins[lead 1 | ⊥]
      rw [condExp_bot']
      refine ae_of_all _ fun ω ↦ ?_
      have : ∫ ω, lead 1 ω ∂coins = 1 / 4 := by
        have e : lead 1 = fun ω : Bool × Bool ↦ (1 / 2 : ℝ) * ind ω.1 := funext fun ω ↦ by
          simp only [lead, ind]; split_ifs <;> norm_num
        rw [e, integral_const_mul, integral_fun_fst, integral_ind, probReal_univ]
        norm_num
      simp only [this]
      simp [lead]
    · change lead 1 =ᵐ[coins] coins[lead 2 | MeasurableSpace.comap Prod.fst inferInstance]
      have hle1 : MeasurableSpace.comap Prod.fst inferInstance ≤
          (inferInstance : MeasurableSpace (Bool × Bool)) := measurable_fst.comap_le
      have hle2 : MeasurableSpace.comap Prod.snd inferInstance ≤
          (inferInstance : MeasurableSpace (Bool × Bool)) := measurable_snd.comap_le
      have e : lead 2 = (fun ω : Bool × Bool ↦ ind ω.1) * (fun ω ↦ ind ω.2) := funext fun ω ↦ by
        rcases ω with ⟨_ | _, _ | _⟩ <;> simp [lead, ind]
      have hF : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
          (fun ω : Bool × Bool ↦ ind ω.1) :=
        ((measurable_of_countable ind).comp (comap_measurable Prod.fst)).stronglyMeasurable
      have hG : StronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
          (fun ω : Bool × Bool ↦ ind ω.2) :=
        ((measurable_of_countable ind).comp (comap_measurable Prod.snd)).stronglyMeasurable
      have hindep : Indep (MeasurableSpace.comap Prod.snd inferInstance)
          (MeasurableSpace.comap Prod.fst inferInstance) coins := by
        have h := indepFun_prod (μ := uniformOn (Set.univ : Set Bool))
          (ν := uniformOn (Set.univ : Set Bool)) (measurable_id (α := Bool))
          (measurable_id (α := Bool))
        rw [IndepFun_iff_Indep] at h
        exact h.symm
      have hmul := condExp_stronglyMeasurable_mul_of_bound hle1 hF
        (Integrable.of_finite (μ := coins) (f := fun ω : Bool × Bool ↦ ind ω.2)) 1
        (ae_of_all _ fun ω ↦ by simp only [ind]; split_ifs <;> simp)
      have hcs := condExp_indep_eq hle2 hle1 hG hindep
      rw [e]
      filter_upwards [hmul, hcs] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, integral_fun_snd, integral_ind, probReal_univ]
      rcases ω with ⟨_ | _, _⟩ <;> simp [lead, ind]
    · have hle : coinFiltration (t + 2) = (inferInstance : MeasurableSpace (Bool × Bool)) := by
        change (if t + 2 = 0 then ⊥ else if t + 2 = 1 then
          MeasurableSpace.comap Prod.fst inferInstance else inferInstance) = _
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false]
        rfl
      rw [hle, condExp_of_stronglyMeasurable le_rfl (measurable_of_countable _).stronglyMeasurable
        (hint _)]
      rfl

-- The probability of success reaches `1/2` with probability `1/2`, and it reaches `1/2` and ends at
-- `0` with probability `1/4`, which is the bound `p (1 - a)/a` for `p = 1/4` and `a = 1/2`.
theorem lost_lead_attains :
    coins.real {ω | ∃ t ≤ 2, 1 / 2 ≤ lead t ω} = 1 / 2 ∧
    coins.real ({ω | ∃ t ≤ 2, 1 / 2 ≤ lead t ω} ∩ {ω | lead 2 ω = 0}) = 1 / 4 ∧
    coins.real ({ω | ∃ t ≤ 2, 1 / 2 ≤ lead t ω} ∩ {ω | lead 2 ω = 0}) ≤
      1 / 4 * (1 - 1 / 2) / (1 / 2) := by
  have h01 : ∀ t, ∀ᵐ ω ∂coins, lead t ω ∈ Set.Icc 0 1 := fun t ↦ ae_of_all _ fun ω ↦ by
    rcases t with _ | _ | t <;> simp only [lead] <;> (try split_ifs) <;> norm_num
  have hbound := ((lost_leads martingale_lead h01 (ae_of_all _ fun _ ↦ rfl) 2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).2.2 (ae_of_all _ fun ω ↦ by
      simp only [lead]; split_ifs <;> simp)).1
  refine ⟨?_, ?_, hbound⟩
  · have hset : {ω | ∃ t ≤ 2, 1 / 2 ≤ lead t ω} =
        ({true} : Set Bool) ×ˢ (Set.univ : Set Bool) := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨t, ht, h⟩
        interval_cases t <;> rcases a <;> rcases b <;> revert h <;> norm_num [lead]
      · rintro ⟨ha, -⟩
        simp only [Set.mem_singleton_iff] at ha
        subst ha
        exact ⟨1, by norm_num, by norm_num [lead]⟩
    rw [hset, measureReal_prod_prod, probReal_univ, mul_one, measureReal_def, uniformOn_univ]
    simp
  have hset : {ω | ∃ t ≤ 2, 1 / 2 ≤ lead t ω} ∩ {ω | lead 2 ω = 0} =
      ({true} : Set Bool) ×ˢ ({false} : Set Bool) := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨t, ht, h⟩, h2⟩
      interval_cases t <;> rcases a <;> rcases b <;> revert h h2 <;> norm_num [lead]
    · rintro ⟨ha, hb⟩
      simp only [Set.mem_singleton_iff] at ha hb
      subst ha hb
      exact ⟨⟨1, by norm_num, by norm_num [lead]⟩, by simp [lead]⟩
  rw [hset, measureReal_prod_prod, measureReal_def, measureReal_def, uniformOn_univ,
    uniformOn_univ]
  simp
  norm_num

/-! ### The numbers of the Reading -/

section Reading

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {p : ℝ}

-- For `d = 1/5` the mean number of swings is at most `6.25`, at any horizon.
theorem reading_mean (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) (T : ℕ) : ∫ ω, (swingCount M (1 / 5) T ω : ℝ) ∂μ ≤ 6.25 := by
  have h := mean_number_of_swings hM h01 h0 T (d := 1 / 5) (by norm_num)
  have := h.1.trans h.2
  norm_num at this ⊢
  exact this

-- For `d = 1/5`, at least `48` swings have probability below `0.05`, at any horizon.
theorem reading_tail (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) (T : ℕ) :
    μ.real {ω | 48 ≤ swingCount M (1 / 5) T ω} < 0.05 := by
  obtain ⟨-, h2, h3⟩ := many_swings_are_rare hM h01 h0 T (d := 1 / 5) (by norm_num)
  refine (h3 48).trans_lt ?_
  calc (1 + 4 * p * (1 - p)) / (1 + 2 * (1 / 5 : ℝ) ^ 2) ^ 48
      ≤ 2 / (1 + 2 * (1 / 5 : ℝ) ^ 2) ^ 48 := by gcongr
    _ < 0.05 := by norm_num

-- The tail bound for `d = 1/5` is below `1` for every `p` once `n ≥ 10`, and above `1` for
-- `p = 1/2` and `n = 9`.
theorem reading_threshold (n : ℕ) (hn : 10 ≤ n) :
    (1 + 4 * p * (1 - p)) / (1 + 2 * (1 / 5 : ℝ) ^ 2) ^ n < 1 ∧
    1 < (1 + 4 * (1 / 2) * (1 - 1 / 2)) / (1 + 2 * (1 / 5 : ℝ) ^ 2) ^ 9 := by
  constructor
  · have hp : 1 + 4 * p * (1 - p) ≤ 2 := by nlinarith [sq_nonneg (2 * p - 1)]
    have hc : (2 : ℝ) < (1 + 2 * (1 / 5 : ℝ) ^ 2) ^ 10 := by norm_num
    have hcn : (1 + 2 * (1 / 5 : ℝ) ^ 2) ^ 10 ≤ (1 + 2 * (1 / 5 : ℝ) ^ 2) ^ n :=
      pow_le_pow_right₀ (by norm_num) hn
    rw [div_lt_one (by positivity)]
    linarith
  · norm_num

-- If the outcome is `0` or `1`, a lead of `9/10` is reached and then lost with probability at most
-- `p/9` (the probability of both events, not a conditional probability).
theorem reading_lost_lead (hM : Martingale M ℱ μ) (h01 : ∀ t, ∀ᵐ ω ∂μ, M t ω ∈ Set.Icc 0 1)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = p) (T : ℕ) (hT : ∀ᵐ ω ∂μ, M T ω = 0 ∨ M T ω = 1) :
    μ.real ({ω | ∃ t ≤ T, 9 / 10 ≤ M t ω} ∩ {ω | M T ω = 0}) ≤ p / 9 := by
  have h := ((lost_leads hM h01 h0 T (a := 9 / 10) (by norm_num) (by norm_num)).2.2 hT).1
  have e : p * (1 - 9 / 10) / (9 / 10) = p / 9 := by ring
  rw [e] at h
  exact h

end Reading

end MathlibExtTest.Probability.Martingale.SwingsOfBoundedMartingale
