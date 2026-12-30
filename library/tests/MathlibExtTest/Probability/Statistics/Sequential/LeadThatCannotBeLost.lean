/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Sequential.LeadThatCannotBeLost
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.Statistics.LeadStop

namespace MathlibExtTest.Probability.Statistics.LeadStop

/-! ## A model: independent uniform draws in `Fin n`, mapped to steps -/

-- The path law: independent uniform coordinates in `Fin n`.
noncomputable def pathLaw (n : ℕ) : Measure (ℕ → Fin n) :=
  Measure.infinitePi fun _ ↦ uniformOn (Set.univ : Set (Fin n))

instance {n : ℕ} [NeZero n] : IsProbabilityMeasure (pathLaw n) := by
  unfold pathLaw
  infer_instance

-- The steps: the coordinates mapped by `g`.
def steps {n : ℕ} (g : Fin n → ℝ) (i : ℕ) (ω : ℕ → Fin n) : ℝ := g (ω i)

theorem steps_measurable {n : ℕ} (g : Fin n → ℝ) (i : ℕ) : Measurable (steps g i) :=
  (Measurable.of_discrete (f := g)).comp (measurable_pi_apply i)

theorem steps_iIndepFun {n : ℕ} [NeZero n] (g : Fin n → ℝ) : iIndepFun (steps g) (pathLaw n) :=
  iIndepFun_infinitePi (X := fun _ ↦ g) fun _ ↦ Measurable.of_discrete

theorem map_steps {n : ℕ} [NeZero n] (g : Fin n → ℝ) (i : ℕ) :
    (pathLaw n).map (steps g i) = (uniformOn (Set.univ : Set (Fin n))).map g := by
  calc (pathLaw n).map (steps g i) = ((pathLaw n).map (fun ω ↦ ω i)).map g :=
        (Measure.map_map Measurable.of_discrete (measurable_pi_apply i)).symm
    _ = (uniformOn (Set.univ : Set (Fin n))).map g := by
        rw [pathLaw, Measure.infinitePi_map_eval]

theorem steps_identDistrib {n : ℕ} [NeZero n] (g : Fin n → ℝ) (i : ℕ) :
    IdentDistrib (steps g i) (steps g 0) (pathLaw n) (pathLaw n) :=
  ⟨(steps_measurable g i).aemeasurable, (steps_measurable g 0).aemeasurable,
    by rw [map_steps, map_steps]⟩

theorem real_steps {n : ℕ} [NeZero n] (g : Fin n → ℝ) (i : ℕ) (a : ℝ) (t : Finset (Fin n))
    (ht : ∀ k, g k = a ↔ k ∈ t) : (pathLaw n).real {ω | steps g i ω = a} = (#t : ℝ) / n := by
  have h : {ω | steps g i ω = a} = steps g i ⁻¹' {a} := rfl
  have hset : g ⁻¹' {a} = (t : Set (Fin n)) := by
    ext k
    simp [ht]
  rw [h, ← map_measureReal_apply (steps_measurable g i) (measurableSet_singleton a), map_steps,
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton a), hset,
    measureReal_def, uniformOn_univ, Measure.count_apply_finset, Fintype.card_fin,
    ENNReal.toReal_div]
  simp

-- The stopping time from its two defining properties.
theorem leadStop_eq_of {N m : ℕ} {S : ℕ → ℝ} (hm : (N : ℝ) - m ≤ |S m|)
    (hlt : ∀ n < m, |S n| < (N : ℝ) - n) : leadStop N S = m := by
  refine le_antisymm (Nat.sInf_le hm) ?_
  by_contra h
  push Not at h
  have hmem : (N : ℝ) - leadStop N S ≤ |S (leadStop N S)| :=
    Nat.sInf_mem (s := {n : ℕ | (N : ℝ) - n ≤ |S n|}) ⟨N, by simp⟩
  have := hlt _ h
  linarith

/-! ## Single sequences -/

-- With no question the comparison stops at once.
example (S : ℕ → ℝ) (hS : S 0 = 0) : leadStop 0 S = 0 :=
  leadStop_eq_of (by simp [hS]) fun n hn ↦ absurd hn (Nat.not_lt_zero n)

-- With one question it stops after it, whatever the answer.
example (x : ℕ → ℝ) : leadStop 1 (walk x) = 1 :=
  leadStop_eq_of (by simp) fun n hn ↦ by
    obtain rfl : n = 0 := by omega
    simp [walk]

-- Only ties: the comparison runs to the end (`p = q = 0`).
example (N : ℕ) : leadStop N (walk fun _ ↦ 0) = N := by
  have h := (leadStop_spec (fun _ ↦ (0 : ℝ)) N).2.1
  have hw : ∀ n, walk (fun _ ↦ (0 : ℝ)) n = 0 := fun n ↦ by simp [walk]
  rw [hw, abs_zero] at h
  have h1 := h.1
  have h2 : (N : ℝ) ≤ leadStop N (walk fun _ ↦ 0) := by linarith [h.2.1]
  have : N ≤ leadStop N (walk fun _ ↦ 0) := by exact_mod_cast h2
  omega

-- Only wins of the first model: the comparison stops at `⌈N/2⌉` (`p = 1`), here `3` for `N = 5`
-- and `3` for `N = 6`.
example : leadStop 5 (walk fun _ ↦ 1) = 3 :=
  (leadStop_spec (fun _ ↦ (1 : ℝ)) 5).2.2.2 fun _ _ ↦ rfl

example : leadStop 6 (walk fun _ ↦ 1) = 3 :=
  (leadStop_spec (fun _ ↦ (1 : ℝ)) 6).2.2.2 fun _ _ ↦ rfl

-- Three wins, then two losses, out of `5`: after `3` questions the lead `3 ≥ 5 - 3` is never
-- lost, and indeed the final sum is `1`.
def threeTwo (i : ℕ) : ℝ := if i < 3 then 1 else -1

example : walk threeTwo 5 = 1 := by
  simp [walk, threeTwo, Finset.sum_range_succ]

example : 0 ≤ walk threeTwo 5 :=
  ((leadStop_spec threeTwo 5).1 (fun i ↦ by unfold threeTwo; split_ifs <;> simp) 3
    (by norm_num)).1 (by simp [walk, threeTwo, Finset.sum_range_succ]; norm_num)

/-! ## The model `p = 1/2`, `q = 1/4` -/

-- The values `0, 1, 2, 3`, equally likely: one loss, one tie and two wins.
def g4 : Fin 4 → ℝ := ![-1, 0, 1, 1]

theorem g4_val : ∀ i ω, steps g4 i ω = -1 ∨ steps g4 i ω = 0 ∨ steps g4 i ω = 1 := by
  intro i ω
  unfold steps
  generalize ω i = k
  fin_cases k <;> simp [g4]

theorem g4_p (i : ℕ) : (pathLaw 4).real {ω | steps g4 i ω = 1} = 1 / 2 := by
  rw [real_steps g4 i 1 {2, 3} fun k ↦ by fin_cases k <;> norm_num [g4]]
  norm_num

theorem g4_q (i : ℕ) : (pathLaw 4).real {ω | steps g4 i ω = -1} = 1 / 4 := by
  rw [real_steps g4 i (-1) {0} fun k ↦ by fin_cases k <;> norm_num [g4]]
  norm_num

theorem g4_zero (i : ℕ) : (pathLaw 4).real {ω | steps g4 i ω = 0} = 1 / 4 := by
  rw [real_steps g4 i 0 {1} fun k ↦ by fin_cases k <;> norm_num [g4]]
  norm_num

theorem g4_measurable : ∀ i, Measurable (steps g4 i) := steps_measurable g4

-- The bounds for `N = 2`: `(2 - √(3/2))/(5/4) ≤ E τ ≤ 12/5`.
example : (2 - √((1 / 2 + 1 / 4) * 2)) / (1 + |1 / 2 - 1 / 4|) ≤
      ∫ ω, (leadStop 2 (walk (steps g4 · ω)) : ℝ) ∂pathLaw 4 ∧
    ∫ ω, (leadStop 2 (walk (steps g4 · ω)) : ℝ) ∂pathLaw 4 ≤ 12 / 5 := by
  have h := integral_leadStop_bounds g4_measurable (steps_iIndepFun g4) (steps_identDistrib g4)
    g4_val (g4_p 0) (g4_q 0) 2
  refine ⟨by exact_mod_cast h.2.2.1, h.2.2.2.trans (by norm_num [abs_of_pos])⟩

-- For `N = 2` the comparison stops after one question unless it is a tie.
theorem leadStop_two (ω : ℕ → Fin 4) :
    leadStop 2 (walk (steps g4 · ω)) = if steps g4 0 ω = 0 then 2 else 1 := by
  have h1 : walk (steps g4 · ω) 1 = steps g4 0 ω := by simp [walk]
  split_ifs with h
  · refine leadStop_eq_of (by norm_num) fun n hn ↦ ?_
    interval_cases n
    · simp [walk]
    · rw [h1, h]
      norm_num
  · refine leadStop_eq_of ?_ fun n hn ↦ ?_
    · rw [h1]
      rcases g4_val 0 ω with h' | h' | h'
      · rw [h']
        norm_num
      · exact absurd h' h
      · rw [h']
        norm_num
    · interval_cases n
      simp [walk]

-- The exact value for `N = 2`, `p = 1/2`, `q = 1/4`: `E τ = 5/4`.
theorem integral_leadStop_two :
    ∫ ω, (leadStop 2 (walk (steps g4 · ω)) : ℝ) ∂pathLaw 4 = 5 / 4 := by
  have hS : MeasurableSet {ω | steps g4 0 ω = 0} :=
    measurableSet_eq_fun (g4_measurable 0) measurable_const
  have h : ∀ ω, (leadStop 2 (walk (steps g4 · ω)) : ℝ) =
      1 + {ω | steps g4 0 ω = 0}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    rw [leadStop_two]
    by_cases h0 : steps g4 0 ω = 0
    · simp [h0]
      norm_num
    · simp [h0]
  rw [integral_congr_ae (ae_of_all _ h), integral_add (integrable_const _)
    ((integrable_const (1 : ℝ)).indicator hS), integral_indicator_const _ hS, integral_const,
    g4_zero, probReal_univ]
  norm_num

-- For `N = 3` the comparison stops after two questions unless they cancel.
theorem leadStop_three (ω : ℕ → Fin 4) :
    leadStop 3 (walk (steps g4 · ω)) =
      if steps g4 0 ω + steps g4 1 ω = 0 then 3 else 2 := by
  have h1 : walk (steps g4 · ω) 1 = steps g4 0 ω := by simp [walk]
  have h2 : walk (steps g4 · ω) 2 = steps g4 0 ω + steps g4 1 ω := by
    simp [walk, Finset.sum_range_succ]
  have hb : |steps g4 0 ω| < 2 := by
    rcases g4_val 0 ω with h | h | h <;> rw [h] <;> norm_num
  split_ifs with h
  · refine leadStop_eq_of (by norm_num) fun n hn ↦ ?_
    interval_cases n
    · simp [walk]
    · rw [h1]
      norm_num
      exact hb
    · rw [h2, h]
      norm_num
  · refine leadStop_eq_of ?_ fun n hn ↦ ?_
    · rw [h2]
      revert h
      rcases g4_val 0 ω with ha | ha | ha <;> rcases g4_val 1 ω with hb' | hb' | hb' <;>
        rw [ha, hb'] <;> norm_num
    · interval_cases n
      · simp [walk]
      · rw [h1]
        norm_num
        exact hb

-- Two independent questions cancel with probability `1/4 · 1/2 + 1/4 · 1/4 + 1/2 · 1/4 = 5/16`.
theorem real_cancel :
    (pathLaw 4).real {ω | steps g4 0 ω + steps g4 1 ω = 0} = 5 / 16 := by
  have hind : IndepFun (steps g4 0) (steps g4 1) (pathLaw 4) :=
    (steps_iIndepFun g4).indepFun (by decide)
  have hpair : ∀ a b : ℝ, (pathLaw 4).real (steps g4 0 ⁻¹' {a} ∩ steps g4 1 ⁻¹' {b}) =
      (pathLaw 4).real {ω | steps g4 0 ω = a} * (pathLaw 4).real {ω | steps g4 1 ω = b} := by
    intro a b
    rw [measureReal_def, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton a)
      (measurableSet_singleton b), ENNReal.toReal_mul]
    rfl
  have hset : {ω | steps g4 0 ω + steps g4 1 ω = 0} =
      ((steps g4 0 ⁻¹' {-1} ∩ steps g4 1 ⁻¹' {1}) ∪ (steps g4 0 ⁻¹' {0} ∩ steps g4 1 ⁻¹' {0})) ∪
        (steps g4 0 ⁻¹' {1} ∩ steps g4 1 ⁻¹' {-1}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    rcases g4_val 0 ω with ha | ha | ha <;> rcases g4_val 1 ω with hb | hb | hb <;>
      rw [ha, hb] <;> norm_num
  have hm : ∀ i (a : ℝ), MeasurableSet (steps g4 i ⁻¹' {a}) := fun i a ↦
    g4_measurable i (measurableSet_singleton a)
  rw [hset, measureReal_union _ ((hm 0 1).inter (hm 1 (-1))),
    measureReal_union _ ((hm 0 0).inter (hm 1 0)), hpair, hpair, hpair, g4_p, g4_q, g4_zero,
    g4_p, g4_q, g4_zero]
  · norm_num
  · rw [Set.disjoint_left]
    rintro ω ⟨ha, -⟩ ⟨hb, -⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
    rw [ha] at hb
    norm_num at hb
  · rw [Set.disjoint_left]
    rintro ω (⟨ha, -⟩ | ⟨ha, -⟩) ⟨hb, -⟩ <;>
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb <;> rw [ha] at hb <;>
      norm_num at hb

-- The exact value for `N = 3`: `E τ = 2 + 5/16 = 37/16`.
example : ∫ ω, (leadStop 3 (walk (steps g4 · ω)) : ℝ) ∂pathLaw 4 = 37 / 16 := by
  have hS : MeasurableSet {ω | steps g4 0 ω + steps g4 1 ω = 0} :=
    measurableSet_eq_fun ((g4_measurable 0).add (g4_measurable 1)) measurable_const
  have h : ∀ ω, (leadStop 3 (walk (steps g4 · ω)) : ℝ) =
      2 + {ω | steps g4 0 ω + steps g4 1 ω = 0}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    rw [leadStop_three]
    by_cases h0 : steps g4 0 ω + steps g4 1 ω = 0
    · simp [h0]
      norm_num
    · simp [h0]
  rw [integral_congr_ae (ae_of_all _ h), integral_add (integrable_const _)
    ((integrable_const (1 : ℝ)).indicator hS), integral_indicator_const _ hS, integral_const,
    real_cancel, probReal_univ]
  norm_num

/-! ## The model `p = 0.36`, `q = 0.06` with `N = 100` -/

-- Fifty equally likely values: `18` wins, `3` losses and `29` ties.
noncomputable def g50 (k : Fin 50) : ℝ := if k.val < 18 then 1 else if k.val < 21 then -1 else 0

theorem g50_val : ∀ i ω, steps g50 i ω = -1 ∨ steps g50 i ω = 0 ∨ steps g50 i ω = 1 := by
  intro i ω
  unfold steps g50
  split_ifs <;> simp

theorem g50_p : (pathLaw 50).real {ω | steps g50 0 ω = 1} = 0.36 := by
  rw [real_steps g50 0 1 (univ.filter fun k ↦ k.val < 18) fun k ↦ by
    simp only [mem_filter, mem_univ, true_and, g50]
    by_cases h : k.val < 18
    · simp [h]
    · by_cases h' : k.val < 21
      · simp [h, h']
        norm_num
      · simp [h, h']]
  rw [show (univ.filter fun k : Fin 50 ↦ k.val < 18).card = 18 by decide]
  norm_num

theorem g50_q : (pathLaw 50).real {ω | steps g50 0 ω = -1} = 0.06 := by
  rw [real_steps g50 0 (-1) (univ.filter fun k ↦ 18 ≤ k.val ∧ k.val < 21) fun k ↦ by
    simp only [mem_filter, mem_univ, true_and, g50]
    by_cases h : k.val < 18
    · simp only [h, ite_true]
      norm_num
      omega
    · by_cases h' : k.val < 21
      · simp only [h, h', ite_true, ite_false, and_true, true_iff]
        omega
      · simp only [h, h', ite_false]
        norm_num]
  rw [show (univ.filter fun k : Fin 50 ↦ 18 ≤ k.val ∧ k.val < 21).card = 3 by decide]
  norm_num

-- With `N = 100`, `p = 0.36` and `q = 0.06`: `71.9 ≤ E τ ≤ 77.7`.
example : 71.9 ≤ ∫ ω, (leadStop 100 (walk (steps g50 · ω)) : ℝ) ∂pathLaw 50 ∧
    ∫ ω, (leadStop 100 (walk (steps g50 · ω)) : ℝ) ∂pathLaw 50 ≤ 77.7 := by
  have h := integral_leadStop_bounds (steps_measurable g50) (steps_iIndepFun g50)
    (steps_identDistrib g50) g50_val g50_p g50_q 100
  have hs : √((0.36 + 0.06) * ((100 : ℕ) : ℝ)) ≤ 6.5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have habs : |(0.36 : ℝ) - 0.06| = 0.3 := by norm_num [abs_of_pos]
  rw [habs] at h
  constructor
  · refine le_trans ?_ h.2.2.1
    rw [le_div_iff₀ (by norm_num)]
    push_cast at hs ⊢
    linarith
  · refine h.2.2.2.trans ?_
    norm_num

/-! ## Only ties, and only wins -/

-- One value, always a tie (`p = q = 0`): the comparison always runs to `N`.
example (N : ℕ) : ∫ ω, (leadStop N (walk (steps (fun _ : Fin 1 ↦ (0 : ℝ)) · ω)) : ℝ)
    ∂pathLaw 1 = N := by
  have h : ∀ ω : ℕ → Fin 1, leadStop N (walk (steps (fun _ : Fin 1 ↦ (0 : ℝ)) · ω)) = N := by
    intro ω
    have hw : ∀ n, walk (steps (fun _ : Fin 1 ↦ (0 : ℝ)) · ω) n = 0 := fun n ↦ by
      simp [walk, steps]
    refine leadStop_eq_of (by simp [hw]) fun n hn ↦ ?_
    rw [hw, abs_zero, sub_pos]
    exact_mod_cast hn
  simp only [h, integral_const, probReal_univ, one_smul]

-- One value, always a win (`p = 1`): the comparison stops at `⌈7/2⌉ = 4`, which is the upper
-- bound `(7 + 1)/(1 + 1)`.
example : ∫ ω, (leadStop 7 (walk (steps (fun _ : Fin 1 ↦ (1 : ℝ)) · ω)) : ℝ) ∂pathLaw 1 = 4 := by
  have h : ∀ ω : ℕ → Fin 1, leadStop 7 (walk (steps (fun _ : Fin 1 ↦ (1 : ℝ)) · ω)) = 4 :=
    fun ω ↦ (leadStop_spec _ 7).2.2.2 fun _ _ ↦ rfl
  simp only [h, integral_const, probReal_univ, one_smul]
  norm_num

example : ∫ ω, (leadStop 7 (walk (steps (fun _ : Fin 1 ↦ (1 : ℝ)) · ω)) : ℝ) ∂pathLaw 1 ≤
    ((7 : ℕ) + 1) / (1 + |1 - 0|) := by
  have hp : (pathLaw 1).real {ω | steps (fun _ : Fin 1 ↦ (1 : ℝ)) 0 ω = 1} = 1 := by
    rw [real_steps _ 0 1 univ fun k ↦ ⟨fun _ ↦ mem_univ k, fun _ ↦ rfl⟩]
    simp
  have hq : (pathLaw 1).real {ω | steps (fun _ : Fin 1 ↦ (1 : ℝ)) 0 ω = -1} = 0 := by
    rw [real_steps _ 0 (-1) ∅ fun k ↦ by norm_num]
    simp
  exact (integral_leadStop_bounds (steps_measurable _) (steps_iIndepFun _)
    (steps_identDistrib _) (fun _ _ ↦ by simp [steps]) hp hq 7).2.2.2

/-! ## The saved share -/

-- With `p = 1/2` and `q = 1/4` the saved share tends to `(1/4)/(5/4) = 1/5`.
example : Filter.Tendsto (fun N : ℕ ↦ 1 - (∫ ω, (leadStop N (walk (steps g4 · ω)) : ℝ)
    ∂pathLaw 4) / N) Filter.atTop (nhds (1 / 5)) := by
  have h := (tendsto_integral_leadStop_div g4_measurable (steps_iIndepFun g4)
    (steps_identDistrib g4) g4_val (g4_p 0) (g4_q 0)).2.1
  have hv : |(1 / 2 : ℝ) - 1 / 4| / (1 + |(1 / 2 : ℝ) - 1 / 4|) = 1 / 5 := by
    norm_num [abs_of_pos]
  rwa [hv] at h

-- Before the stop, either model can still finish strictly ahead: after `2` questions with one
-- win and one tie out of `5`, all wins give `4 > 0` and all losses give `-2 < 0`.
def winTie (i : ℕ) : ℝ := if i = 0 then 1 else 0

theorem leadStop_winTie : leadStop 5 (walk winTie) = 4 := by
  refine leadStop_eq_of ?_ fun n hn ↦ ?_
  · simp [walk, winTie]
    norm_num
  · interval_cases n <;> simp [walk, winTie] <;> norm_num

example : 0 < walk (fun i ↦ if i < 2 then winTie i else 1) 5 ∧
    walk (fun i ↦ if i < 2 then winTie i else -1) 5 < 0 :=
  (leadStop_spec winTie 5).2.2.1 2 (by rw [leadStop_winTie]; norm_num)

-- With a step of size `1/2` the bound `|S_τ| ≤ N - τ + 1` can fail: for `N = 2` and steps
-- `1/2, 1` the stop is at `2` and `|S_2| = 3/2 > 1`.
noncomputable def halfStep (i : ℕ) : ℝ := if i = 0 then 1 / 2 else 1

example : leadStop 2 (walk halfStep) = 2 ∧ (2 : ℝ) - 2 + 1 < |walk halfStep 2| := by
  refine ⟨leadStop_eq_of ?_ fun n hn ↦ ?_, ?_⟩
  · simp [walk, halfStep]
  · interval_cases n
    · simp [walk]
    · simp [walk, halfStep]
      norm_num
  · simp [walk, halfStep, Finset.sum_range_succ]
    norm_num

end MathlibExtTest.Probability.Statistics.LeadStop
