/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.ForcedChoice

/-!
# Tests for a judge who must choose

* A concrete law: a uniform point of ten and an independent fair coin. With `w = 2/5`,
  `l = 1/5`, `t = 2/5` the variances are `14/25` without forcing and `24/25` with it, and both
  means are `1/5`; the same numbers for the average of one comparison.
* `t = 0` (`w = 7/10`, `l = 3/10`): forcing changes nothing, both variances are `21/25`.
* `t = 1`: the outcome is always `0` and the forced report is the coin, of mean `0` and variance
  `1`.
* A judge that always names the first answer in doubt, `w = 1/5`, `l = 3/10`, `t = 1/2`: the
  forced report has mean `2/5`, of the sign opposite to `d = -1/10`.
* Half of the comparisons undecided: at least twice as many forced comparisons.
* The share of wins among the decided comparisons for `w = 2/5`, `l = 1/5`, `t = 2/5`: `2/3`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open MathlibExt.Probability.Statistics.ForcedChoice

namespace MathlibExtTest.Probability.Statistics.ForcedChoice

/-! ### A concrete law -/

-- The uniform law on a finite type.
private noncomputable def unif (α : Type) [Fintype α] [MeasurableSpace α] : Measure α :=
  ((Fintype.card α : ℝ≥0∞))⁻¹ • Measure.count

-- The uniform law on a nonempty finite type is a probability measure.
private instance isProbabilityMeasure_unif (α : Type) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] : IsProbabilityMeasure (unif α) := by
  refine ⟨?_⟩
  rw [unif, smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

-- The uniform law of a finite set of ten points.
private theorem unif_real (s : Finset (Fin 10)) : (unif (Fin 10)).real (s : Set (Fin 10)) =
    s.card / 10 := by
  rw [measureReal_def, unif, smul_apply, Measure.count_apply_finset, smul_eq_mul,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_inv_mul]

-- The space of one outcome on ten points and one coin.
private noncomputable abbrev P : Measure (Fin 10 × Bool) := (unif (Fin 10)).prod (unif Bool)

-- The probability of a set of first coordinates.
private theorem P_real_fst (s : Finset (Fin 10)) :
    P.real {ω | ω.1 ∈ (s : Set (Fin 10))} = s.card / 10 := by
  have h : {ω : Fin 10 × Bool | ω.1 ∈ (s : Set (Fin 10))} = (s : Set (Fin 10)) ×ˢ Set.univ := by
    ext ω; simp
  rw [h, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def, unif_real]

-- The comparison with the value `1` on the points below `a`, `-1` on those from `a` to below
-- `c`, and `0` on the others.
@[nolint docBlame]
private noncomputable def cmp (a c : ℕ) (i : Fin 10) : ℝ :=
  if i.val < a then 1 else if i.val < c then -1 else 0

-- The sign of a coin.
@[nolint docBlame]
private noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

-- The comparison takes the values `1`, `0` and `-1`.
private theorem cmp_values (a c : ℕ) (i : Fin 10) :
    cmp a c i = 1 ∨ cmp a c i = 0 ∨ cmp a c i = -1 := by
  unfold cmp
  split_ifs <;> simp

-- The coin takes the values `1` and `-1`.
private theorem sgn_values (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

-- The probability of a level set of the comparison, from the points where it holds.
private theorem P_real_cmp (a c : ℕ) (v : ℝ) (S : Finset (Fin 10)) (k : ℕ)
    (hS : ∀ i, cmp a c i = v ↔ i ∈ S) (hk : S.card = k) :
    P.real {ω | cmp a c ω.1 = v} = k / 10 := by
  have h : {ω : Fin 10 × Bool | cmp a c ω.1 = v} = {ω | ω.1 ∈ (S : Set (Fin 10))} := by
    ext ω
    simp [hS]
  rw [h, P_real_fst, hk]

-- The probability that the coin shows `1`.
private theorem P_real_sgn : P.real {ω : Fin 10 × Bool | sgn ω.2 = 1} = 1 / 2 := by
  have h : {ω : Fin 10 × Bool | sgn ω.2 = 1} = Set.univ ×ˢ (({true} : Finset Bool) : Set Bool) := by
    ext ω
    cases ω.2 <;> simp [sgn] <;> norm_num
  rw [h, measureReal_def, Measure.prod_prod, measure_univ, one_mul, unif, smul_apply,
    Measure.count_apply_finset, smul_eq_mul]
  simp

-- The comparison and the coin are independent.
private theorem indep_cmp_sgn (a c : ℕ) :
    IndepFun (fun ω : Fin 10 × Bool ↦ cmp a c ω.1) (fun ω ↦ sgn ω.2) P :=
  indepFun_prod (measurable_of_finite _) (measurable_of_finite _)

/-! ### A fair coin -/

-- With `w = 2/5`, `l = 1/5`, `t = 2/5` and a fair coin, the variances are `14/25` without and
-- `24/25` with forcing, and the means are both `1/5`.
example : Var[fun ω : Fin 10 × Bool ↦ cmp 4 6 ω.1; P] = 14 / 25 ∧
    Var[forced (fun ω : Fin 10 × Bool ↦ cmp 4 6 ω.1) (fun ω ↦ sgn ω.2); P] = 24 / 25 ∧
    P[forced (fun ω : Fin 10 × Bool ↦ cmp 4 6 ω.1) (fun ω ↦ sgn ω.2)] = 1 / 5 := by
  obtain ⟨-, -, h1, h3, h2, -⟩ := forced_moments (μ := P) (measurable_of_finite _)
    (measurable_of_finite _) (fun ω ↦ cmp_values 4 6 ω.1) (fun ω ↦ sgn_values ω.2)
    (indep_cmp_sgn 4 6)
    (P_real_cmp 4 6 1 {0, 1, 2, 3} 4 (by intro i; fin_cases i <;> simp [cmp] <;> norm_num) rfl)
    (P_real_cmp 4 6 (-1) {4, 5} 2 (by intro i; fin_cases i <;> simp [cmp] <;> norm_num) rfl)
    (P_real_cmp 4 6 0 {6, 7, 8, 9} 4 (by intro i; fin_cases i <;> simp [cmp]) rfl)
    P_real_sgn
  refine ⟨h1.trans (by norm_num), h2.trans (by norm_num), h3.trans (by norm_num)⟩

/-! ### No undecided comparison -/

-- With `t = 0` (`w = 7/10`, `l = 3/10`) forcing changes nothing: both variances are `21/25`.
example : Var[fun ω : Fin 10 × Bool ↦ cmp 7 10 ω.1; P] = 21 / 25 ∧
    Var[forced (fun ω : Fin 10 × Bool ↦ cmp 7 10 ω.1) (fun ω ↦ sgn ω.2); P] = 21 / 25 := by
  obtain ⟨-, -, h1, -, h2, -⟩ := forced_moments (μ := P) (measurable_of_finite _)
    (measurable_of_finite _) (fun ω ↦ cmp_values 7 10 ω.1) (fun ω ↦ sgn_values ω.2)
    (indep_cmp_sgn 7 10)
    (P_real_cmp 7 10 1 {0, 1, 2, 3, 4, 5, 6} 7
      (by intro i; fin_cases i <;> simp [cmp] <;> norm_num) rfl)
    (P_real_cmp 7 10 (-1) {7, 8, 9} 3 (by intro i; fin_cases i <;> simp [cmp] <;> norm_num) rfl)
    (P_real_cmp 7 10 0 ∅ 0 (by intro i; fin_cases i <;> simp [cmp]) rfl)
    P_real_sgn
  refine ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩

/-! ### Every comparison undecided -/

-- With `t = 1` the outcome is always `0`, with variance `0`, and the forced report is the coin,
-- with mean `0` and variance `1`.
example : Var[fun ω : Fin 10 × Bool ↦ cmp 0 0 ω.1; P] = 0 ∧
    P[forced (fun ω : Fin 10 × Bool ↦ cmp 0 0 ω.1) (fun ω ↦ sgn ω.2)] = 0 ∧
    Var[forced (fun ω : Fin 10 × Bool ↦ cmp 0 0 ω.1) (fun ω ↦ sgn ω.2); P] = 1 := by
  obtain ⟨-, -, h1, h3, h2, -⟩ := forced_moments (μ := P) (measurable_of_finite _)
    (measurable_of_finite _) (fun ω ↦ cmp_values 0 0 ω.1) (fun ω ↦ sgn_values ω.2)
    (indep_cmp_sgn 0 0)
    (P_real_cmp 0 0 1 ∅ 0 (by intro i; fin_cases i <;> simp [cmp]) rfl)
    (P_real_cmp 0 0 (-1) ∅ 0 (by intro i; fin_cases i <;> simp [cmp]) rfl)
    (P_real_cmp 0 0 0 Finset.univ 10 (by intro i; fin_cases i <;> simp [cmp]) rfl)
    P_real_sgn
  refine ⟨h1.trans (by norm_num), h3.trans (by norm_num), h2.trans (by norm_num)⟩

/-! ### A habit that turns the order round -/

-- With `w = 1/5`, `l = 3/10`, `t = 1/2` and a judge that always names the first answer in doubt,
-- the forced report has mean `2/5`, of the sign opposite to `d = -1/10`.
example : P[forced (fun ω : Fin 10 × Bool ↦ cmp 2 5 ω.1) (fun _ ↦ 1)] = 2 / 5 ∧
    (1 / 5 - 3 / 10 : ℝ) * P[forced (fun ω : Fin 10 × Bool ↦ cmp 2 5 ω.1) (fun _ ↦ 1)] < 0 := by
  have hw := P_real_cmp 2 5 1 {0, 1} 2 (by intro i; fin_cases i <;> simp [cmp] <;> norm_num) rfl
  have hl := P_real_cmp 2 5 (-1) {2, 3, 4} 3
    (by intro i; fin_cases i <;> simp [cmp] <;> norm_num) rfl
  have ht := P_real_cmp 2 5 0 {5, 6, 7, 8, 9} 5
    (by intro i; fin_cases i <;> simp [cmp]) rfl
  have hb : P.real {ω : Fin 10 × Bool | (fun _ ↦ (1 : ℝ)) ω = 1} = 1 := by simp
  have hind : IndepFun (fun ω : Fin 10 × Bool ↦ cmp 2 5 ω.1) (fun _ ↦ (1 : ℝ)) P :=
    indepFun_prod (Y := fun _ : Bool ↦ (1 : ℝ)) (measurable_of_finite _) measurable_const
  obtain ⟨-, -, -, h3, -, -⟩ := forced_moments (μ := P) (measurable_of_finite _)
    measurable_const (fun ω ↦ cmp_values 2 5 ω.1) (fun _ ↦ Or.inl rfl) hind hw hl ht hb
  have hm : P[forced (fun ω : Fin 10 × Bool ↦ cmp 2 5 ω.1) (fun _ ↦ 1)] = 2 / 5 :=
    h3.trans (by norm_num)
  refine ⟨hm, by rw [hm]; norm_num⟩

/-! ### How many comparisons -/

-- With half of the comparisons undecided, at least twice as many forced comparisons are needed.
example {d : ℝ} (hd : d ^ 2 < 1 / 2) : 2 ≤ (1 - d ^ 2) / (1 - 1 / 2 - d ^ 2) := by
  have h := (forced_comparisons (d := d) (t := 1 / 2) (by norm_num) (by linarith) (m := 1)
    (n := 1) one_pos one_pos).2.1
  norm_num at h ⊢
  linarith

-- One forced comparison of the outcome with `w = 2/5`, `l = 1/5`, `t = 2/5`: the averages of one
-- comparison have the variances `14/25` and `24/25`.
example : Var[fun ω : Fin 10 × Bool ↦ (∑ _i : Fin 1, cmp 4 6 ω.1) / (1 : ℕ); P] = 14 / 25 ∧
    Var[fun ω : Fin 10 × Bool ↦ (∑ _i : Fin 1,
      forced (fun ω : Fin 10 × Bool ↦ cmp 4 6 ω.1) (fun ω ↦ sgn ω.2) ω) / (1 : ℕ); P] =
      24 / 25 := by
  have h := variance_average_forced (μ := P) (n := 1) one_pos
    (D := fun _ ω ↦ cmp 4 6 ω.1) (C := fun _ ω ↦ sgn ω.2)
    (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _)
    (fun _ ω ↦ cmp_values 4 6 ω.1) (fun _ ω ↦ sgn_values ω.2) (fun _ ↦ indep_cmp_sgn 4 6)
    (iIndepFun.of_subsingleton) (iIndepFun.of_subsingleton)
    (fun _ ↦ P_real_cmp 4 6 1 {0, 1, 2, 3} 4
      (by intro i; fin_cases i <;> simp [cmp] <;> norm_num) rfl)
    (fun _ ↦ P_real_cmp 4 6 (-1) {4, 5} 2
      (by intro i; fin_cases i <;> simp [cmp] <;> norm_num) rfl)
    (fun _ ↦ P_real_cmp 4 6 0 {6, 7, 8, 9} 4
      (by intro i; fin_cases i <;> simp [cmp]) rfl)
    (fun _ ↦ P_real_sgn)
  exact ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩

/-! ### Dropping the undecided comparisons -/

-- With `w = 2/5`, `l = 1/5`, `t = 2/5` the share of wins among the decided comparisons is `2/3`,
-- and its excess over `1/2` is `1/6 = (1/5)/(2 · 3/5)`.
example : (2 / 5 : ℝ) / (2 / 5 + 1 / 5) = 2 / 3 ∧
    (2 / 5 : ℝ) / (2 / 5 + 1 / 5) - 1 / 2 = (2 / 5 - 1 / 5) / (2 * (1 - 2 / 5)) := by
  refine ⟨by norm_num, (share_of_decided (by norm_num) (by norm_num)).1⟩

end MathlibExtTest.Probability.Statistics.ForcedChoice
