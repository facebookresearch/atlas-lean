/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ThresholdingBandits

/-!
# Thresholding bandits: tests

* For `K ≥ 1` a run exists: the first `K` rounds sample the arms `0, 1, …, K - 1`, and every later
  round samples the first arm, in the order of the arms, of least index. It is measurable for every
  measurable table of rewards, and the theorem applies to it.
* One arm: every run satisfies the hypotheses, and the bound reads `2n e^{-nΔ²/16}`.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.ThresholdingBanditsTests

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning Cslib.MachineLearning.Bandit

variable {Ω : Type*} {k : ℕ}

open Classical in
/-- The first arm of the list `L` whose score `v` is least, or the arm `0` if there is none. -/
noncomputable def pickMin (L : List (Fin (k + 1))) (v : Fin (k + 1) → ℝ) : Fin (k + 1) :=
  (L.find? fun a ↦ decide (∀ j, v a ≤ v j)).getD 0

-- In the order of the arms, the chosen arm has the least score.
theorem pickMin_spec (v : Fin (k + 1) → ℝ) :
    ∀ j, v (pickMin (List.finRange (k + 1)) v) ≤ v j := by
  classical
  obtain ⟨a₀, -, hmin⟩ := Finset.exists_min_image univ v univ_nonempty
  have hsome : ((List.finRange (k + 1)).find? fun a ↦ decide (∀ j, v a ≤ v j)).isSome := by
    rw [List.find?_isSome]
    exact ⟨a₀, List.mem_finRange _, by simpa using fun j ↦ hmin j (mem_univ j)⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hsome
  have hpick : pickMin (List.finRange (k + 1)) v = a := by
    simp only [pickMin]
    rw [ha]
    rfl
  rw [hpick]
  simpa using List.find?_some ha

-- The choice is a measurable function of measurable scores.
theorem measurableSet_pickMin [MeasurableSpace Ω] (L : List (Fin (k + 1)))
    {v : Ω → Fin (k + 1) → ℝ} (hv : ∀ j, Measurable fun ω ↦ v ω j) (a₀ : Fin (k + 1)) :
    MeasurableSet {ω | pickMin L (v ω) = a₀} := by
  classical
  induction L with
  | nil =>
    simp only [pickMin, List.find?_nil, Option.getD_none]
    exact MeasurableSet.const _
  | cons a L ih =>
    have hS : MeasurableSet {ω | ∀ j, v ω a ≤ v ω j} := by
      have : {ω | ∀ j, v ω a ≤ v ω j} = ⋂ j, {ω | v ω a ≤ v ω j} := by
        ext ω
        simp
      rw [this]
      exact MeasurableSet.iInter fun j ↦ measurableSet_le (hv a) (hv j)
    have e : {ω | pickMin (a :: L) (v ω) = a₀} =
        ({ω | ∀ j, v ω a ≤ v ω j} ∩ {_ω | a = a₀}) ∪
          ({ω | ∀ j, v ω a ≤ v ω j}ᶜ ∩ {ω | pickMin L (v ω) = a₀}) := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      change (List.find? _ (a :: L)).getD 0 = a₀ ↔ _
      rw [List.find?_cons]
      by_cases h : ∀ j, v ω a ≤ v ω j
      · rw [decide_eq_true h]
        change a = a₀ ↔ _
        exact ⟨fun e ↦ Or.inl ⟨h, e⟩, fun h' ↦ h'.elim (fun h'' ↦ h''.2) fun h'' ↦ absurd h h''.1⟩
      · rw [decide_eq_false h]
        change pickMin L (v ω) = a₀ ↔ _
        exact ⟨fun e ↦ Or.inr ⟨h, e⟩, fun h' ↦ h'.elim (fun h'' ↦ absurd h''.1 h) fun h'' ↦ h''.2⟩
    rw [e]
    exact (hS.inter (MeasurableSet.const _)).union (hS.compl.inter ih)

/-- The arm sampled at the round `t` for the counts `c`: the arm `t` in the first `k + 1`
rounds, and afterwards the first arm of least index. -/
noncomputable def choice (τ ε : ℝ) (X : Fin (k + 1) → ℕ → Ω → ℝ) (t : ℕ) (c : Fin (k + 1) → ℕ)
    (ω : Ω) : Fin (k + 1) :=
  if h : t < k + 1 then ⟨t, h⟩ else
    pickMin (List.finRange (k + 1)) fun j ↦ thresholdIndex τ ε X j (c j) ω

open Classical in
/-- The counts of the run. -/
noncomputable def counts (τ ε : ℝ) (X : Fin (k + 1) → ℕ → Ω → ℝ) : ℕ → Ω → Fin (k + 1) → ℕ
  | 0 => fun _ _ ↦ 0
  | t + 1 => fun ω i ↦ counts τ ε X t ω i + if choice τ ε X t (counts τ ε X t ω) ω = i then 1 else 0

/-- The run: the arms `0, 1, …, k` in the first `k + 1` rounds, and afterwards the first arm of
least index. -/
noncomputable def thresholdRun (τ ε : ℝ) (X : Fin (k + 1) → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    Fin (k + 1) :=
  choice τ ε X t (counts τ ε X t ω) ω

-- The counts of the run are its sample counts.
theorem count_thresholdRun (τ ε : ℝ) (X : Fin (k + 1) → ℕ → Ω → ℝ) (t : ℕ)
    (i : Fin (k + 1)) (ω : Ω) :
    Nat.count (fun u ↦ thresholdRun τ ε X u ω = i) t = counts τ ε X t ω i := by
  induction t with
  | zero => simp [counts]
  | succ t ih =>
    rw [Nat.count_succ, ih]
    simp only [counts, thresholdRun]
    congr

-- The index after a fixed number of rewards is measurable.
theorem measurable_thresholdIndex [MeasurableSpace Ω] (τ ε : ℝ) {X : Fin (k + 1) → ℕ → Ω → ℝ}
    (hXm : ∀ i s, Measurable (X i s)) (i : Fin (k + 1)) (N : ℕ) :
    Measurable fun ω ↦ thresholdIndex τ ε X i N ω :=
  measurable_const.mul (((continuous_abs.measurable.comp
    (((Finset.measurable_sum _ fun j _ ↦ hXm i j).div_const _).sub_const _))).add_const _)

-- The run is measurable.
theorem measurableSet_thresholdRun [MeasurableSpace Ω] (τ ε : ℝ)
    {X : Fin (k + 1) → ℕ → Ω → ℝ} (hXm : ∀ i s, Measurable (X i s)) (t : ℕ) (a : Fin (k + 1)) :
    MeasurableSet {ω | thresholdRun τ ε X t ω = a} := by
  classical
  have hchoice : ∀ t c a, MeasurableSet {ω | choice τ ε X t c ω = a} := by
    intro t c a
    by_cases h : t < k + 1
    · simp only [choice, h, ↓reduceDIte]
      exact MeasurableSet.const _
    · simp only [choice, h, ↓reduceDIte]
      exact measurableSet_pickMin _ (fun j ↦ measurable_thresholdIndex τ ε hXm j (c j)) a
  have hrun : ∀ t, (∀ c, MeasurableSet {ω | counts τ ε X t ω = c}) →
      ∀ a, MeasurableSet {ω | thresholdRun τ ε X t ω = a} := by
    intro t hc a
    have e : {ω | thresholdRun τ ε X t ω = a} =
        ⋃ c, {ω | counts τ ε X t ω = c} ∩ {ω | choice τ ε X t c ω = a} := by
      ext ω
      simp only [thresholdRun, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨c, hc, h⟩ ↦ hc ▸ h⟩
    rw [e]
    exact MeasurableSet.iUnion fun c ↦ (hc c).inter (hchoice t c a)
  have hcnt : ∀ t c, MeasurableSet {ω | counts τ ε X t ω = c} := by
    intro t
    induction t with
    | zero =>
      intro c
      simp only [counts]
      exact MeasurableSet.const _
    | succ t ih =>
      intro c'
      have e : {ω | counts τ ε X (t + 1) ω = c'} = ⋃ c, ⋃ a,
          {ω | counts τ ε X t ω = c} ∩ {ω | thresholdRun τ ε X t ω = a} ∩
            {_ω | c' = fun i ↦ c i + if a = i then 1 else 0} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro h
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          rw [← h]
          rfl
        · rintro ⟨c, a, ⟨hc, ha⟩, h⟩
          rw [h, ← hc, ← ha]
          rfl
      rw [e]
      exact MeasurableSet.iUnion fun c ↦ MeasurableSet.iUnion fun a ↦
        ((ih c).inter (hrun t ih a)).inter (MeasurableSet.const _)
  exact hrun t (hcnt t) a

-- The theorem applies to the run.
theorem thresholdRun_error_le [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    (X : Fin (k + 1) → ℕ → Ω → ℝ) (hXm : ∀ i s, Measurable (X i s))
    (hind : ∀ i, iIndepFun (X i) P) (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1)
    (μ : Fin (k + 1) → ℝ) (hmean : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (τ ε : ℝ) (hε : 0 ≤ ε)
    (hΔ : ∀ i, 0 < |μ i - τ| + ε) :
    P.real {ω | ∃ i, (τ + ε ≤ μ i ∧
        UCB.empMean (fun s ↦ X i s ω) (Nat.count (fun u ↦ thresholdRun τ ε X u ω = i) n) < τ) ∨
        (μ i < τ - ε ∧
        τ ≤ UCB.empMean (fun s ↦ X i s ω) (Nat.count (fun u ↦ thresholdRun τ ε X u ω = i) n))} ≤
      2 * (k + 1 : ℕ) * n * Real.exp (-(n / (16 * ∑ i, ((|μ i - τ| + ε) ^ 2)⁻¹))) := by
  refine thresholding_bandit_error_le hn X hXm hind hX01 μ hmean τ ε hε hΔ (thresholdRun τ ε X)
    (fun t _ htK ω ↦ ?_) (fun t _ htK ω j ↦ ?_)
  · have hA : ∀ u (hu : u < k + 1), thresholdRun τ ε X u ω = ⟨u, hu⟩ := fun u hu ↦ by
      simp [thresholdRun, choice, hu]
    rw [hA t htK]
    rw [Nat.count_iff_forall_not]
    intro u hu
    rw [hA u (by omega), Fin.mk.injEq]
    omega
  · simp only [count_thresholdRun]
    have h : ¬ t < k + 1 := by omega
    have e : thresholdRun τ ε X t ω = pickMin (List.finRange (k + 1))
        (fun j ↦ thresholdIndex τ ε X j (counts τ ε X t ω j) ω) := by
      simp [thresholdRun, choice, h]
    rw [e]
    exact pickMin_spec (fun j ↦ thresholdIndex τ ε X j (counts τ ε X t ω j) ω) j

-- One arm: every run satisfies the hypotheses, and the bound reads `2n e^{-nΔ²/16}` with
-- `Δ = |μ - τ| + ε`.
example [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) (X : Fin 1 → ℕ → Ω → ℝ)
    (hXm : ∀ i s, Measurable (X i s)) (hind : ∀ i, iIndepFun (X i) P)
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (μ : Fin 1 → ℝ)
    (hmean : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (τ ε : ℝ) (hε : 0 ≤ ε) (hΔ : 0 < |μ 0 - τ| + ε)
    (A : ℕ → Ω → Fin 1) :
    P.real {ω |
        (τ + ε ≤ μ 0 ∧ UCB.empMean (fun s ↦ X 0 s ω) (Nat.count (fun u ↦ A u ω = 0) n) < τ) ∨
        (μ 0 < τ - ε ∧ τ ≤ UCB.empMean (fun s ↦ X 0 s ω) (Nat.count (fun u ↦ A u ω = 0) n))} ≤
      2 * n * Real.exp (-(n * (|μ 0 - τ| + ε) ^ 2 / 16)) := by
  have hA : ∀ t ω, A t ω = 0 := fun t ω ↦ Subsingleton.elim _ _
  have h := thresholding_bandit_error_le hn X hXm hind hX01 μ hmean τ ε hε
    (fun i ↦ by rw [Subsingleton.elim i 0]; exact hΔ) A
    (fun t _ ht ω ↦ by
      have : t = 0 := by omega
      subst this
      simp)
    (fun t _ _ ω j ↦ by rw [hA t ω, Subsingleton.elim j 0])
  have e : {ω | ∃ i,
        (τ + ε ≤ μ i ∧ UCB.empMean (fun s ↦ X i s ω) (Nat.count (fun u ↦ A u ω = i) n) < τ) ∨
        (μ i < τ - ε ∧ τ ≤ UCB.empMean (fun s ↦ X i s ω) (Nat.count (fun u ↦ A u ω = i) n))} =
      {ω | (τ + ε ≤ μ 0 ∧ UCB.empMean (fun s ↦ X 0 s ω) (Nat.count (fun u ↦ A u ω = 0) n) < τ) ∨
        (μ 0 < τ - ε ∧ τ ≤ UCB.empMean (fun s ↦ X 0 s ω) (Nat.count (fun u ↦ A u ω = 0) n))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fin.exists_fin_one]
  rw [e] at h
  refine h.trans_eq ?_
  simp only [Fin.sum_univ_one, Nat.cast_one, mul_one]
  congr 3
  have : (|μ 0 - τ| + ε) ^ 2 ≠ 0 := (pow_pos hΔ 2).ne'
  field_simp

end CSLibExtTest.MachineLearning.Bandit.ThresholdingBanditsTests
