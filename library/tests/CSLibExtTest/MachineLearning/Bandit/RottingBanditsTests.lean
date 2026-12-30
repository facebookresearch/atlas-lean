/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.RottingBandits

/-!
# Rotting bandits: tests

* A run exists: at each round, play the first arm, in the order of the arms, whose index is
  largest. It is measurable for every measurable table of rewards, and the theorem applies to it.
* Constant means: the theorem gives the bound for a stationary bandit.
* One arm: the learner always plays it, and the regret is `0`.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.RottingBanditsTests

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit

variable {Ω : Type*} {k : ℕ}

open Classical in
/-- The first arm of the list `L` whose score `v` is largest, or the arm `0` if there is none. -/
noncomputable def pickArm (L : List (Fin (k + 1))) (v : Fin (k + 1) → ℝ) : Fin (k + 1) :=
  (L.find? fun a ↦ decide (∀ j, v j ≤ v a)).getD 0

-- In the order of the arms, the chosen arm has the largest score.
theorem pickArm_spec (v : Fin (k + 1) → ℝ) :
    ∀ j, v j ≤ v (pickArm (List.finRange (k + 1)) v) := by
  classical
  obtain ⟨a₀, -, hmax⟩ := Finset.exists_max_image univ v univ_nonempty
  have hsome : ((List.finRange (k + 1)).find? fun a ↦ decide (∀ j, v j ≤ v a)).isSome := by
    rw [List.find?_isSome]
    exact ⟨a₀, List.mem_finRange _, by simpa using fun j ↦ hmax j (mem_univ j)⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hsome
  have hpick : pickArm (List.finRange (k + 1)) v = a := by
    simp only [pickArm]
    rw [ha]
    rfl
  rw [hpick]
  simpa using List.find?_some ha

-- The choice is a measurable function of measurable scores.
theorem measurableSet_pickArm [MeasurableSpace Ω] (L : List (Fin (k + 1)))
    {v : Ω → Fin (k + 1) → ℝ} (hv : ∀ j, Measurable fun ω ↦ v ω j) (a₀ : Fin (k + 1)) :
    MeasurableSet {ω | pickArm L (v ω) = a₀} := by
  classical
  induction L with
  | nil =>
    simp only [pickArm, List.find?_nil, Option.getD_none]
    exact MeasurableSet.const _
  | cons a L ih =>
    have hS : MeasurableSet {ω | ∀ j, v ω j ≤ v ω a} := by
      have : {ω | ∀ j, v ω j ≤ v ω a} = ⋂ j, {ω | v ω j ≤ v ω a} := by
        ext ω
        simp
      rw [this]
      exact MeasurableSet.iInter fun j ↦ measurableSet_le (hv j) (hv a)
    have e : {ω | pickArm (a :: L) (v ω) = a₀} =
        ({ω | ∀ j, v ω j ≤ v ω a} ∩ {_ω | a = a₀}) ∪
          ({ω | ∀ j, v ω j ≤ v ω a}ᶜ ∩ {ω | pickArm L (v ω) = a₀}) := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      change (List.find? _ (a :: L)).getD 0 = a₀ ↔ _
      rw [List.find?_cons]
      by_cases h : ∀ j, v ω j ≤ v ω a
      · rw [decide_eq_true h]
        change a = a₀ ↔ _
        exact ⟨fun e ↦ Or.inl ⟨h, e⟩, fun h' ↦ h'.elim (fun h'' ↦ h''.2) fun h'' ↦ absurd h h''.1⟩
      · rw [decide_eq_false h]
        change pickArm L (v ω) = a₀ ↔ _
        exact ⟨fun e ↦ Or.inr ⟨h, e⟩, fun h' ↦ h'.elim (fun h'' ↦ absurd h''.1 h) fun h'' ↦ h''.2⟩
    rw [e]
    exact (hS.inter (MeasurableSet.const _)).union (hS.compl.inter ih)

/-- The counts of the run that plays, at each round, the first arm of largest index. -/
noncomputable def counts (n : ℕ) (X : Fin (k + 1) → ℕ → Ω → ℝ) : ℕ → Ω → Fin (k + 1) → ℕ
  | 0 => fun _ _ ↦ 0
  | t + 1 => fun ω i ↦ counts n X t ω i +
      if pickArm (List.finRange (k + 1)) (fun j ↦ rottingIndex n X j (counts n X t ω j) ω) = i
      then 1 else 0

/-- The run that plays, at each round, the first arm of largest index. -/
noncomputable def greedyRun (n : ℕ) (X : Fin (k + 1) → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    Fin (k + 1) :=
  pickArm (List.finRange (k + 1)) (fun j ↦ rottingIndex n X j (counts n X t ω j) ω)

-- The counts of the run are its pull counts.
theorem runPullCount_greedyRun (n : ℕ) (X : Fin (k + 1) → ℕ → Ω → ℝ) (t : ℕ) (i : Fin (k + 1))
    (ω : Ω) : runPullCount (greedyRun n X) t i ω = counts n X t ω i := by
  induction t with
  | zero => simp [runPullCount, counts]
  | succ t ih =>
    simp only [counts, ← ih]
    simp only [runPullCount, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h1 h2 h2
    · rw [Finset.card_insert_of_notMem (by simp)]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp

-- The index after a fixed number of observations is measurable.
theorem measurable_rottingIndex [MeasurableSpace Ω] (n : ℕ) {X : Fin (k + 1) → ℕ → Ω → ℝ}
    (hXm : ∀ i s, Measurable (X i s)) (i : Fin (k + 1)) (N : ℕ) :
    Measurable fun ω ↦ rottingIndex n X i N ω := by
  by_cases hN : N = 0
  · simp only [rottingIndex, hN, ↓reduceDIte]
    exact measurable_const
  simp only [rottingIndex, hN, ↓reduceDIte]
  have H : (Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 hN⟩⟩
  have e : (fun ω ↦ (Icc 1 N).inf' H fun h ↦ (h : ℝ)⁻¹ * ∑ j ∈ range h, X i (N - h + j) ω +
      √(2 * Real.log n / h)) = (Icc 1 N).inf' H fun h ω ↦
        (h : ℝ)⁻¹ * ∑ j ∈ range h, X i (N - h + j) ω + √(2 * Real.log n / h) := by
    funext ω
    rw [Finset.inf'_apply]
  rw [e]
  exact Finset.inf'_induction H _ (fun _ h₁ _ h₂ ↦ h₁.inf h₂) fun h _ ↦
    (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hXm i _)).add_const _

-- The run is measurable.
theorem measurableSet_greedyRun [MeasurableSpace Ω] (n : ℕ) {X : Fin (k + 1) → ℕ → Ω → ℝ}
    (hXm : ∀ i s, Measurable (X i s)) (t : ℕ) (a : Fin (k + 1)) :
    MeasurableSet {ω | greedyRun n X t ω = a} := by
  classical
  have hrun : ∀ t, (∀ c, MeasurableSet {ω | counts n X t ω = c}) →
      ∀ a, MeasurableSet {ω | greedyRun n X t ω = a} := by
    intro t hc a
    have e : {ω | greedyRun n X t ω = a} = ⋃ c, {ω | counts n X t ω = c} ∩
        {ω | pickArm (List.finRange (k + 1)) (fun j ↦ rottingIndex n X j (c j) ω) = a} := by
      ext ω
      simp only [greedyRun, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨c, hc, h⟩ ↦ hc ▸ h⟩
    rw [e]
    exact MeasurableSet.iUnion fun c ↦ (hc c).inter (measurableSet_pickArm _
      (fun j ↦ measurable_rottingIndex n hXm j (c j)) a)
  have hcnt : ∀ t c, MeasurableSet {ω | counts n X t ω = c} := by
    intro t
    induction t with
    | zero =>
      intro c
      simp only [counts]
      exact MeasurableSet.const _
    | succ t ih =>
      intro c'
      have e : {ω | counts n X (t + 1) ω = c'} = ⋃ c, ⋃ a,
          {ω | counts n X t ω = c} ∩ {ω | greedyRun n X t ω = a} ∩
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
theorem greedyRun_regret_le [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (X : Fin (k + 1) → ℕ → Ω → ℝ) (hXm : ∀ i s, Measurable (X i s))
    (hind : ∀ i, iIndepFun (X i) P) (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1)
    (μ : Fin (k + 1) → ℕ → ℝ) (hmean : ∀ i s, ∫ ω, X i s ω ∂P = μ i s)
    (hanti : ∀ i, Antitone (μ i)) (m : Fin (k + 1) → ℕ) (hm : ∑ i, m i = n) :
    ∑ i, ∑ s ∈ range (m i), μ i s -
        ∫ ω, ∑ t ∈ range n, μ (greedyRun n X t ω)
          (runPullCount (greedyRun n X) t (greedyRun n X t ω) ω) ∂P ≤
      (k + 1 : ℕ) + 2 * √(2 * (k + 1 : ℕ) * n * Real.log n) + 2 * (k + 1 : ℕ) / n :=
  rotting_bandit_regret_le X hXm hind hX01 μ hmean hanti (greedyRun n X)
    (fun t _ i ↦ measurableSet_greedyRun n hXm t i) (fun t _ ω j ↦ by
      simp only [runPullCount_greedyRun]
      exact pickArm_spec (fun j ↦ rottingIndex n X j (counts n X t ω j) ω) j) m hm

-- Constant means: the bound for a stationary bandit.
example [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (X : Fin (k + 1) → ℕ → Ω → ℝ)
    (hXm : ∀ i s, Measurable (X i s)) (hind : ∀ i, iIndepFun (X i) P)
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (ν : Fin (k + 1) → ℝ)
    (hmean : ∀ i s, ∫ ω, X i s ω ∂P = ν i) (m : Fin (k + 1) → ℕ) (hm : ∑ i, m i = n) :
    ∑ i, ∑ _s ∈ range (m i), ν i - ∫ ω, ∑ t ∈ range n, ν (greedyRun n X t ω) ∂P ≤
      (k + 1 : ℕ) + 2 * √(2 * (k + 1 : ℕ) * n * Real.log n) + 2 * (k + 1 : ℕ) / n :=
  greedyRun_regret_le X hXm hind hX01 (fun i _ ↦ ν i) hmean (fun _ ↦ antitone_const) m hm

-- One arm: it is played at every round, so the regret is `0`.
example [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (A : ℕ → Ω → Fin 1) (μ : Fin 1 → ℕ → ℝ) :
    ∑ s ∈ range n, μ 0 s - ∫ ω, ∑ t ∈ range n, μ (A t ω) (runPullCount A t (A t ω) ω) ∂P = 0 := by
  have hA : ∀ t ω, A t ω = 0 := fun t ω ↦ Subsingleton.elim _ _
  have hN : ∀ t ω, runPullCount A t 0 ω = t := fun t ω ↦ by
    simp [runPullCount, hA]
  simp [hA, hN]

end CSLibExtTest.MachineLearning.Bandit.RottingBanditsTests
