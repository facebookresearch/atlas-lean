/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.SemiBandits

/-!
# Optimism in combinatorial semi-bandits: tests

* A run exists: at each round, play the first set, in a fixed order of the family, whose index
  sum is largest. It is measurable for every measurable table of samples, and the theorem applies
  to it.
* Sets of one element (`m = 1`): the usual bandit with `K` arms.
* The family of all sets of `m` base arms.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.SemiBanditsTests

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit

variable {Ω : Type*} {K : ℕ}

open Classical in
/-- The first set of the list `L` whose score `v` is at least the score of every set of `𝒜`,
or `∅` if there is none. -/
noncomputable def pick (𝒜 : Finset (Finset (Fin K))) (L : List (Finset (Fin K)))
    (v : Finset (Fin K) → ℝ) : Finset (Fin K) :=
  (L.find? fun B ↦ decide (∀ B' ∈ 𝒜, v B' ≤ v B)).getD ∅

-- In the order of the family, the chosen set belongs to the family and has the largest score.
theorem pick_spec (𝒜 : Finset (Finset (Fin K))) (h𝒜 : 𝒜.Nonempty) (v : Finset (Fin K) → ℝ) :
    pick 𝒜 𝒜.toList v ∈ 𝒜 ∧ ∀ B' ∈ 𝒜, v B' ≤ v (pick 𝒜 𝒜.toList v) := by
  classical
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image 𝒜 v h𝒜
  have hsome : (𝒜.toList.find? fun B ↦ decide (∀ B' ∈ 𝒜, v B' ≤ v B)).isSome := by
    rw [List.find?_isSome]
    exact ⟨B₀, Finset.mem_toList.2 hB₀, by simpa using hmax⟩
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 hsome
  have hpick : pick 𝒜 𝒜.toList v = B := by
    simp only [pick]
    rw [hB]
    rfl
  rw [hpick]
  exact ⟨Finset.mem_toList.1 (List.mem_of_find?_eq_some hB), by simpa using List.find?_some hB⟩

-- The choice is a measurable function of measurable scores.
theorem measurableSet_pick [MeasurableSpace Ω] (𝒜 : Finset (Finset (Fin K)))
    (L : List (Finset (Fin K))) {v : Ω → Finset (Fin K) → ℝ}
    (hv : ∀ B, Measurable fun ω ↦ v ω B) (B₀ : Finset (Fin K)) :
    MeasurableSet {ω | pick 𝒜 L (v ω) = B₀} := by
  classical
  induction L with
  | nil =>
    simp only [pick, List.find?_nil, Option.getD_none]
    exact MeasurableSet.const _
  | cons a L ih =>
    have hS : MeasurableSet {ω | ∀ B' ∈ 𝒜, v ω B' ≤ v ω a} := by
      have : {ω | ∀ B' ∈ 𝒜, v ω B' ≤ v ω a} = ⋂ B' ∈ 𝒜, {ω | v ω B' ≤ v ω a} := by
        ext ω
        simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun B' _ ↦ measurableSet_le (hv B') (hv a)
    have e : {ω | pick 𝒜 (a :: L) (v ω) = B₀} =
        ({ω | ∀ B' ∈ 𝒜, v ω B' ≤ v ω a} ∩ {_ω | a = B₀}) ∪
          ({ω | ∀ B' ∈ 𝒜, v ω B' ≤ v ω a}ᶜ ∩ {ω | pick 𝒜 L (v ω) = B₀}) := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      change (List.find? _ (a :: L)).getD ∅ = B₀ ↔ _
      rw [List.find?_cons]
      by_cases h : ∀ B' ∈ 𝒜, v ω B' ≤ v ω a
      · rw [decide_eq_true h]
        change a = B₀ ↔ _
        exact ⟨fun e ↦ Or.inl ⟨h, e⟩, fun h' ↦ h'.elim (fun h'' ↦ h''.2) fun h'' ↦ absurd h h''.1⟩
      · rw [decide_eq_false h]
        change pick 𝒜 L (v ω) = B₀ ↔ _
        exact ⟨fun e ↦ Or.inr ⟨h, e⟩, fun h' ↦ h'.elim (fun h'' ↦ absurd h''.1 h) fun h'' ↦ h''.2⟩
    rw [e]
    exact (hS.inter (MeasurableSet.const _)).union (hS.compl.inter ih)

/-- The index sum of the set `B` for the counts `c`. -/
noncomputable def score (n : ℕ) (X : Fin K → ℕ → Ω → ℝ) (c : Fin K → ℕ) (ω : Ω)
    (B : Finset (Fin K)) : ℝ :=
  ∑ i ∈ B, semiBanditIndex n X i (c i) ω

open Classical in
/-- The counts of the run that plays, at each round, the first set in the order of the family
with the largest index sum. -/
noncomputable def counts (n : ℕ) (𝒜 : Finset (Finset (Fin K))) (X : Fin K → ℕ → Ω → ℝ) :
    ℕ → Ω → Fin K → ℕ
  | 0 => fun _ _ ↦ 0
  | t + 1 => fun ω i ↦ counts n 𝒜 X t ω i +
      if i ∈ pick 𝒜 𝒜.toList (score n X (counts n 𝒜 X t ω) ω) then 1 else 0

/-- The run that plays, at each round, the first set in the order of the family with the
largest index sum. -/
noncomputable def greedyRun (n : ℕ) (𝒜 : Finset (Finset (Fin K))) (X : Fin K → ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) : Finset (Fin K) :=
  pick 𝒜 𝒜.toList (score n X (counts n 𝒜 X t ω) ω)

-- The counts of the run are its pull counts.
theorem setPullCount_greedyRun (n : ℕ) (𝒜 : Finset (Finset (Fin K))) (X : Fin K → ℕ → Ω → ℝ)
    (t : ℕ) (i : Fin K) (ω : Ω) :
    setPullCount (greedyRun n 𝒜 X) t i ω = counts n 𝒜 X t ω i := by
  classical
  induction t with
  | zero => simp [setPullCount, counts]
  | succ t ih =>
    simp only [counts, ← ih]
    simp only [setPullCount, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h1 h2 h2
    · rw [Finset.card_insert_of_notMem (by simp)]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp

-- The run is measurable.
theorem measurableSet_greedyRun [MeasurableSpace Ω] (n : ℕ) (𝒜 : Finset (Finset (Fin K)))
    {X : Fin K → ℕ → Ω → ℝ} (hXm : ∀ i s, Measurable (X i s)) (t : ℕ) :
    (∀ c, MeasurableSet {ω | counts n 𝒜 X t ω = c}) ∧
      ∀ B, MeasurableSet {ω | greedyRun n 𝒜 X t ω = B} := by
  classical
  have hscore : ∀ c B, Measurable fun ω ↦ score n X c ω B := fun c B ↦
    Finset.measurable_sum _ fun i _ ↦ by
      unfold semiBanditIndex
      split_ifs
      · exact measurable_const
      · exact (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hXm i j)).add_const _
  have hrun : ∀ t, (∀ c, MeasurableSet {ω | counts n 𝒜 X t ω = c}) →
      ∀ B, MeasurableSet {ω | greedyRun n 𝒜 X t ω = B} := by
    intro t hc B
    have e : {ω | greedyRun n 𝒜 X t ω = B} =
        ⋃ c, {ω | counts n 𝒜 X t ω = c} ∩ {ω | pick 𝒜 𝒜.toList (score n X c ω) = B} := by
      ext ω
      simp only [greedyRun, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨c, hc, h⟩ ↦ hc ▸ h⟩
    rw [e]
    exact MeasurableSet.iUnion fun c ↦ (hc c).inter
      (measurableSet_pick 𝒜 𝒜.toList (fun B ↦ hscore c B) B)
  have hcnt : ∀ t c, MeasurableSet {ω | counts n 𝒜 X t ω = c} := by
    intro t
    induction t with
    | zero =>
      intro c
      simp only [counts]
      exact MeasurableSet.const _
    | succ t ih =>
      intro c'
      have e : {ω | counts n 𝒜 X (t + 1) ω = c'} = ⋃ c, ⋃ B,
          {ω | counts n 𝒜 X t ω = c} ∩ {ω | greedyRun n 𝒜 X t ω = B} ∩
            {_ω | c' = fun i ↦ c i + if i ∈ B then 1 else 0} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro h
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          rw [← h]
          rfl
        · rintro ⟨c, B, ⟨hc, hB⟩, h⟩
          rw [h, ← hc, ← hB]
          rfl
      rw [e]
      exact MeasurableSet.iUnion fun c ↦ MeasurableSet.iUnion fun B ↦
        ((ih c).inter (hrun t ih B)).inter (MeasurableSet.const _)
  exact ⟨hcnt t, hrun t (hcnt t)⟩

-- The theorem applies to the run.
theorem greedyRun_regret_le [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ} (hn : 1 ≤ n) (𝒜 : Finset (Finset (Fin K))) (h𝒜 : 𝒜.Nonempty)
    (hm : ∀ B ∈ 𝒜, #B ≤ m) (X : Fin K → ℕ → Ω → ℝ) (hXm : ∀ i s, Measurable (X i s))
    (hind : ∀ i, iIndepFun (X i) P) (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1)
    (μ : Fin K → ℝ) (hmean : ∀ i s, ∫ ω, X i s ω ∂P = μ i) :
    ∫ ω, ∑ t ∈ range n, (𝒜.sup' h𝒜 (fun B ↦ ∑ i ∈ B, μ i) -
        ∑ i ∈ greedyRun n 𝒜 X t ω, μ i) ∂P ≤
      K + 4 * √(2 * m * K * n * Real.log n) + 2 * m * K / (n : ℝ) ^ 2 := by
  classical
  refine semiBandit_regret_le hn 𝒜 h𝒜 hm X hXm hind hX01 μ hmean (greedyRun n 𝒜 X)
    (fun _ _ _ ↦ (pick_spec 𝒜 h𝒜 _).1) (fun t _ i ↦ ?_) (fun t _ ω B hB ↦ ?_)
  · have e : {ω | i ∈ greedyRun n 𝒜 X t ω} =
        ⋃ B ∈ (univ.filter fun B : Finset (Fin K) ↦ i ∈ B),
          {ω | greedyRun n 𝒜 X t ω = B} := by
      ext ω
      simp
    rw [e]
    exact Finset.measurableSet_biUnion _ fun B _ ↦ (measurableSet_greedyRun n 𝒜 hXm t).2 B
  · simp only [setPullCount_greedyRun]
    exact (pick_spec 𝒜 h𝒜 (score n X (counts n 𝒜 X t ω) ω)).2 B hB

-- Sets of one element: the usual bandit with `K ≥ 1` arms, with regret at most
-- `K + 4 √(2 K n log n) + 2K/n²`.
example [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (hK : 0 < K) (X : Fin K → ℕ → Ω → ℝ) (hXm : ∀ i s, Measurable (X i s))
    (hind : ∀ i, iIndepFun (X i) P) (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1)
    (μ : Fin K → ℝ) (hmean : ∀ i s, ∫ ω, X i s ω ∂P = μ i) :
    ∫ ω, ∑ t ∈ range n, ((univ.image fun i : Fin K ↦ ({i} : Finset (Fin K))).sup'
        (Finset.image_nonempty.2 (Finset.univ_nonempty_iff.2 ⟨(⟨0, hK⟩ : Fin K)⟩))
        (fun B ↦ ∑ i ∈ B, μ i) -
        ∑ i ∈ greedyRun n (univ.image fun i : Fin K ↦ ({i} : Finset (Fin K))) X t ω, μ i) ∂P ≤
      K + 4 * √(2 * 1 * K * n * Real.log n) + 2 * 1 * K / (n : ℝ) ^ 2 := by
  have h := greedyRun_regret_le (m := 1) hn (univ.image fun i : Fin K ↦ ({i} : Finset (Fin K)))
    (Finset.image_nonempty.2 (Finset.univ_nonempty_iff.2 ⟨(⟨0, hK⟩ : Fin K)⟩)) (fun B hB ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
      simp) X hXm hind hX01 μ hmean
  exact_mod_cast h

-- All sets of `m ≤ K` base arms.
example [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ} (hn : 1 ≤ n)
    (hmK : m ≤ K) (X : Fin K → ℕ → Ω → ℝ) (hXm : ∀ i s, Measurable (X i s))
    (hind : ∀ i, iIndepFun (X i) P) (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1)
    (μ : Fin K → ℝ) (hmean : ∀ i s, ∫ ω, X i s ω ∂P = μ i) :
    ∫ ω, ∑ t ∈ range n, ((univ.powersetCard m).sup'
        (Finset.powersetCard_nonempty.2 (by simpa using hmK)) (fun B ↦ ∑ i ∈ B, μ i) -
        ∑ i ∈ greedyRun n (univ.powersetCard m) X t ω, μ i) ∂P ≤
      K + 4 * √(2 * m * K * n * Real.log n) + 2 * m * K / (n : ℝ) ^ 2 :=
  greedyRun_regret_le hn _ _ (fun _ hB ↦ (Finset.mem_powersetCard.1 hB).2.le) X hXm hind hX01
    μ hmean

end CSLibExtTest.MachineLearning.Bandit.SemiBanditsTests
