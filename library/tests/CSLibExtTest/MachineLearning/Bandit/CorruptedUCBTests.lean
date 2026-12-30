/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CorruptedUCB

/-!
# Tests for UCB with corrupted rewards

* Without corruption (`C = 0`, `Y = X`), the bounds are those of UCB: `8 log n / Δ_i² + 1 + 2K/n²`
  plays of a suboptimal arm and regret `∑_{Δ_i > 0} (8 log n / Δ_i + Δ_i) + 2K/n²`.
* An explicit corruption: the first `m` observed rewards of one arm are `1 - X`, a total change of
  at most `m`. The run that plays the least arm of largest index is measurable, and the theorem
  applies to it with `C = m`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.CorruptedUCB

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit

variable {K : ℕ}

/-- Without corruption (`C = 0`, the observed rewards are the true ones), a suboptimal arm is
played at most `8 log n / Δ_i² + 1 + 2K/n²` times in expectation. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NeZero K]
    {X : Fin K → ℕ → Ω → ℝ} (hXm : ∀ i s, Measurable (X i s))
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (hind : ∀ i, iIndepFun (X i) P)
    {μ : Fin K → ℝ} (hμ : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (n : ℕ) {A : ℕ → Ω → Fin K}
    (hA : ∀ t < n, Measurable (A t))
    (hplay : ∀ t < n, ∀ ω j,
      (if #{u ∈ range t | A u ω = j} = 0 then 1 else
        (∑ s ∈ range #{u ∈ range t | A u ω = j}, X j s ω) / #{u ∈ range t | A u ω = j} +
          √(2 * Real.log n / #{u ∈ range t | A u ω = j})) ≤
      (if #{u ∈ range t | A u ω = A t ω} = 0 then 1 else
        (∑ s ∈ range #{u ∈ range t | A u ω = A t ω}, X (A t ω) s ω) /
            #{u ∈ range t | A u ω = A t ω} +
          √(2 * Real.log n / #{u ∈ range t | A u ω = A t ω})))
    (i : Fin K) (hi : μ i < univ.sup' univ_nonempty μ) :
    ∫ ω, (#{u ∈ range n | A u ω = i} : ℝ) ∂P ≤
      8 * Real.log n / (univ.sup' univ_nonempty μ - μ i) ^ 2 + 1 + 2 * K / n ^ 2 := by
  have h := ((corruptedUCB_regret_le hXm hX01 hind hμ n (C := 0) X (fun i ω ↦ by simp) hA
    (fun t ht ω j ↦ by simpa using hplay t ht ω j)).1 i hi).2
  simpa using h

-- The index of an arm from its first `m` observed rewards, enlarged by `C / m`.
private noncomputable def idx (y : Fin K → ℕ → ℝ) (C : ℝ) (n : ℕ) (j : Fin K) (m : ℕ) : ℝ :=
  if m = 0 then 1 else (∑ s ∈ range m, y j s) / m + √(2 * Real.log n / m) + C / m

-- The least arm of largest value.
private noncomputable def pick [NeZero K] (v : Fin K → ℝ) : Fin K :=
  (univ.filter fun j ↦ ∀ k, v k ≤ v j).min'
    ((Finset.exists_max_image univ v univ_nonempty).elim fun j hj ↦ ⟨j, by simpa using hj.2⟩)

-- The least arm of largest value has the largest value.
private theorem le_pick [NeZero K] (v : Fin K → ℝ) (k : Fin K) : v k ≤ v (pick v) := by
  have h := Finset.min'_mem (univ.filter fun j ↦ ∀ k, v k ≤ v j)
    ((Finset.exists_max_image univ v univ_nonempty).elim fun j hj ↦ ⟨j, by simpa using hj.2⟩)
  exact (Finset.mem_filter.1 h).2 k

-- The least arm of largest value is `j` exactly when `j` has the largest value and every arm
-- before `j` has a smaller value than some arm.
private theorem pick_eq_iff [NeZero K] (v : Fin K → ℝ) (j : Fin K) :
    pick v = j ↔ (∀ k, v k ≤ v j) ∧ ∀ j' < j, ∃ k, v j' < v k := by
  constructor
  · rintro rfl
    refine ⟨le_pick v, fun j' hj' ↦ ?_⟩
    by_contra h
    push Not at h
    have : pick v ≤ j' := Finset.min'_le _ _ (by simpa using h)
    exact absurd hj' (not_lt.2 this)
  · rintro ⟨h1, h2⟩
    refine le_antisymm (Finset.min'_le _ _ (by simpa using h1)) ?_
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := h2 _ h
    exact absurd (le_pick v k) (not_le.2 hk)

-- The arms of the first `t` rounds of UCB with enlarged intervals and ties broken by the least
-- index; the entries from round `t` on are `0`.
private noncomputable def run [NeZero K] (y : Fin K → ℕ → ℝ) (C : ℝ) (n : ℕ) : ℕ → ℕ → Fin K
  | 0 => fun _ ↦ 0
  | t + 1 => fun u ↦ if u < t then run y C n t u else
      pick fun j ↦ idx y C n j #{v ∈ range t | run y C n t v = j}

-- The arms of the rounds before `t` do not change after round `t`.
private theorem run_stable [NeZero K] (y : Fin K → ℕ → ℝ) (C : ℝ) (n : ℕ) :
    ∀ t u, u < t → run y C n t u = run y C n (u + 1) u := by
  intro t
  induction t with
  | zero => intro u hu; omega
  | succ t ih =>
    intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | rfl
    · simp only [run, h, ↓reduceIte, ih u h]
    · rfl

-- The run plays, at every round, an arm of largest index.
private theorem run_play [NeZero K] (y : Fin K → ℕ → ℝ) (C : ℝ) (n t : ℕ) (j : Fin K) :
    idx y C n j #{u ∈ range t | run y C n (u + 1) u = j} ≤
      idx y C n (run y C n (t + 1) t)
        #{u ∈ range t | run y C n (u + 1) u = run y C n (t + 1) t} := by
  set a : ℕ → Fin K := fun t ↦ run y C n (t + 1) t with ha
  change idx y C n j #{u ∈ range t | a u = j} ≤ idx y C n (a t) #{u ∈ range t | a u = a t}
  have hcount : ∀ i, #{u ∈ range t | a u = i} = #{u ∈ range t | run y C n t u = i} := fun i ↦ by
    congr 1
    refine Finset.filter_congr fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    rw [run_stable y C n t u hu]
  have hat : a t = pick fun j ↦ idx y C n j #{v ∈ range t | run y C n t v = j} := by
    simp only [a, run, lt_irrefl, ↓reduceIte]
  rw [hcount, hcount, hat]
  exact le_pick (fun j ↦ idx y C n j #{v ∈ range t | run y C n t v = j}) j

-- The least arm of largest value of measurable values is measurable.
private theorem measurable_pick [NeZero K] {Ω : Type*} [MeasurableSpace Ω] {v : Ω → Fin K → ℝ}
    (hv : ∀ j, Measurable fun ω ↦ v ω j) : Measurable fun ω ↦ pick (v ω) := by
  refine measurable_to_countable' fun j ↦ ?_
  have e : (fun ω ↦ pick (v ω)) ⁻¹' {j} =
      (⋂ k, {ω | v ω k ≤ v ω j}) ∩ ⋂ j' ∈ {j' : Fin K | j' < j}, ⋃ k, {ω | v ω j' < v ω k} := by
    ext ω
    simp [pick_eq_iff]
  rw [e]
  exact (MeasurableSet.iInter fun k ↦ measurableSet_le (hv k) (hv j)).inter
    (MeasurableSet.biInter (Set.to_countable _) fun j' _ ↦
      MeasurableSet.iUnion fun k ↦ measurableSet_lt (hv j') (hv k))

-- The number of rounds before `m` that play `j` is measurable when every arm is.
private theorem measurable_count {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℕ → Fin K}
    (ha : ∀ u, Measurable fun ω ↦ a ω u) (m : ℕ) (j : Fin K) :
    Measurable fun ω ↦ #{u ∈ range m | a ω u = j} := by
  simp_rw [Finset.card_filter]
  exact Finset.measurable_sum _ fun u _ ↦
    Measurable.ite ((ha u) (measurableSet_singleton j)) measurable_const measurable_const

-- The index of an arm computed from a measurable number of rewards is measurable.
private theorem measurable_idx {Ω : Type*} [MeasurableSpace Ω] {Y : Fin K → ℕ → Ω → ℝ}
    (hYm : ∀ i s, Measurable (Y i s)) (C : ℝ) (n : ℕ) (j : Fin K) {c : Ω → ℕ}
    (hc : Measurable c) : Measurable fun ω ↦ idx (fun i k ↦ Y i k ω) C n j (c ω) := by
  have h : Measurable fun p : Ω × ℕ ↦ idx (fun i k ↦ Y i k p.1) C n j p.2 := by
    refine measurable_from_prod_countable_left fun m ↦ ?_
    by_cases hm : m = 0
    · simp only [idx, hm, ↓reduceIte]
      exact measurable_const
    · simp only [idx, hm, ↓reduceIte]
      exact (((Finset.measurable_sum _ fun s _ ↦ hYm j s).div_const _).add_const _).add_const _
  exact h.comp (measurable_id.prodMk hc)

-- Every arm of the run is a measurable function of a measurable table.
private theorem measurable_run [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin K → ℕ → Ω → ℝ} (hYm : ∀ i s, Measurable (Y i s)) (C : ℝ) (n : ℕ) :
    ∀ t u, Measurable fun ω ↦ run (fun i k ↦ Y i k ω) C n t u := by
  intro t
  induction t with
  | zero => intro u; simp only [run]; exact measurable_const
  | succ t ih =>
    intro u
    by_cases hu : u < t
    · simp only [run, hu, ↓reduceIte]
      exact ih u
    · simp only [run, hu, ↓reduceIte]
      exact measurable_pick fun j ↦ measurable_idx hYm C n j (measurable_count ih t j)

-- The corruption that replaces the first `m` rewards of the arm `b` by `1 - X`.
private def flip {Ω' : Type*} (X : Fin K → ℕ → Ω' → ℝ) (b : Fin K) (m : ℕ) : Fin K → ℕ → Ω' → ℝ :=
  fun i s ω ↦ if i = b ∧ s < m then 1 - X i s ω else X i s ω

-- The corruption changes the observed rewards of each arm by at most `m` in total.
private theorem sum_abs_flip_le {Ω' : Type*} {X : Fin K → ℕ → Ω' → ℝ}
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (b : Fin K) (m n : ℕ) (i : Fin K) (ω : Ω') :
    ∑ s ∈ range n, |flip X b m i s ω - X i s ω| ≤ m := by
  calc ∑ s ∈ range n, |flip X b m i s ω - X i s ω|
      ≤ ∑ s ∈ range n, (if s < m then (1 : ℝ) else 0) := Finset.sum_le_sum fun s _ ↦ by
        unfold flip
        have h := hX01 i s ω
        split_ifs with h1 h2 h2
        · rw [abs_le]; constructor <;> linarith [h.1, h.2]
        · exact absurd h1.2 h2
        · simp
        · simp
    _ = #{s ∈ range n | s < m} := by rw [Finset.natCast_card_filter]
    _ ≤ m := by
        have : #{s ∈ range n | s < m} ≤ #(range m) := Finset.card_le_card fun s hs ↦ by
          rw [Finset.mem_filter] at hs; exact Finset.mem_range.2 hs.2
        rw [Finset.card_range] at this
        exact_mod_cast this

/-- The theorem applies to an explicit corruption, the first `m` observed rewards of one arm
being `1 - X`, and to the run that plays the least arm of largest index: its arms are measurable
and its regret is at most `∑_{Δ_i > 0} (8 log n / Δ_i + Δ_i) + 4 m (number of suboptimal arms) +
2K/n²`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NeZero K]
    {X : Fin K → ℕ → Ω → ℝ} (hXm : ∀ i s, Measurable (X i s))
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (hind : ∀ i, iIndepFun (X i) P)
    {μ : Fin K → ℝ} (hμ : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (n m : ℕ) (b : Fin K) :
    let A : ℕ → Ω → Fin K := fun t ω ↦ run (fun i k ↦ flip X b m i k ω) m n (t + 1) t
    Integrable (fun ω ↦ ∑ t ∈ range n, (univ.sup' univ_nonempty μ - μ (A t ω))) P ∧
      ∫ ω, ∑ t ∈ range n, (univ.sup' univ_nonempty μ - μ (A t ω)) ∂P ≤
        ∑ i with μ i < univ.sup' univ_nonempty μ,
          (8 * Real.log n / (univ.sup' univ_nonempty μ - μ i) +
            (univ.sup' univ_nonempty μ - μ i)) +
          4 * m * ((#{i | μ i < univ.sup' univ_nonempty μ} : ℕ) : ℝ) + 2 * K / n ^ 2 := by
  intro A
  have hYm : ∀ i s, Measurable (flip X b m i s) := fun i s ↦ by
    unfold flip
    by_cases h : i = b ∧ s < m
    · simp only [h, and_self, ↓reduceIte]; exact measurable_const.sub (hXm _ s)
    · simp only [h, ↓reduceIte]; exact hXm i s
  exact (corruptedUCB_regret_le hXm hX01 hind hμ n (C := m) (flip X b m)
    (fun i ω ↦ sum_abs_flip_le hX01 b m n i ω) (fun t _ ↦ measurable_run hYm m n (t + 1) t)
    (fun t _ ω j ↦ run_play (fun i k ↦ flip X b m i k ω) m n t j)).2

end CSLibExtTest.MachineLearning.Bandit.CorruptedUCB
