/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.SignalStrengthening
import Mathlib.MeasureTheory.Measure.Real

/-!
# Tests of the signal definitions

Joining a signal with the trivial signal keeps its realizations, and the strengthening of a
relation, applied to the trivial signal, gives the relation on the joins with it. Under the
uniform prior on two states, the decision problem with payoff vectors `(1, 0)` and `(0, 1)` has
value `1 / 2` after the trivial signal and value `1` after the signal revealing the state.

Every signal is sufficient for itself, Blackwell equivalent to itself and martingale dominates
itself, and each of its realizations lies in a realization of its belief coarsening. The trivial
signal is not sufficient for the signal revealing the state, as their join has the value `1` of
the revealing signal in that problem and the trivial signal only `1 / 2`. The problem
with payoff vectors `(1, 0)` and `(0, 1)` is in Lehmann's class for the usual order on two
states, so that class is discriminating.
-/

open Domains.Economics.SignalStrengthening

-- Joining with the trivial signal keeps the realizations of `π`.
example (Ω : Type) [Fintype Ω] [Nonempty Ω] (π : Signal Ω) :
    (Signal.join Ω π (Signal.trivial Ω)).realizations = π.realizations := by
  have key : ∀ s ∈ π.realizations, s ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) = s :=
    fun s hs => Set.inter_eq_left.mpr (π.mem_subset s hs)
  ext u
  constructor
  · intro h
    simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image] at h
    obtain ⟨⟨⟨s, t⟩, hst, hstu⟩, -⟩ := h
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    have ht' : t = Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := Finset.mem_singleton.mp ht
    subst hstu
    rw [ht', key s hs]
    exact hs
  · intro hu
    simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨(u, Set.univ ×ˢ Set.Icc (0 : ℝ) 1),
      Finset.mem_product.mpr ⟨hu, Finset.mem_singleton_self _⟩, key u hu⟩, π.mem_nonempty u hu⟩

-- The strengthening of `P`, tested against the trivial signal, gives `P` on the joins.
example (Ω : Type) [Fintype Ω] [Nonempty Ω] (P : Signal Ω → Signal Ω → Prop)
    (π π' : Signal Ω) (h : strengthening Ω P π π') :
    P (Signal.join Ω π (Signal.trivial Ω)) (Signal.join Ω π' (Signal.trivial Ω)) :=
  h (Signal.trivial Ω)

/-- The uniform prior on two states. -/
private noncomputable def uniform : Fin 2 → ℝ := fun _ => 1 / 2

/-- The decision problem with the two payoff vectors `(1, 0)` and `(0, 1)`. -/
private def matchState : DecisionProblem (Fin 2) :=
  ⟨{![1, 0], ![0, 1]}, ⟨![1, 0], Set.mem_insert _ _⟩, Set.Finite.isCompact (Set.toFinite _)⟩

/-- The realization `{ω} × [0, 1]` of the signal revealing the state, as an embedding. -/
private noncomputable def revealingEmb (Ω : Type) : Ω ↪ Set (Ω × ℝ) :=
  ⟨fun ω => ({ω} : Set Ω) ×ˢ Set.Icc (0 : ℝ) 1, by
    intro ω ω' h
    have h' : ({ω} : Set Ω) ×ˢ Set.Icc (0 : ℝ) 1 = ({ω'} : Set Ω) ×ˢ Set.Icc (0 : ℝ) 1 := h
    have hmem : (ω, (0 : ℝ)) ∈ ({ω'} : Set Ω) ×ˢ Set.Icc (0 : ℝ) 1 := by
      rw [← h']
      exact Set.mk_mem_prod (Set.mem_singleton ω) (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩)
    exact Set.mem_singleton_iff.mp (Set.mem_prod.mp hmem).1⟩

/-- The signal revealing the state: one realization `{ω} × [0, 1]` for each state `ω`. -/
private noncomputable def revealing (Ω : Type) [Fintype Ω] [Nonempty Ω] : Signal Ω where
  realizations := Finset.univ.map (revealingEmb Ω)
  nonempty := Finset.univ_nonempty.map
  mem_subset := by
    intro s hs
    obtain ⟨ω, -, rfl⟩ := Finset.mem_map.mp hs
    show ({ω} : Set Ω) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1
    exact Set.prod_mono (Set.subset_univ _) subset_rfl
  mem_nonempty := by
    intro s hs
    obtain ⟨ω, -, rfl⟩ := Finset.mem_map.mp hs
    exact ⟨(ω, (0 : ℝ)), Set.mk_mem_prod (Set.mem_singleton ω)
      (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩)⟩
  mem_measurable := by
    intro s hs ω'
    obtain ⟨ω, -, rfl⟩ := Finset.mem_map.mp hs
    show MeasureTheory.NullMeasurableSet
      {x : ℝ | (ω', x) ∈ ({ω} : Set Ω) ×ˢ Set.Icc (0 : ℝ) 1} MeasureTheory.volume
    have heq : {x : ℝ | (ω', x) ∈ ({ω} : Set Ω) ×ˢ Set.Icc (0 : ℝ) 1} =
        {_x : ℝ | ω' = ω} ∩ Set.Icc (0 : ℝ) 1 := by
      ext x
      simp
    rw [heq]
    exact (MeasurableSet.inter (MeasurableSet.const (ω' = ω)) measurableSet_Icc).nullMeasurableSet
  pairwise_disjoint := by
    intro s hs t ht hst
    obtain ⟨ω, -, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨ω', -, rfl⟩ := Finset.mem_map.mp ht
    have hne : ω ≠ ω' := by
      rintro rfl
      exact hst rfl
    show Disjoint (({ω} : Set Ω) ×ˢ Set.Icc (0 : ℝ) 1) (({ω'} : Set Ω) ×ˢ Set.Icc (0 : ℝ) 1)
    exact Set.disjoint_prod.mpr (Or.inl (Set.disjoint_singleton.mpr hne))
  covers := by
    ext ⟨ω, x⟩
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs, hx⟩
      obtain ⟨ω', -, rfl⟩ := Finset.mem_map.mp hs
      have hx' : (ω, x) ∈ ({ω'} : Set Ω) ×ˢ Set.Icc (0 : ℝ) 1 := hx
      exact Set.mk_mem_prod (Set.mem_univ ω) (Set.mem_prod.mp hx').2
    · intro hx
      exact ⟨_, Finset.mem_map_of_mem _ (Finset.mem_univ ω),
        (Set.mk_mem_prod (Set.mem_singleton ω) (Set.mem_prod.mp hx).2 :
          (ω, x) ∈ ({ω} : Set Ω) ×ˢ Set.Icc (0 : ℝ) 1)⟩

/-- Under `uniform`, a realization with both state probabilities at most `1`, one of them equal
to `1`, contributes `1 / 2` to the value of `matchState`. -/
private theorem realization_value (s : Set (Fin 2 × ℝ))
    (h0 : sectionProbability (Fin 2) s 0 ≤ 1) (h1 : sectionProbability (Fin 2) s 1 ≤ 1)
    (h : sectionProbability (Fin 2) s 0 = 1 ∨ sectionProbability (Fin 2) s 1 = 1) :
    sSup ((fun a : Fin 2 → ℝ => ∑ ω, uniform ω * sectionProbability (Fin 2) s ω * a ω) ''
      matchState.val) = 1 / 2 := by
  rw [show matchState.val = ({![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) from rfl]
  apply IsGreatest.csSup_eq
  constructor
  · rcases h with h | h
    · refine ⟨![1, 0], Set.mem_insert _ _, ?_⟩
      simp only [Fin.sum_univ_two, uniform, Matrix.cons_val_zero, Matrix.cons_val_one, h]
      norm_num
    · refine ⟨![0, 1], Set.mem_insert_of_mem _ rfl, ?_⟩
      simp only [Fin.sum_univ_two, uniform, Matrix.cons_val_zero, Matrix.cons_val_one, h]
      norm_num
  · rintro _ ⟨a, ha, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · simp only [Fin.sum_univ_two, uniform, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · simp only [Fin.sum_univ_two, uniform, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith

/-- Under the uniform prior, the trivial signal gives `matchState` the value `1 / 2`. -/
private theorem value_trivial :
    signalValue (Fin 2) uniform matchState (Signal.trivial (Fin 2)) = 1 / 2 := by
  have hsec : ∀ ω : Fin 2,
      sectionProbability (Fin 2) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ω = 1 := by
    intro ω
    have heq : {x : ℝ | (ω, x) ∈ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1 : Set (Fin 2 × ℝ))} =
        Set.Icc (0 : ℝ) 1 := by
      ext x
      simp
    rw [sectionProbability, heq, Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  rw [signalValue, show (Signal.trivial (Fin 2)).realizations =
    ({Set.univ ×ˢ Set.Icc (0 : ℝ) 1} : Finset (Set (Fin 2 × ℝ))) from rfl, Finset.sum_singleton]
  exact realization_value _ (hsec 0).le (hsec 1).le (Or.inl (hsec 0))

/-- Under the uniform prior, the signal revealing the state gives `matchState` the value `1`. -/
private theorem value_revealing :
    signalValue (Fin 2) uniform matchState (revealing (Fin 2)) = 1 := by
  have hsec : ∀ ω ω' : Fin 2,
      sectionProbability (Fin 2) (revealingEmb (Fin 2) ω) ω' = if ω' = ω then 1 else 0 := by
    intro ω ω'
    show sectionProbability (Fin 2) (({ω} : Set (Fin 2)) ×ˢ Set.Icc (0 : ℝ) 1) ω' = _
    split_ifs with h
    · have heq : {x : ℝ | (ω', x) ∈ ({ω} : Set (Fin 2)) ×ˢ Set.Icc (0 : ℝ) 1} =
          Set.Icc (0 : ℝ) 1 := by
        ext x
        simp [h]
      rw [sectionProbability, heq, Real.volume_real_Icc_of_le zero_le_one, sub_zero]
    · have heq : {x : ℝ | (ω', x) ∈ ({ω} : Set (Fin 2)) ×ˢ Set.Icc (0 : ℝ) 1} = ∅ := by
        ext x
        simp [h]
      rw [sectionProbability, heq, MeasureTheory.measureReal_empty]
  have hle : ∀ ω ω' : Fin 2, sectionProbability (Fin 2) (revealingEmb (Fin 2) ω) ω' ≤ 1 := by
    intro ω ω'
    rw [hsec]
    split_ifs <;> norm_num
  have hv0 := realization_value (revealingEmb (Fin 2) 0) (hle 0 0) (hle 0 1)
    (Or.inl (by rw [hsec]; simp))
  have hv1 := realization_value (revealingEmb (Fin 2) 1) (hle 1 0) (hle 1 1)
    (Or.inr (by rw [hsec]; simp))
  rw [signalValue, show (revealing (Fin 2)).realizations =
    Finset.univ.map (revealingEmb (Fin 2)) from rfl, Finset.sum_map, Fin.sum_univ_two, hv0, hv1]
  norm_num

/-- A signal joined with itself has the same realizations. -/
private theorem join_self_realizations (Ω : Type) [Fintype Ω] [Nonempty Ω] (π : Signal Ω) :
    (Signal.join Ω π π).realizations = π.realizations := by
  ext u
  constructor
  · intro h
    simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image] at h
    obtain ⟨⟨⟨s, t⟩, hst, hstu⟩, hne⟩ := h
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    subst hstu
    by_cases heq : s = t
    · subst heq
      simpa using hs
    · exact absurd hne (Set.not_nonempty_iff_eq_empty.mpr
        (Set.disjoint_iff_inter_eq_empty.mp (π.pairwise_disjoint s hs t ht heq)))
  · intro hu
    simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨(u, u), Finset.mem_product.mpr ⟨hu, hu⟩, Set.inter_self u⟩,
      by simpa using π.mem_nonempty u hu⟩

-- Every signal is sufficient for itself.
example (Ω : Type) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ) (π : Signal Ω) :
    sufficient Ω μ π π := by
  intro D
  simp only [signalValue, join_self_realizations]

-- Blackwell equivalence is reflexive.
example (Ω : Type) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ) (π : Signal Ω) :
    blackwellEquivalent Ω μ π π :=
  rfl

-- Every signal martingale dominates itself: given a realization `s'`, the other realizations
-- meet it in probability zero.
example (Ω : Type) [Fintype Ω] [Nonempty Ω] (π : Signal Ω) : martingaleDominates Ω π π := by
  intro ν _ _ s' hs' hpos
  rw [Finset.sum_eq_single s']
  · rw [Set.inter_self, div_self hpos.ne', one_smul]
  · intro s hs hne
    have hempty : s ∩ s' = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (π.pairwise_disjoint s hs s' hs' hne)
    simp [hempty, eventProbability, sectionProbability]
  · intro h
    exact absurd hs' h

-- Each realization of a signal lies in a realization of its belief coarsening.
example (Ω : Type) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ) (π : Signal Ω) :
    ∀ s ∈ π.realizations, ∃ c ∈ (Signal.beliefCoarsening Ω μ π).realizations, s ⊆ c := by
  classical
  intro s hs
  refine ⟨beliefPool Ω μ π s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, fun x hx => ?_⟩
  simp only [beliefPool, Set.mem_iUnion, Finset.mem_filter, exists_prop]
  exact ⟨s, ⟨hs, rfl⟩, hx⟩

/-- The payoff vectors of `matchState`, ordered with `(1, 0)` below `(0, 1)`: the reverse of the
lexicographic order. -/
private def revLex (a b : Fin 2 → ℝ) : Prop :=
  toLex b ≤ toLex a

private instance : IsLinearOrder (Fin 2 → ℝ) revLex where
  refl a := le_rfl (a := toLex a)
  trans _ _ _ hab hbc := le_trans hbc hab
  antisymm _ _ hab hba := toLex_inj.mp (le_antisymm hba hab)
  total a b := le_total (toLex b) (toLex a)

/-- In the lexicographic order, `(0, 1)` lies below `(1, 0)`. -/
private theorem toLex_lt : toLex (![0, 1] : Fin 2 → ℝ) < toLex ![1, 0] :=
  ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simp⟩

/-- The payoff vectors of `matchState`. -/
private theorem mem_matchState {a : Fin 2 → ℝ} (ha : a ∈ matchState.val) :
    a = ![1, 0] ∨ a = ![0, 1] := by
  simpa [matchState] using ha

/-- The decision problem with payoff vectors `(1, 0)` and `(0, 1)` is monotone for the usual
order on two states. -/
private theorem matchState_mem_lehmannClass :
    matchState ∈ lehmannClass (Fin 2) (· ≤ ·) := by
  have hnot : ¬ revLex ![0, 1] ![1, 0] := not_le.mpr toLex_lt
  have hlt : revLex ![1, 0] ![0, 1] := toLex_lt.le
  refine ⟨revLex, inferInstance, ![![1, 0], ![0, 1]], ?_, ?_, ?_, ?_⟩
  · intro ω
    fin_cases ω
    · refine ⟨by simp [matchState], fun a ha hne => ?_⟩
      rcases mem_matchState ha with rfl | rfl
      · exact absurd rfl hne
      · simp
    · refine ⟨by simp [matchState], fun a ha hne => ?_⟩
      rcases mem_matchState ha with rfl | rfl
      · simp
      · exact absurd rfl hne
  · intro ω ω' h
    fin_cases ω <;> fin_cases ω'
    · exact le_rfl (a := toLex _)
    · exact hlt
    · exact absurd h (by decide)
    · exact le_rfl (a := toLex _)
  · intro ω a ha a' ha' h₁ h₂
    fin_cases ω <;> rcases mem_matchState ha with rfl | rfl <;>
      rcases mem_matchState ha' with rfl | rfl <;> simp_all
  · intro ω a ha a' ha' h₁ h₂
    fin_cases ω <;> rcases mem_matchState ha with rfl | rfl <;>
      rcases mem_matchState ha' with rfl | rfl <;> simp_all

-- Lehmann's class for the usual order on two states is discriminating: no action of
-- `matchState` is optimal in both states.
example : IsDiscriminating (Fin 2) (lehmannClass (Fin 2) (· ≤ ·)) := by
  intro ω₁ ω₂ hne
  refine ⟨matchState, matchState_mem_lehmannClass, ?_⟩
  rintro ⟨a, ha, h₁, h₂⟩
  have hv₀ : (![1, 0] : Fin 2 → ℝ) ∈ matchState.val := by simp [matchState]
  have hv₁ : (![0, 1] : Fin 2 → ℝ) ∈ matchState.val := by simp [matchState]
  have m₁ := isMaxOn_iff.mp h₁
  have m₂ := isMaxOn_iff.mp h₂
  fin_cases ω₁ <;> fin_cases ω₂
  · exact hne rfl
  · rcases mem_matchState ha with rfl | rfl
    · have := m₂ _ hv₁
      norm_num at this
    · have := m₁ _ hv₀
      norm_num at this
  · rcases mem_matchState ha with rfl | rfl
    · have := m₁ _ hv₁
      norm_num at this
    · have := m₂ _ hv₀
      norm_num at this
  · exact hne rfl

/-- Joining the trivial signal with `π` keeps the realizations of `π`. -/
private theorem trivial_join_realizations (Ω : Type) [Fintype Ω] [Nonempty Ω] (π : Signal Ω) :
    (Signal.join Ω (Signal.trivial Ω) π).realizations = π.realizations := by
  have key : ∀ s ∈ π.realizations, (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∩ s = s :=
    fun s hs => Set.inter_eq_right.mpr (π.mem_subset s hs)
  ext u
  constructor
  · intro h
    simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image] at h
    obtain ⟨⟨⟨t, s⟩, hts, htsu⟩, -⟩ := h
    obtain ⟨ht, hs⟩ := Finset.mem_product.mp hts
    have ht' : t = Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := Finset.mem_singleton.mp ht
    subst htsu
    rw [ht', key s hs]
    exact hs
  · intro hu
    simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨(Set.univ ×ˢ Set.Icc (0 : ℝ) 1, u),
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hu⟩, key u hu⟩, π.mem_nonempty u hu⟩

-- The trivial signal is not sufficient for the signal revealing the state: in `matchState`, their
-- join has the value `1` of the revealing signal, and the trivial signal alone has `1 / 2`.
example : ¬ sufficient (Fin 2) uniform (Signal.trivial (Fin 2)) (revealing (Fin 2)) := by
  intro h
  have h1 := h matchState
  have hj : signalValue (Fin 2) uniform matchState
      (Signal.join (Fin 2) (Signal.trivial (Fin 2)) (revealing (Fin 2))) =
        signalValue (Fin 2) uniform matchState (revealing (Fin 2)) := by
    simp only [signalValue, trivial_join_realizations]
  rw [hj, value_revealing, value_trivial] at h1
  norm_num at h1
