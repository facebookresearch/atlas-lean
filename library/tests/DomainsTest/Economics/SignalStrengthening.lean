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

-- Under the uniform prior, the trivial signal gives `matchState` the value `1 / 2`.
example : signalValue (Fin 2) uniform matchState (Signal.trivial (Fin 2)) = 1 / 2 := by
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

-- Under the uniform prior, the signal revealing the state gives `matchState` the value `1`.
example : signalValue (Fin 2) uniform matchState (revealing (Fin 2)) = 1 := by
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
