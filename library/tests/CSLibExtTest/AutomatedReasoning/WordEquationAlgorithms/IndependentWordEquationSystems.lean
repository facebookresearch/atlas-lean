/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.IndependentWordEquationSystems

/-! # Tests for independent constant-free word equations -/

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations

private def mustX : Equation Bool := .ofWords [true] []
private def mustY : Equation Bool := .ofWords [false] []
private def swap : Equation Bool := .ofWords [true, false] [false, true]
private def noop : Equation Bool := .ofWords [true] [true]
private def onlyX (x : Bool) : List Bool := if x then [true] else []
private def onlyY (x : Bool) : List Bool := if x then [] else [false]
private def both : System Bool := {mustX, mustY}

example : swap.symbolLength = 4 ∧ swap.occurrences true = 2 := by decide +kernel
example : swap.IsBalanced := by
  intro x
  cases x <;> decide +kernel
example : ¬ mustY.IsBalanced := fun h => by
  have hh := h false
  exact (by decide : (1 : Nat) ≠ 0) hh
example : noop.IsTrivial := rfl

-- Erasing substitutions are valid, and the alphabet of solutions is not empty.
example : mustX.SatisfiedBy (fun _ => ([] : List Bool)) := by simp [mustX]
example : ¬ mustX.SatisfiedBy onlyX := by simp [mustX, onlyX]
example : mustY.SatisfiedBy onlyX := by simp [mustY, onlyX]
example : ¬ mustY.SatisfiedBy onlyY := by simp [mustY, onlyY]
example : IsPeriodicSubstitution onlyX := by
  refine ⟨[true], fun x => ?_⟩
  cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private theorem distinctSingletons_not_periodic :
    ¬ IsPeriodicSubstitution (fun x : Bool => [x]) := by
  rintro ⟨t, ht⟩
  obtain ⟨i, hi⟩ := ht true
  obtain ⟨j, hj⟩ := ht false
  cases i with
  | zero => simp at hi
  | succ i =>
    cases j with
    | zero => simp at hj
    | succ j =>
      cases t with
      | nil => simp at hi
      | cons x xs =>
        have a := congrArg List.head? hi
        have b := congrArg List.head? hj
        simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.head?_cons,
          Option.some.injEq] at a b
        exact Bool.noConfusion (a.trans b.symm)

example : HasNonperiodicSolution Bool (∅ : System Bool) :=
  ⟨fun x => [x], fun _ h => (Set.notMem_empty _ h).elim, distinctSingletons_not_periodic⟩

example : Independent Bool both := by
  apply (independent_iff_witness Bool both).2
  intro e he
  have he' : e = mustX ∨ e = mustY := by simpa [both] using he
  rcases he' with rfl | rfl
  · refine ⟨onlyX, fun d hd => ?_, by simp [mustX, onlyX]⟩
    have hd' : d = mustX ∨ d = mustY := by simpa [both] using hd.1
    rcases hd' with rfl | rfl
    · exact (hd.2 (by simp)).elim
    · simp [mustY, onlyX]
  · refine ⟨onlyY, fun d hd => ?_, by simp [mustY, onlyY]⟩
    have hd' : d = mustX ∨ d = mustY := by simpa [both] using hd.1
    rcases hd' with rfl | rfl
    · simp [mustX, onlyY]
    · exact (hd.2 (by simp)).elim

example : ¬ Independent Bool ({noop} : System Bool) := by
  intro h
  exact h.not_trivial (by simp) (rfl : noop.IsTrivial)

example : IsDecreasingChain Bool (fun _ : Fin 1 => mustX) := by
  apply (isDecreasingChain_iff_witness Bool _).2
  intro i
  refine ⟨onlyX, ?_, by simp [mustX, onlyX]⟩
  rintro e ⟨j, hj, _⟩
  exact False.elim (by omega)

-- Reusing the same condition at the next stage gives no strict decrease.
example : ¬ IsDecreasingChain Bool (fun _ : Nat => mustX) := by
  intro h
  obtain ⟨σ, hs, hn⟩ := (isDecreasingChain_iff_witness Bool _).1 h 1
  exact hn (hs _ ⟨0, by decide, rfl⟩)

example : ¬ IsDecreasingChain Bool (fun _ : Fin 1 => noop) := by
  intro h
  obtain ⟨σ, _, hn⟩ := (isDecreasingChain_iff_witness Bool _).1 h 0
  exact hn (by simp [noop])

example : sizeLimit ({2, 5} : Set Nat) False = (↑(5 : ℕ∞) : SizeLimit) := by
  have hs : (⨆ n : ({2, 5} : Set Nat), (n.val : ℕ∞)) = 5 := by
    apply le_antisymm
    · apply iSup_le
      rintro ⟨n, hn⟩
      have h : n = 2 ∨ n = 5 := by simpa using hn
      change (n : ℕ∞) ≤ 5
      rcases h with rfl | rfl <;> decide +kernel
    · exact le_iSup_of_le (⟨5, by simp⟩ : ({2, 5} : Set Nat)) le_rfl
  simp [sizeLimit, hs]

example : sizeLimit Set.univ True = ⊤ := (sizeLimit_eq_top_iff _ _).2 trivial
example : sizeLimit Set.univ False ≠ ⊤ := by simp
example : sizeLimit Set.univ False = (↑(⊤ : ℕ∞) : SizeLimit) := by
  apply (sizeLimit_eq_unbounded_iff _ _).2
  refine ⟨by simp, ?_⟩
  rintro ⟨n, hn⟩
  have hh := hn (show n + 1 ∈ (Set.univ : Set Nat) from Set.mem_univ _)
  exact (Nat.not_succ_le_self n) hh

/-! ### Size bounds over a single unknown

A one-variable equation either has equally many occurrences on each side or
forces the variable to be empty. This makes the size bounds testable without an
exhaustive search over equation lengths or over substitutions. -/

open StringConstraints

private def erase : Equation Unit := .ofWords [()] []

private theorem eval_single (σ : Unit → List Bool) (w : List (Empty ⊕ Unit)) :
    evalWord σ (w.map (Sum.map Empty.elim id)) = (List.replicate w.length (σ ())).flatten := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rcases x with h | ⟨⟩
    · exact h.elim
    · change σ () ++ evalWord σ (xs.map (Sum.map Empty.elim id)) = _
      rw [ih]
      rfl

private theorem single_solves (e : Equation Unit) (σ : Unit → List Bool) :
    e.SatisfiedBy σ ↔ σ () = [] ∨ e.lhs.length = e.rhs.length := by
  change evalWord σ (e.lhs.map (Sum.map Empty.elim id)) =
    evalWord σ (e.rhs.map (Sum.map Empty.elim id)) ↔ _
  rw [eval_single, eval_single]
  constructor
  · intro h
    by_cases hσ : σ () = []
    · exact Or.inl hσ
    · have hlen := congrArg List.length h
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul] at hlen
      exact Or.inr (Nat.eq_of_mul_eq_mul_right (List.length_pos_iff.mpr hσ) hlen)
  · rintro (h | h)
    · simp [h]
    · rw [h]

-- One unknown admits two possible restrictions: no equations, or one that forces erasure.
example : HasCompactness Bool Unit := by
  classical
  intro S
  by_cases h : ∃ e ∈ S, e.lhs.length ≠ e.rhs.length
  · obtain ⟨e, he, hlen⟩ := h
    refine ⟨{e}, ?_, ?_⟩
    · intro d hd
      have hd' : d = e := by simpa using hd
      exact hd' ▸ he
    · intro σ
      constructor
      · intro hs d hd
        have hd' : d = e := by simpa using hd
        exact hd' ▸ hs e he
      · intro hs d _
        have herase := ((single_solves e σ).1 (hs e (by simp))).resolve_right hlen
        exact (single_solves d σ).2 (Or.inl herase)
  · refine ⟨∅, by simp, ?_⟩
    intro σ
    constructor
    · intro _ d hd
      simp at hd
    · intro _ d hd
      apply (single_solves d σ).2
      exact Or.inr (by by_contra hlen; exact h ⟨d, hd, hlen⟩)

private theorem no_two_drops (e d : Equation Unit) (σ τ : Unit → List Bool)
    (hσ : ¬ e.SatisfiedBy σ) (hτ : ¬ d.SatisfiedBy τ) (hd : d.SatisfiedBy σ) : False := by
  rw [single_solves, not_or] at hσ hτ
  exact (single_solves d σ).1 hd |>.elim hσ.1 hτ.2

private theorem single_independent_le_one {S : System Unit} (h : Independent Bool S) :
    S.encard ≤ 1 := by
  refine Set.encard_le_one_iff.mpr fun e d he hd => ?_
  by_contra hne
  obtain ⟨σ, hs, hσ⟩ := (independent_iff_witness Bool S).1 h e he
  obtain ⟨τ, _, hτ⟩ := (independent_iff_witness Bool S).1 h d hd
  apply no_two_drops e d σ τ hσ hτ
  exact hs d ⟨hd, fun hm => hne (Set.mem_singleton_iff.mp hm).symm⟩

private theorem single_not_two_steps {ι : Type*} [LinearOrder ι] {es : ι → Equation Unit}
    (h : IsDecreasingChain Bool es) {i j : ι} (hij : i < j) : False := by
  obtain ⟨σ, hs, hσ⟩ := (isDecreasingChain_iff_witness Bool es).1 h j
  obtain ⟨τ, _, hτ⟩ := (isDecreasingChain_iff_witness Bool es).1 h i
  exact no_two_drops (es j) (es i) σ τ hσ hτ (hs (es i) ⟨i, hij, rfl⟩)

private theorem erase_not_satisfied : ¬ erase.SatisfiedBy (fun _ => [true]) := by
  simp [erase]

private theorem erase_independent : Independent Bool ({erase} : System Unit) := by
  refine (independent_iff_witness Bool _).2 fun e he => ⟨fun _ => [true], ?_, ?_⟩
  · rintro d ⟨hd, hn⟩
    apply False.elim
    exact hn (Set.mem_singleton_iff.mpr
      ((Set.mem_singleton_iff.mp hd).trans (Set.mem_singleton_iff.mp he).symm))
  · rw [Set.mem_singleton_iff.mp he]
    exact erase_not_satisfied

private theorem erase_first_step : IsDecreasingChain Bool (fun _ : Fin 1 => erase) := by
  refine (isDecreasingChain_iff_witness Bool _).2 fun i =>
    ⟨fun _ => [true], ?_, erase_not_satisfied⟩
  rintro e ⟨j, hj, _⟩
  exact False.elim (by omega)

private theorem no_nonperiodic_single (S : System Unit) : ¬ HasNonperiodicSolution Bool S := by
  rintro ⟨σ, _, hn⟩
  exact hn ⟨σ (), fun x => ⟨1, by cases x; simp⟩⟩

private theorem max_singleton {s : Set Nat} (h1 : 1 ∈ s) (hmax : ∀ n ∈ s, n ≤ 1) :
    (⨆ n : s, (n.val : ℕ∞)) = 1 := by
  apply le_antisymm
  · exact iSup_le fun n => by exact_mod_cast hmax n.val n.property
  · exact le_iSup_of_le (⟨1, h1⟩ : s) (by simp)

private theorem sizeLimit_finiteFlag (s : Set Nat) {P : Prop} (h : ¬ P) :
    sizeLimit s P = ↑(⨆ n : s, (n.val : ℕ∞)) := by
  simp [sizeLimit, h]

example : independentSize Bool Unit false = (↑(1 : ℕ∞) : SizeLimit) := by
  rw [independentSize, sizeLimit_finiteFlag]
  · congr 1
    apply max_singleton
    · exact ⟨{erase}, ⟨erase_independent, fun h => by simp at h⟩, by simp⟩
    · rintro n ⟨S, ⟨hS, _⟩, hn⟩
      have h := single_independent_le_one hS
      rw [hn] at h
      exact_mod_cast h
  · rintro ⟨S, ⟨hS, _⟩, hInf⟩
    have h := single_independent_le_one hS
    rw [hInf.encard_eq] at h
    simp at h

example : independentSize Bool Unit true = (↑(0 : ℕ∞) : SizeLimit) := by
  rw [independentSize, sizeLimit_finiteFlag]
  · congr 1
    refine le_antisymm (iSup_le fun n => ?_) zero_le
    obtain ⟨S, ⟨_, hnp⟩, _⟩ := n.property
    exact (no_nonperiodic_single S (hnp rfl)).elim
  · rintro ⟨S, ⟨_, hnp⟩, _⟩
    exact no_nonperiodic_single S (hnp rfl)

example : decreasingSize Bool Unit = (↑(1 : ℕ∞) : SizeLimit) := by
  rw [decreasingSize, sizeLimit_finiteFlag]
  · congr 1
    apply max_singleton
    · exact ⟨_, erase_first_step⟩
    rintro n ⟨es, h⟩
    by_contra hn
    exact single_not_two_steps h (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (Fin.mk_lt_mk.mpr (by omega))
  · rintro ⟨es, h⟩
    exact single_not_two_steps h (i := 0) (j := 1) (by decide)

-- A nonperiodic substitution must solve the system, not merely exist.
example : ¬ HasNonperiodicSolution Bool both := by
  rintro ⟨σ, hs, hn⟩
  have hx : σ true = [] := by simpa [mustX] using hs mustX (by simp [both])
  have hy : σ false = [] := by simpa [mustY] using hs mustY (by simp [both])
  exact hn ⟨[], fun x => ⟨0, by cases x <;> simp [hx, hy]⟩⟩

private def lopsided : Equation Bool := .ofWords [true, true, false] [false]

example : lopsided.symbolLength = 4 ∧ lopsided.occurrences true = 2 ∧
    lopsided.occurrences false = 2 ∧ ¬ lopsided.IsBalanced :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => absurd (h true) (by decide +kernel)⟩

example : ¬ (Equation.ofWords [true] [false] : Equation Bool).IsBalanced :=
  fun h => absurd (h true) (by decide +kernel)

example : ¬ (Equation.ofWords [] [false] : Equation Bool).IsBalanced :=
  fun h => absurd (h false) (by decide +kernel)

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
