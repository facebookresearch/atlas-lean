/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Probabilistic.PCTL

/-! Tests for PCTL: the threshold relations, the Boolean and path clauses, the bounded-until
degenerate case and its monotonicity, the uniqueness of the path measure, and a concrete
one-state model whose satisfaction is evaluated outright. -/

namespace CslibTest.Logics.Probabilistic.PCTL

open MeasureTheory
open scoped ENNReal
open Cslib.Probabilistic.PCTL
open Cslib.Probabilistic.MarkovDecisionProcessWanted

/-- The four threshold relations read as their comparisons. -/
theorem comparisons (q p : ℝ≥0∞) :
    (Comparison.le.holds q p ↔ q ≤ p) ∧ (Comparison.lt.holds q p ↔ q < p) ∧
      (Comparison.ge.holds q p ↔ p ≤ q) ∧ (Comparison.gt.holds q p ↔ p < q) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- A threshold is at most one. -/
theorem threshold_le_one (p : Threshold) : p.val ≤ 1 := p.property

variable {S A AP : Type*} [Fintype S] [Fintype A] {M : MDP S A AP}
variable (μ : ∀ s : S, Adversary M → Measure (InfinitePath M s)) (Adv : Set (Adversary M))

/-- Bounded until at bound zero is the right formula holding at the start. -/
theorem untilBounded_zero {s : S} (x : InfinitePath M s) (φ₁ φ₂ : StateFormula AP) :
    PathFormula.Sat M μ Adv x (.untilBounded φ₁ 0 φ₂) ↔
      StateFormula.Sat M μ Adv (x.states 0) φ₂ :=
  Sat_untilBounded_zero M μ Adv x φ₁ φ₂

/-- Bounded until is monotone in its bound. -/
theorem untilBounded_monotone {s : S} (x : InfinitePath M s) (φ₁ φ₂ : StateFormula AP)
    {k l : ℕ} (hkl : k ≤ l) (h : PathFormula.Sat M μ Adv x (.untilBounded φ₁ k φ₂)) :
    PathFormula.Sat M μ Adv x (.untilBounded φ₁ l φ₂) :=
  untilBounded_mono M μ Adv x φ₁ φ₂ hkl h

/-- The paths satisfying a path formula form a measurable set. -/
theorem measurable {s : S} (ψ : PathFormula AP) :
    MeasurableSet (satPaths M μ Adv (s := s) ψ) :=
  satPaths_measurable M μ Adv s ψ

/-- The cylinder of the zero-step history rooted at the path space's start state is the whole path
space. -/
theorem cylinder_root_univ (s : S) : cylinder (M := M) s (root M s) = Set.univ :=
  Cslib.Probabilistic.MarkovDecisionProcessWanted.cylinder_root s

/-- At most one measure is an adversary's path law from a given start. -/
theorem path_measure_unique (σ : Adversary M) (s : S)
    {ν ν' : Measure (InfinitePath M s)}
    (h : IsPathMeasure M σ s ν) (h' : IsPathMeasure M σ s ν') : ν = ν' :=
  isPathMeasure_unique M σ s h h'

/-! ### A concrete model

The one-state, one-action MDP, where the semantics can be evaluated outright: the zero measure
is rejected, the Dirac measure at the only path is accepted, and `P_{≥ 1}[X true]` comes out
true while `P_{< 1}[X true]` comes out false.
-/

/-- The one-state, one-action MDP: the only run stays put forever. -/
noncomputable def loop : MDP (Fin 1) (Fin 1) (Fin 1) where
  initial := 0
  transition := fun _ _ => some (PMF.pure 0)
  label := fun _ => {0}
  no_deadlocks := fun _ => ⟨0, PMF.pure 0, rfl⟩

/-- The only infinite path of `loop`. -/
def loopPath : InfinitePath loop 0 where
  states := fun _ => 0
  actions := fun _ => 0
  starts := rfl
  step_enabled := fun _ => ⟨PMF.pure 0, rfl⟩
  step_pos := fun _ => by simp [weight, loop, PMF.pure_apply]

/-- The only adversary of `loop`. -/
noncomputable def loopAdv : Adversary loop where
  actionLaw := fun _ => PMF.pure 0
  admissible := fun _ _ _ => ⟨PMF.pure 0, rfl⟩

/-- `loop` has exactly one infinite path from state `0`. -/
instance : Subsingleton (InfinitePath loop 0) := by
  constructor
  rintro ⟨s1, a1, h1, -, -⟩ ⟨s2, a2, h2, -, -⟩
  have hs : s1 = s2 := funext fun i => Subsingleton.elim _ _
  have ha : a1 = a2 := funext fun i => Subsingleton.elim _ _
  subst hs; subst ha; rfl

/-- The zero measure is not a path measure: it is not a probability measure. -/
theorem not_isPathMeasure_zero :
    ¬ IsPathMeasure loop loopAdv 0 (0 : Measure (InfinitePath loop 0)) := by
  rintro ⟨hp, -⟩
  have := hp.measure_univ
  simp at this

/-- On `Fin 1` there is only one distribution. -/
theorem pmf_fin_one_apply (p : PMF (Fin 1)) : p 0 = 1 := by
  have h := p.tsum_coe
  rwa [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h

/-- Every history of `loop` has probability one, under **any** adversary. -/
theorem loop_history_probability (σ : Adversary loop) (ρ : History loop) :
    ρ.probability σ = 1 := by
  rw [History.probability]
  apply Finset.prod_eq_one
  intro i _
  have h1 : ((ρ.val).2.get i).1 = 0 := Subsingleton.elim _ _
  have h2 : ((ρ.val).2.get i).2 = 0 := Subsingleton.elim _ _
  rw [h1, h2]
  rw [pmf_fin_one_apply]
  simp [weight, loop, PMF.pure_apply]

/-- The Dirac measure at the only path is the path measure of the only adversary. -/
theorem isPathMeasure_dirac (σ : Adversary loop) :
    IsPathMeasure loop σ 0 (Measure.dirac loopPath) := by
  refine ⟨Measure.dirac.isProbabilityMeasure, fun ρ hρ => ?_⟩
  rw [loop_history_probability]
  have hmem : loopPath ∈ cylinder (M := loop) 0 ρ := by
    change loopPath.trace (History.length ρ) = ρ.val
    have h1 : (loopPath.trace (History.length ρ)).1 = ρ.val.1 := Subsingleton.elim _ _
    have h2 : (loopPath.trace (History.length ρ)).2 = ρ.val.2 := by
      apply List.ext_getElem
      · simp [InfinitePath.trace, History.length]
      · intro k _ _; exact Subsingleton.elim _ _
    exact Prod.ext h1 h2
  rw [Measure.dirac_apply_of_mem hmem]

/-- The family of path measures of `loop`: the Dirac measure at the only path. -/
noncomputable def loopMu : ∀ s : Fin 1, Adversary loop → Measure (InfinitePath loop s) :=
  fun s _ => Measure.dirac (by have : s = 0 := Subsingleton.elim _ _; exact this ▸ loopPath)

/-- Every path of `loop` satisfies `X true`, so that set is everything and has measure one. -/
theorem satPaths_next_true :
    satPaths loop loopMu Set.univ (s := 0) (.next .tru) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  change PathFormula.Sat loop loopMu Set.univ x (.next .tru)
  rw [Sat_next_iff, StateFormula.Sat]
  trivial

/-- `P_{>= 1}[X true]` holds at the start. -/
theorem sat_prob_ge_one :
    StateFormula.Sat loop loopMu Set.univ 0
      (.prob .ge ⟨1, le_rfl⟩ (.next .tru)) := by
  rw [sat_prob]
  intro σ _
  rw [satPaths_next_true]
  show (1 : ℝ≥0∞) ≤ _
  rw [loopMu, Measure.dirac_apply_of_mem (Set.mem_univ _)]

/-- `P_{< 1}[X true]` fails at the start. -/
theorem not_sat_prob_lt_one :
    ¬ StateFormula.Sat loop loopMu Set.univ 0
      (.prob .lt ⟨1, le_rfl⟩ (.next .tru)) := by
  rw [sat_prob]
  intro hcon
  have h := hcon loopAdv (Set.mem_univ _)
  rw [satPaths_next_true] at h
  have h2 : (loopMu 0 loopAdv) Set.univ < 1 := h
  rw [loopMu, Measure.dirac_apply_of_mem (Set.mem_univ _)] at h2
  exact lt_irrefl 1 h2


/-- `loopMu` really is the family of path measures of `loop`. -/
theorem loopMu_isPathMeasure : ∀ (s : Fin 1) (σ : Adversary loop),
    IsPathMeasure loop σ s (loopMu s σ) := by
  intro s σ
  have hs : s = 0 := Subsingleton.elim _ _
  subst hs
  exact isPathMeasure_dirac σ

/-- `P_{≥ 1}[true U^{≤ 0} atom 0]` holds on `loop`: the atom holds at the start. -/
theorem sat_prob_ge_one_until :
    StateFormula.Sat loop loopMu Set.univ 0
      (.prob .ge ⟨1, le_rfl⟩ (.untilBounded .tru 0 (.atom 0))) := by
  rw [sat_prob]
  intro σ _
  have huniv : satPaths loop loopMu Set.univ (s := 0)
      (.untilBounded .tru 0 (.atom 0)) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    show PathFormula.Sat loop loopMu Set.univ x (.untilBounded .tru 0 (.atom 0))
    rw [Sat_untilBounded_zero]
    rw [StateFormula.Sat]
    show (0 : Fin 1) ∈ loop.label (x.states 0)
    simp [loop]
  rw [huniv]
  show (1 : ℝ≥0∞) ≤ _
  rw [loopMu, Measure.dirac_apply_of_mem (Set.mem_univ _)]

end CslibTest.Logics.Probabilistic.PCTL
