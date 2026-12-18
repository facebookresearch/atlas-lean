/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.GaleShapleyLattice
public import MathlibExt.GameTheory.Matching.StableMechanismIncentives

/-! # Week 8 exercises: Roth's market

Roth's market (`StableMechanism.rothMenPrefs`, `rothWomenPrefs`), `m₁ : w₂, w₁, w₃`,
`m₂ : w₁, w₂, w₃`, `m₃ : w₁, w₂, w₃`, `w₁ : m₁, m₃, m₂`, `w₂ : m₃, m₁, m₂`, `w₃ : m₁, m₂, m₃`,
presented by rankings so that the deferred-acceptance algorithm runs on it.

* 8.1: applicant-proposing deferred acceptance returns `x = rothX`, program-proposing returns
  `y = rothY`, and program-proposing after `m₁` reports `w₂, w₃, w₁` returns `x`.
* 8.2: `x` and `y` are the only stable matchings (`StableMechanism.roth_isStable_iff`), `x` the
  only one after `m₁`'s misreport (`roth_isStable_manMisreport_iff`); as a lattice the stable
  matchings are exactly `⊤ = x` and `⊥ = y`.
* 8.3 (a): after `w₁` reports `m₁, m₂, m₃`, applicant-proposing deferred acceptance returns `y`,
  where `w₁` gets `m₁`, whom she truly prefers to her partner `m₃` in `x`
  (`roth_stable_mechanism_manipulable` covers every stable mechanism).
* 8.3 (b): no perfect matching gives every applicant a strictly better partner than `x`, directly
  and from `StableMechanismIncentivesWanted.not_forall_lt_of_isManOptimalStable`.
-/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.Matching.IncentiveExercises

open Cslib.Algorithms.Lean.Matching.GaleShapley
open MathlibExt.Combinatorics.Matching.GaleShapley (IsStable)
open MathlibExt.GameTheory.Matching.StableMatchingDistribLattice
open MathlibExt.GameTheory.Matching.StableMechanism
open MathlibExt.GameTheory.Matching.StableMechanismIncentivesWanted
  (not_forall_lt_of_isManOptimalStable)

/-- A ranking of `Fin 3` from its list of choices `f` and the inverse list `g`. -/
def ranking (f g : Fin 3 → Fin 3) (h₁ : ∀ x, g (f x) = x) (h₂ : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 3) :=
  ⟨f, g, h₁, h₂⟩

/-- Applicants' rankings in Roth's market. -/
def menR : Fin 3 → Equiv.Perm (Fin 3) := ![
  ranking ![1, 0, 2] ![1, 0, 2] (by decide) (by decide),
  ranking ![0, 1, 2] ![0, 1, 2] (by decide) (by decide),
  ranking ![0, 1, 2] ![0, 1, 2] (by decide) (by decide)]

/-- Programs' rankings in Roth's market. -/
def womenR : Fin 3 → Equiv.Perm (Fin 3) := ![
  ranking ![0, 2, 1] ![0, 2, 1] (by decide) (by decide),
  ranking ![2, 0, 1] ![1, 2, 0] (by decide) (by decide),
  ranking ![0, 1, 2] ![0, 1, 2] (by decide) (by decide)]

/-- `m₁` misreports `w₂, w₃, w₁`. -/
def menRMis : Fin 3 → Equiv.Perm (Fin 3) := ![
  ranking ![1, 2, 0] ![2, 0, 1] (by decide) (by decide),
  ranking ![0, 1, 2] ![0, 1, 2] (by decide) (by decide),
  ranking ![0, 1, 2] ![0, 1, 2] (by decide) (by decide)]

/-- `w₁` misreports `m₁, m₂, m₃`. -/
def womenRMis : Fin 3 → Equiv.Perm (Fin 3) := ![
  ranking ![0, 1, 2] ![0, 1, 2] (by decide) (by decide),
  ranking ![2, 0, 1] ![1, 2, 0] (by decide) (by decide),
  ranking ![0, 1, 2] ![0, 1, 2] (by decide) (by decide)]

/-- The rankings present Roth's men's preferences. -/
theorem mprefs_menR : mprefs menR = rothMenPrefs := by
  funext m
  apply MathlibExt.Order.StrictTotalOrder.ext
  funext a b
  apply propext
  revert m a b
  decide

/-- The rankings present Roth's women's preferences. -/
theorem wprefs_womenR : wprefs womenR = rothWomenPrefs := by
  funext w
  apply MathlibExt.Order.StrictTotalOrder.ext
  funext a b
  apply propext
  revert w a b
  decide

/-- The misreported rankings present `m₁`'s misreport. -/
theorem mprefs_menRMis : mprefs menRMis = Function.update rothMenPrefs 0 rothManMisreport := by
  funext m
  apply MathlibExt.Order.StrictTotalOrder.ext
  funext a b
  apply propext
  revert m a b
  change ∀ m a b : Fin 3, (menRMis m).symm a < (menRMis m).symm b ↔
    (Function.update rothMenPrefs 0 rothManMisreport m).lt a b
  intro m a b
  by_cases hm : m = 0
  · subst hm
    rw [Function.update_self]
    revert a b
    change ∀ a b : Fin 3, (menRMis 0).symm a < (menRMis 0).symm b ↔
      rothManMisreportRank a < rothManMisreportRank b
    decide
  · rw [Function.update_of_ne hm]
    revert m a b
    decide

/-- **8.1, applicants propose**: `x`. -/
theorem applicant_proposing : gsMatching menR womenR = rothX := by
  apply Equiv.ext
  exact (by decide +kernel : ∀ i, gsMatching menR womenR i = rothX i)

/-- **8.1, programs propose**: `y`. -/
theorem program_proposing : (gsMatching womenR menR).symm = rothY := by
  apply Equiv.ext
  exact (by decide +kernel : ∀ i, (gsMatching womenR menR).symm i = rothY i)

/-- **8.1, programs propose after `m₁`'s misreport**: `x`. -/
theorem program_proposing_after_misreport : (gsMatching womenR menRMis).symm = rothX := by
  apply Equiv.ext
  exact (by decide +kernel : ∀ i, (gsMatching womenR menRMis).symm i = rothX i)

/-- The algorithm's outcome after `m₁`'s misreport is stable for the misreported profile, so it
is the unique such matching `x`. -/
example : IsStable (Function.update rothMenPrefs 0 rothManMisreport) rothWomenPrefs
    (gsMatching womenR menRMis).symm := by
  rw [← mprefs_menRMis, ← wprefs_womenR]
  exact isStable_gsMatching_symm menRMis womenR

/-- **8.2 as a lattice**: the top of Roth's lattice of stable matchings is `x`. -/
theorem top_matching :
    (⊤ : StableMatching rothMenPrefs rothWomenPrefs).matching = rothX := by
  rcases (roth_isStable_iff _).1 (⊤ : StableMatching rothMenPrefs rothWomenPrefs).isStable
    with h | h
  · exact h
  · exfalso
    have hle := le_iff_menWeaklyPrefer.1
      (le_top : (⟨rothX, (roth_isStable_iff _).2 (Or.inl rfl)⟩ :
        StableMatching rothMenPrefs rothWomenPrefs) ≤ ⊤) 0
    rw [h] at hle
    exact hle (by decide)

/-- **8.2 as a lattice**: the bottom is `y`. -/
theorem bot_matching :
    (⊥ : StableMatching rothMenPrefs rothWomenPrefs).matching = rothY := by
  rcases (roth_isStable_iff _).1 (⊥ : StableMatching rothMenPrefs rothWomenPrefs).isStable
    with h | h
  · exfalso
    have hle := le_iff_menWeaklyPrefer.1
      (bot_le : ⊥ ≤ (⟨rothY, (roth_isStable_iff _).2 (Or.inr rfl)⟩ :
        StableMatching rothMenPrefs rothWomenPrefs)) 0
    rw [h] at hle
    exact hle (by decide)
  · exact h

/-- **8.2 as a lattice**: every stable matching of Roth's market is the top or the bottom, and the
two differ. -/
theorem eq_top_or_eq_bot (μ : StableMatching rothMenPrefs rothWomenPrefs) : μ = ⊤ ∨ μ = ⊥ := by
  rcases (roth_isStable_iff _).1 μ.isStable with h | h
  · exact Or.inl (StableMatching.ext (h.trans top_matching.symm))
  · exact Or.inr (StableMatching.ext (h.trans bot_matching.symm))

theorem top_ne_bot : (⊤ : StableMatching rothMenPrefs rothWomenPrefs) ≠ ⊥ := by
  intro h
  have := congrArg (fun μ : StableMatching rothMenPrefs rothWomenPrefs => μ.matching 0) h
  simp only [top_matching, bot_matching] at this
  exact absurd this (by decide)

/-- **8.3 (a)**: after `w₁` reports `m₁, m₂, m₃`, applicant-proposing deferred acceptance returns
`y`; `w₁` gets `m₁`, whom she truly prefers to her partner `m₃` under truthful reports. -/
theorem w₁_gains :
    gsMatching menR womenRMis = rothY ∧ (gsMatching menR womenR).symm 0 = 2 ∧
      (gsMatching menR womenRMis).symm 0 = 0 ∧ (rothWomenPrefs 0).lt 0 2 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · apply Equiv.ext
    exact (by decide +kernel : ∀ i, gsMatching menR womenRMis i = rothY i)
  · decide +kernel
  · decide +kernel

/-- `x` is the man-optimal stable matching of Roth's market. -/
theorem isManOptimalStable_rothX : IsManOptimalStable rothMenPrefs rothWomenPrefs rothX := by
  rw [← applicant_proposing, ← mprefs_menR, ← wprefs_womenR]
  exact isManOptimalStable_gsMatching menR womenR

/-- **8.3 (b), from the library**: no perfect matching makes every applicant strictly better off
than `x`. -/
theorem weak_pareto (ν : MathlibExt.Combinatorics.Matching.GaleShapley.PerfectMatching
    (Fin 3) (Fin 3)) : ¬ ∀ m, (rothMenPrefs m).lt (ν m) (rothX m) :=
  not_forall_lt_of_isManOptimalStable rothMenPrefs rothWomenPrefs isManOptimalStable_rothX ν

/-- **8.3 (b), directly**: `m₁` already holds his first choice. -/
theorem weak_pareto_direct (ν : MathlibExt.Combinatorics.Matching.GaleShapley.PerfectMatching
    (Fin 3) (Fin 3)) : ¬ ∀ m, (rothMenPrefs m).lt (ν m) (rothX m) := fun h =>
  (by decide : ∀ w, ¬ (rothMenPrefs 0).lt w (rothX 0)) (ν 0) (h 0)

#print axioms applicant_proposing
#print axioms program_proposing
#print axioms program_proposing_after_misreport
#print axioms eq_top_or_eq_bot
#print axioms top_ne_bot
#print axioms w₁_gains
#print axioms weak_pareto
#print axioms weak_pareto_direct

end CSLibExtTest.Algorithms.Lean.Matching.IncentiveExercises
