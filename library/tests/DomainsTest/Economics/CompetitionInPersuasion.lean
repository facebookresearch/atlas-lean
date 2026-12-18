/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.CompetitionInPersuasion
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for senders competing to persuade

* Revealing facts: each signal is a set of facts, the outcome of a set of signals is the set of
  facts they reveal, ordered by inclusion, and every sender can reveal any facts. This environment
  is Blackwell-connected, so, for finitely many senders, every sender alone reaches every feasible
  outcome.
* Own drugs: two firms can each reveal only the efficacy of its own drug. With the payoffs of the
  source's introductory example (a prisoner's dilemma), both firms revealing nothing is an
  equilibrium, and a Nash equilibrium of the firms' game, while revealing both efficacies is the
  unique collusive outcome, strictly more informative than that equilibrium outcome. The
  environment is not Blackwell-connected: neither firm alone reaches the outcome in which both
  efficacies are known.
* When neither sender can choose a null signal, a Blackwell-connected environment can have an
  individually unreachable feasible outcome.
-/

@[expose] public section

namespace DomainsTest.Economics.CompetitionInPersuasion

open Domains.Economics.CompetitionInPersuasion Environment

/-! ### Revealing facts -/

/-- Each signal is a set of facts to reveal, the outcome of a set of signals is the set of facts
they reveal, and every sender can reveal any facts. -/
def facts (ι F : Type*) : Environment ι (Set F) (Set F) where
  outcome P := ⋃₀ P
  signals _ := Set.univ

theorem monotone_facts (ι F : Type*) : Monotone (facts ι F).outcome :=
  fun _ _ h => Set.sUnion_mono h

theorem isNullSignal_facts (ι F : Type*) : (facts ι F).IsNullSignal ∅ := by
  intro P
  simp [facts, Set.sUnion_insert]

theorem hasSameSignals_facts (ι F : Type*) : (facts ι F).HasSameSignals :=
  fun _ _ => rfl

theorem isBlackwellConnected_facts (ι F : Type*) : (facts ι F).IsBlackwellConnected := by
  intro i π _ σ _ h
  refine ⟨⋃₀ Set.range π, Set.mem_univ _, ?_⟩
  change ⋃₀ insert (⋃₀ Set.range π) (Set.range σ) = ⋃₀ Set.range π
  rw [Set.sUnion_insert]
  exact Set.union_eq_left.mpr h

/-- With finitely many senders, every sender alone reaches every feasible set of revealed facts. -/
theorem image_outcome_singleton_facts (ι F : Type*) [Finite ι] (i : ι) :
    (fun s => (facts ι F).outcome {s}) '' (facts ι F).signals i = (facts ι F).feasibleOutcomes :=
  (isBlackwellConnected_facts ι F).image_outcome_singleton_eq_feasibleOutcomes
    (monotone_facts ι F) (fun _ => ⟨∅, Set.mem_univ _, isNullSignal_facts ι F⟩) i

/-! ### Own drugs -/

/-- Two firms; firm `j` can reveal nothing or the efficacy of its own drug `j`. The outcome is
the set of drugs whose efficacy is revealed. -/
def ownDrugs : Environment (Fin 2) (Set (Fin 2)) (Set (Fin 2)) where
  outcome P := ⋃₀ P
  signals j := {∅, {j}}

theorem monotone_ownDrugs : Monotone ownDrugs.outcome :=
  fun _ _ h => Set.sUnion_mono h

theorem isNullSignal_ownDrugs : ownDrugs.IsNullSignal ∅ := by
  intro P
  simp [ownDrugs, Set.sUnion_insert]

theorem not_hasSameSignals_ownDrugs : ¬ ownDrugs.HasSameSignals := by
  intro h
  have h01 : ({1} : Set (Fin 2)) ∈ ownDrugs.signals 0 := by
    rw [h 0 1]
    exact Set.mem_insert_of_mem _ rfl
  simp only [ownDrugs, Set.mem_insert_iff, Set.mem_singleton_iff, Set.singleton_ne_empty,
    Set.singleton_eq_singleton_iff, false_or] at h01
  exact absurd h01 (by decide)

-- The outcome of a profile of the two firms.
theorem outcome_range_ownDrugs (π : Fin 2 → Set (Fin 2)) :
    ownDrugs.outcome (Set.range π) = π 0 ∪ π 1 := by
  change ⋃₀ Set.range π = π 0 ∪ π 1
  rw [← Set.sUnion_pair]
  congr 1
  ext x
  simp [Fin.exists_fin_two, eq_comm]

/-- Both drugs' efficacies are a feasible outcome, which neither firm reaches alone, so the
environment is not Blackwell-connected. -/
theorem not_isBlackwellConnected_ownDrugs : ¬ ownDrugs.IsBlackwellConnected := by
  intro h
  have heq := h.image_outcome_singleton_eq_feasibleOutcomes monotone_ownDrugs
    (fun j => ⟨∅, Set.mem_insert _ _, isNullSignal_ownDrugs⟩) 0
  have hfeas : (Set.univ : Set (Fin 2)) ∈ ownDrugs.feasibleOutcomes := by
    refine ⟨fun j => {j}, fun j _ => Set.mem_insert_of_mem _ rfl, ?_⟩
    show ownDrugs.outcome (Set.range fun j : Fin 2 => ({j} : Set (Fin 2))) = Set.univ
    rw [outcome_range_ownDrugs]
    ext x
    fin_cases x <;> simp
  rw [← heq] at hfeas
  obtain ⟨s, hs, hseq⟩ := hfeas
  change ⋃₀ {s} = Set.univ at hseq
  rw [Set.sUnion_singleton] at hseq
  rcases hs with rfl | hs
  · exact Set.empty_ne_univ hseq
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hseq ▸ Set.mem_univ 1
    exact absurd h1 (by simp)

open scoped Classical in
/-- The payoffs of the source's introductory example: firm `j` gets `1/4` when nothing is
revealed, `2/5` when only the other drug's efficacy is revealed, `1/5` when only its own is, and
`17/50` when both are. -/
noncomputable def drugPayoff (j : Fin 2) (τ : Set (Fin 2)) : ℝ :=
  if τ = ∅ then 1 / 4 else if τ = {j} then 1 / 5 else if τ = Set.univ then 17 / 50 else 2 / 5

theorem drugPayoff_empty (j : Fin 2) : drugPayoff j ∅ = 1 / 4 := by
  simp [drugPayoff]

theorem drugPayoff_own (j : Fin 2) : drugPayoff j {j} = 1 / 5 := by
  simp [drugPayoff, Set.singleton_ne_empty]

theorem drugPayoff_univ (j : Fin 2) : drugPayoff j Set.univ = 17 / 50 := by
  have h1 : (Set.univ : Set (Fin 2)) ≠ ∅ := Set.univ_nonempty.ne_empty
  have h2 : (Set.univ : Set (Fin 2)) ≠ {j} := by
    intro h
    have hj : j + 1 ∈ ({j} : Set (Fin 2)) := h ▸ Set.mem_univ _
    rw [Set.mem_singleton_iff] at hj
    fin_cases j <;> simp at hj
  simp [drugPayoff, h1, h2]

theorem drugPayoff_other {j k : Fin 2} (hkj : k ≠ j) : drugPayoff j {k} = 2 / 5 := by
  have h1 : ({k} : Set (Fin 2)) ≠ {j} := by
    rwa [Ne, Set.singleton_eq_singleton_iff]
  have h2 : ({k} : Set (Fin 2)) ≠ Set.univ := by
    intro h
    have hj : j ∈ ({k} : Set (Fin 2)) := h ▸ Set.mem_univ _
    exact hkj (Set.mem_singleton_iff.mp hj).symm
  simp [drugPayoff, Set.singleton_ne_empty, h1, h2]

-- The total payoff at each of the four outcomes of the two firms.
theorem sum_drugPayoff_empty : ∑ j, drugPayoff j ∅ = 1 / 2 := by
  rw [Fin.sum_univ_two, drugPayoff_empty, drugPayoff_empty]
  norm_num

theorem sum_drugPayoff_zero : ∑ j, drugPayoff j {0} = 3 / 5 := by
  rw [Fin.sum_univ_two, drugPayoff_own, drugPayoff_other (by decide)]
  norm_num

theorem sum_drugPayoff_one : ∑ j, drugPayoff j {1} = 3 / 5 := by
  rw [Fin.sum_univ_two, drugPayoff_other (by decide), drugPayoff_own]
  norm_num

theorem sum_drugPayoff_univ : ∑ j, drugPayoff j Set.univ = 17 / 25 := by
  rw [Fin.sum_univ_two, drugPayoff_univ, drugPayoff_univ]
  norm_num

-- The four profiles of the two firms, by the drugs revealed.
theorem outcome_ownDrugs_cases {π : Fin 2 → Set (Fin 2)} (hπ : π ∈ Set.univ.pi ownDrugs.signals) :
    ownDrugs.outcome (Set.range π) = ∅ ∨ ownDrugs.outcome (Set.range π) = {0} ∨
      ownDrugs.outcome (Set.range π) = {1} ∨ ownDrugs.outcome (Set.range π) = Set.univ := by
  rw [outcome_range_ownDrugs]
  have h0 : π 0 = ∅ ∨ π 0 = {0} := hπ 0 (Set.mem_univ 0)
  have h1 : π 1 = ∅ ∨ π 1 = {1} := hπ 1 (Set.mem_univ 1)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1]
  · simp
  · simp
  · simp
  · right; right; right
    ext x
    fin_cases x <;> simp

/-- Revealing both efficacies is the unique collusive outcome. -/
theorem hasUniqueCollusiveOutcome_ownDrugs :
    ownDrugs.IsCollusiveOutcome drugPayoff Set.univ ∧
      ownDrugs.HasUniqueCollusiveOutcome drugPayoff := by
  have hmem : (fun j : Fin 2 => ({j} : Set (Fin 2))) ∈ Set.univ.pi ownDrugs.signals :=
    fun j _ => Set.mem_insert_of_mem _ rfl
  have hout : ownDrugs.outcome (Set.range fun j : Fin 2 => ({j} : Set (Fin 2))) = Set.univ := by
    rw [outcome_range_ownDrugs]
    ext x
    fin_cases x <;> simp
  have hcol : ownDrugs.IsCollusiveOutcome drugPayoff Set.univ := by
    refine ⟨_, hmem, fun π' hπ' => ?_, hout⟩
    rw [hout, sum_drugPayoff_univ]
    rcases outcome_ownDrugs_cases hπ' with h | h | h | h <;> rw [h]
    · rw [sum_drugPayoff_empty]; norm_num
    · rw [sum_drugPayoff_zero]; norm_num
    · rw [sum_drugPayoff_one]; norm_num
    · rw [sum_drugPayoff_univ]
  refine ⟨hcol, ⟨Set.univ, hcol, fun τ ⟨π, hπ, hmax, hτ⟩ => ?_⟩⟩
  have hge := hmax _ hmem
  rw [hout, sum_drugPayoff_univ, hτ] at hge
  rw [← hτ] at hge ⊢
  rcases outcome_ownDrugs_cases hπ with h | h | h | h <;> rw [h] at hge ⊢
  · rw [sum_drugPayoff_empty] at hge; norm_num at hge
  · rw [sum_drugPayoff_zero] at hge; norm_num at hge
  · rw [sum_drugPayoff_one] at hge; norm_num at hge

/-- Both firms revealing nothing is an equilibrium: revealing its own drug's efficacy lowers a
firm's payoff from `1/4` to `1/5`. -/
theorem isEquilibrium_ownDrugs_empty : ownDrugs.IsEquilibrium drugPayoff fun _ => ∅ := by
  refine ⟨fun j _ => Set.mem_insert _ _, fun i s hs => ?_⟩
  have hothers :
      ownDrugs.outcome (insert s (Set.range fun _ : {j // j ≠ i} => (∅ : Set (Fin 2)))) = s := by
    change ⋃₀ insert s _ = s
    rw [Set.sUnion_insert, Set.union_eq_left]
    rintro x ⟨t, ⟨_, rfl⟩, hx⟩
    exact hx.elim
  have hnone : ownDrugs.outcome (Set.range fun _ : Fin 2 => (∅ : Set (Fin 2))) = ∅ := by
    rw [outcome_range_ownDrugs, Set.union_empty]
  rw [hothers, hnone, drugPayoff_empty]
  rcases hs with rfl | hs
  · rw [drugPayoff_empty]
  · rw [Set.mem_singleton_iff] at hs
    rw [hs, drugPayoff_own]
    norm_num

/-- The same profile is a pure-strategy Nash equilibrium of the firms' game. -/
theorem isNash_ownDrugs_empty :
    (ownDrugs.game drugPayoff fun _ => ⟨∅, Set.mem_insert _ _⟩).IsNash
      fun _ => ⟨∅, Set.mem_insert _ _⟩ :=
  (ownDrugs.isEquilibrium_iff_isNash drugPayoff _ _).1 isEquilibrium_ownDrugs_empty

/-- With the payoffs of the introductory example, the unique collusive outcome is strictly more
informative than an equilibrium outcome, so in this environment it does not hold regardless of
preferences that no collusive outcome is strictly more informative than an equilibrium outcome. -/
theorem not_holdsRegardlessOfPreferences_ownDrugs :
    ¬ ownDrugs.HoldsRegardlessOfPreferences fun v =>
      ∀ τc τe, ownDrugs.IsCollusiveOutcome v τc → ownDrugs.IsEquilibriumOutcome v τe →
        ¬ τe ⊂ τc := by
  intro h
  have hout : ownDrugs.outcome (Set.range fun _ : Fin 2 => (∅ : Set (Fin 2))) = ∅ := by
    rw [outcome_range_ownDrugs, Set.union_empty]
  exact h drugPayoff hasUniqueCollusiveOutcome_ownDrugs.2 Set.univ ∅
    hasUniqueCollusiveOutcome_ownDrugs.1 ⟨_, isEquilibrium_ownDrugs_empty, hout⟩
    (Set.empty_ssubset.mpr Set.univ_nonempty)

/-! ### Neither sender can choose a null signal -/

/-- Two senders who must each reveal one fact of their own, so that neither sender can choose a
null signal, although revealing no facts is one. The only profile reveals both facts. -/
def mustReveal : Environment (Fin 2) (Set (Fin 2)) (Set (Fin 2)) where
  outcome P := ⋃₀ P
  signals j := {{j}}

theorem isBlackwellConnected_mustReveal : mustReveal.IsBlackwellConnected := by
  intro i π hπ σ hσ _
  refine ⟨{i}, rfl, ?_⟩
  have hπj : ∀ j, π j = {j} := fun j => hπ j (Set.mem_univ j)
  have hσj : ∀ j, σ j = {j.1} := fun j => hσ j (Set.mem_univ j)
  have hall : ∀ P : Set (Set (Fin 2)), (∀ t ∈ P, ∃ j : Fin 2, t = {j}) →
      (∀ j : Fin 2, ({j} : Set (Fin 2)) ∈ P) → ⋃₀ P = Set.univ := by
    intro P _ hP
    exact Set.eq_univ_of_forall fun x => Set.mem_sUnion.mpr ⟨{x}, hP x, rfl⟩
  change ⋃₀ insert {i} (Set.range σ) = ⋃₀ Set.range π
  rw [hall (Set.range π) (by rintro _ ⟨j, rfl⟩; exact ⟨j, hπj j⟩)
    (fun j => ⟨j, hπj j⟩)]
  refine hall _ (by rintro t (rfl | ⟨j, rfl⟩) <;> simp [hσj]) fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨⟨j, hj⟩, hσj _⟩

theorem not_image_outcome_singleton_mustReveal :
    (fun s => mustReveal.outcome {s}) '' mustReveal.signals 0 ≠ mustReveal.feasibleOutcomes := by
  intro heq
  have hfeas : (Set.univ : Set (Fin 2)) ∈ mustReveal.feasibleOutcomes := by
    refine ⟨fun j => {j}, fun j _ => rfl, ?_⟩
    change ⋃₀ Set.range (fun j : Fin 2 => ({j} : Set (Fin 2))) = Set.univ
    ext x
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_singleton_iff,
      exists_eq', Set.mem_univ]
  rw [← heq] at hfeas
  obtain ⟨s, hs, hseq⟩ := hfeas
  change s = {0} at hs
  subst hs
  change ⋃₀ {{0}} = Set.univ at hseq
  rw [Set.sUnion_singleton] at hseq
  have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hseq ▸ Set.mem_univ 1
  exact absurd h1 (by simp)

end DomainsTest.Economics.CompetitionInPersuasion
