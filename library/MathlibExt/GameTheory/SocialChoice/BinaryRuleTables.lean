/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Bool
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Truth tables of binary voting rules for three voters

This module encodes a bounded axiom-discovery search. Three labelled voters each submit a
strict ballot over two alternatives, and a deterministic rule returns one alternative. The
alternatives are `false` and `true`. With two alternatives a strict ranking is determined by its
top alternative, so a ballot is the `Bool` that the voter ranks first. There are `2 ^ 3 = 8`
labelled profiles, hence `2 ^ 8 = 256` rules, and every rule is kept: asymmetric rules are not
identified with their relabellings.

A rule is stored as its truth table `Fin 8 → Bool`: row `r` holds the alternative elected at the
profile with code `r`, where voter `i` ranks `true` first exactly when bit `i` of `r` is set. Row
`r` holding `x` is the profile–outcome variable `p_{r,x}` of the propositional encoding being true;
a table is exactly an assignment in which each profile elects one alternative. Tables are
enumerated by the 256 codes `Fin 256`, with bit `r` of the code holding row `r`.

## Main definitions

* `Anonymous`, `Neutral`, `OneVoteMonotone`: the axioms, for any type of voters. Anonymity
  quantifies over all voter permutations and neutrality over all permutations of the two
  alternatives.
* `majority`, `dictator`: simple majority and the projection onto one named voter.
* `ruleTableEquiv`, `tableIndexEquiv`: rules for three voters are in bijection with truth
  tables, and truth tables with `Fin 256`.
* `allTables`, `allRules`: enumerations of all 256 tables and rules, without repetition.
* `checkAnonymous`, `checkNeutral`, `checkMonotone`, `check`: Boolean checkers on truth tables.

## Main results

* `checkAnonymous_iff`, `checkNeutral_iff`, `checkMonotone_iff`, `check_iff`: each checker
  returns `true` exactly when the decoded rule satisfies the axiom.
* `filter_check_allTables`: the search keeps exactly the explicit majority table.
* `axioms_iff_eq_majority`: a rule for three voters is anonymous, neutral and one-vote monotone
  if and only if it is simple majority.
* `dictator_neutral`, `dictator_oneVoteMonotone`, `not_anonymous_dictator`: a named voter's
  projection satisfies neutrality and monotonicity but not anonymity.

The search is bounded to three voters and two alternatives. It does not prove May's theorem for
other electorates, and it says nothing about Arrow's theorem.

## References

* U. Endriss, *Computational Social Choice 2023*, lecture "Automated Reasoning 3", slide 3:
  propositional variables `p_{r,x}` encoding that alternative `x` is elected in profile `r`.
  <https://staff.fnwi.uva.nl/u.endriss/teaching/comsoc/2023/slides/7-comsoc-sat-3-2023.pdf>
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.BinaryRuleTables

open Finset

/-! ### Axioms for any electorate -/

section Axioms

variable {Voter : Type*}

/-- A deterministic rule for two alternatives `false` and `true`. A ballot is the alternative
that the voter ranks first; the rule returns the elected alternative. -/
abbrev Rule (Voter : Type*) := (Voter → Bool) → Bool

/-- Anonymity: permuting the voters' ballots never changes the outcome. -/
def Anonymous (f : Rule Voter) : Prop :=
  ∀ (σ : Equiv.Perm Voter) (p : Voter → Bool), f (p ∘ σ) = f p

/-- Neutrality: renaming the alternatives in every ballot renames the outcome in the same way. -/
def Neutral (f : Rule Voter) : Prop :=
  ∀ (τ : Equiv.Perm Bool) (p : Voter → Bool), f (τ ∘ p) = τ (f p)

/-- One-vote monotonicity: if one voter changes their ballot to the alternative that is elected,
that alternative is still elected. -/
def OneVoteMonotone [DecidableEq Voter] (f : Rule Voter) : Prop :=
  ∀ (p : Voter → Bool) (i : Voter), f (Function.update p i (f p)) = f p

/-- Simple majority: `true` is elected when more than half of the voters rank it first, and
`false` otherwise. On an odd electorate this is the alternative that a strict majority ranks
first. -/
def majority [Fintype Voter] : Rule Voter := fun p =>
  decide (Fintype.card Voter < 2 * #{i | p i = true})

/-- The rule that always elects the alternative ranked first by the named voter `i`. -/
def dictator (i : Voter) : Rule Voter := fun p => p i

/-- The only permutations of `Bool` are the identity and negation. -/
theorem perm_bool_eq (τ : Equiv.Perm Bool) : τ = 1 ∨ τ = Equiv.boolNot := by
  revert τ
  decide

/-- Neutrality reduces to swapping the two alternatives. -/
theorem neutral_iff_not (f : Rule Voter) :
    Neutral f ↔ ∀ p : Voter → Bool, f (fun i => !p i) = !f p := by
  refine ⟨fun h p => h Equiv.boolNot p, fun h τ p => ?_⟩
  rcases perm_bool_eq τ with rfl | rfl
  · rfl
  · exact h p

/-- A named voter's projection is neutral. -/
theorem dictator_neutral (i : Voter) : Neutral (dictator i) := fun _ _ => rfl

/-- A named voter's projection is one-vote monotone. -/
theorem dictator_oneVoteMonotone [DecidableEq Voter] (i : Voter) :
    OneVoteMonotone (dictator i) := by
  intro p j
  by_cases h : j = i
  · subst h
    simp [dictator]
  · simp [dictator, Function.update_of_ne (Ne.symm h)]

/-- A named voter's projection is not anonymous once there is a second voter. -/
theorem not_anonymous_dictator {i j : Voter} (hij : i ≠ j) :
    ¬ Anonymous (dictator i) := by
  classical
  intro h
  have := h (Equiv.swap i j) (fun k => decide (k = j))
  simp [dictator, Equiv.swap_apply_left, hij] at this

end Axioms

/-! ### Encoding profiles and rules for three voters -/

/-- The code of a three-voter profile: bit `i` is set when voter `i` ranks `true` first. -/
def profileCode (p : Fin 3 → Bool) : Fin 8 :=
  ⟨(p 0).toNat + 2 * (p 1).toNat + 4 * (p 2).toNat, by
    have := Bool.toNat_le (p 0); have := Bool.toNat_le (p 1); have := Bool.toNat_le (p 2)
    omega⟩

/-- The three-voter profile with a given code. -/
def profileOfCode (r : Fin 8) : Fin 3 → Bool := fun i => r.val.testBit i.val

@[simp]
theorem profileCode_profileOfCode (r : Fin 8) : profileCode (profileOfCode r) = r := by
  revert r
  decide

/-- Three-voter profiles correspond to their codes. -/
def profileEquiv : (Fin 3 → Bool) ≃ Fin 8 :=
  Equiv.ofRightInverseOfCardLE (by simp) profileCode profileOfCode profileCode_profileOfCode

@[simp]
theorem profileEquiv_apply (p : Fin 3 → Bool) : profileEquiv p = profileCode p := rfl

@[simp]
theorem profileEquiv_symm_apply (r : Fin 8) : profileEquiv.symm r = profileOfCode r := rfl

@[simp]
theorem profileOfCode_profileCode (p : Fin 3 → Bool) : profileOfCode (profileCode p) = p :=
  profileEquiv.symm_apply_apply p

/-- A truth table: row `r` holds the alternative elected at the profile with code `r`. -/
abbrev Table := Fin 8 → Bool

/-- Three-voter rules correspond to their truth tables. -/
def ruleTableEquiv : Rule (Fin 3) ≃ Table :=
  profileEquiv.arrowCongr (Equiv.refl Bool)

@[simp]
theorem ruleTableEquiv_apply (f : Rule (Fin 3)) (r : Fin 8) :
    ruleTableEquiv f r = f (profileOfCode r) := rfl

@[simp]
theorem ruleTableEquiv_symm_apply (t : Table) (p : Fin 3 → Bool) :
    ruleTableEquiv.symm t p = t (profileCode p) := rfl

/-- The truth table whose row `r` is bit `r` of the code `k`. -/
def tableOfIndex (k : Fin 256) : Table := fun r => k.val.testBit r.val

/-- The code of a truth table: bit `r` is set when row `r` elects `true`. -/
def indexOfTable (t : Table) : Fin 256 :=
  ⟨∑ r : Fin 8, (t r).toNat * 2 ^ r.val, by
    calc ∑ r : Fin 8, (t r).toNat * 2 ^ r.val ≤ ∑ r : Fin 8, 2 ^ r.val :=
          Finset.sum_le_sum fun r _ => by
            simpa using Nat.mul_le_mul_right (2 ^ r.val) (Bool.toNat_le (t r))
      _ < 256 := by decide⟩

theorem indexOfTable_tableOfIndex (k : Fin 256) : indexOfTable (tableOfIndex k) = k := by
  revert k
  decide +kernel

/-- Truth tables correspond to their codes in `Fin 256`. -/
def tableIndexEquiv : Table ≃ Fin 256 :=
  Equiv.ofRightInverseOfCardLE (by simp) indexOfTable tableOfIndex indexOfTable_tableOfIndex

@[simp]
theorem tableIndexEquiv_apply (t : Table) : tableIndexEquiv t = indexOfTable t := rfl

@[simp]
theorem tableIndexEquiv_symm_apply (k : Fin 256) : tableIndexEquiv.symm k = tableOfIndex k := rfl

@[simp]
theorem tableOfIndex_indexOfTable (t : Table) : tableOfIndex (indexOfTable t) = t :=
  tableIndexEquiv.symm_apply_apply t

/-- All 256 truth tables, in order of their codes. -/
def allTables : List Table := (List.finRange 256).map tableOfIndex

theorem mem_allTables (t : Table) : t ∈ allTables :=
  List.mem_map.mpr ⟨indexOfTable t, List.mem_finRange _, tableOfIndex_indexOfTable t⟩

theorem nodup_allTables : allTables.Nodup :=
  (List.nodup_finRange 256).map tableIndexEquiv.symm.injective

theorem length_allTables : allTables.length = 256 := by
  simp [allTables]

/-- All 256 deterministic three-voter rules, decoded from `allTables`. -/
def allRules : List (Rule (Fin 3)) := allTables.map ruleTableEquiv.symm

theorem mem_allRules (f : Rule (Fin 3)) : f ∈ allRules :=
  List.mem_map.mpr ⟨ruleTableEquiv f, mem_allTables _, ruleTableEquiv.symm_apply_apply f⟩

theorem nodup_allRules : allRules.Nodup :=
  nodup_allTables.map ruleTableEquiv.symm.injective

theorem length_allRules : allRules.length = 256 := by
  simp [allRules, length_allTables]

/-! ### Boolean checkers -/

/-- The six permutations of three voters. -/
def votersPerms : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1]

theorem mem_votersPerms (σ : Equiv.Perm (Fin 3)) : σ ∈ votersPerms := by
  revert σ
  decide

/-- Every voter permutation leaves every row's outcome unchanged. -/
def checkAnonymous (t : Table) : Bool :=
  votersPerms.all fun σ => (List.finRange 8).all fun r =>
    t (profileCode (profileOfCode r ∘ σ)) == t r

/-- Swapping the alternatives in every ballot swaps every row's outcome. -/
def checkNeutral (t : Table) : Bool :=
  (List.finRange 8).all fun r => t (profileCode fun i => !profileOfCode r i) == !t r

/-- Changing one voter's ballot to the elected alternative never changes a row's outcome. -/
def checkMonotone (t : Table) : Bool :=
  (List.finRange 8).all fun r => (List.finRange 3).all fun i =>
    t (profileCode (Function.update (profileOfCode r) i (t r))) == t r

/-- Returns `true` exactly for tables whose rule is anonymous, neutral, and one-vote monotone. -/
def check (t : Table) : Bool := checkAnonymous t && checkNeutral t && checkMonotone t

theorem checkAnonymous_iff (t : Table) :
    checkAnonymous t = true ↔ Anonymous (ruleTableEquiv.symm t) := by
  simp only [checkAnonymous, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies,
    Anonymous, ruleTableEquiv_symm_apply]
  refine ⟨fun h σ p => ?_, fun h σ _ r => ?_⟩
  · simpa using h σ (mem_votersPerms σ) (profileCode p)
  · simpa using h σ (profileOfCode r)

theorem checkNeutral_iff (t : Table) :
    checkNeutral t = true ↔ Neutral (ruleTableEquiv.symm t) := by
  simp only [checkNeutral, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies,
    neutral_iff_not, ruleTableEquiv_symm_apply]
  refine ⟨fun h p => ?_, fun h r => ?_⟩
  · simpa using h (profileCode p)
  · simpa using h (profileOfCode r)

theorem checkMonotone_iff (t : Table) :
    checkMonotone t = true ↔ OneVoteMonotone (ruleTableEquiv.symm t) := by
  simp only [checkMonotone, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies,
    OneVoteMonotone, ruleTableEquiv_symm_apply]
  refine ⟨fun h p i => ?_, fun h r i => ?_⟩
  · simpa using h (profileCode p) i
  · simpa using h (profileOfCode r) i

theorem check_iff (t : Table) :
    check t = true ↔ Anonymous (ruleTableEquiv.symm t) ∧ Neutral (ruleTableEquiv.symm t) ∧
      OneVoteMonotone (ruleTableEquiv.symm t) := by
  simp only [check, Bool.and_eq_true, checkAnonymous_iff, checkNeutral_iff, checkMonotone_iff,
    and_assoc]

/-! ### The majority certificate -/

/-- The explicit truth table of simple majority: `true` wins on the profiles `3`, `5`, `6`, `7`,
where at least two voters rank it first. -/
def majorityTable : Table := ![false, false, false, true, false, true, true, true]

theorem ruleTableEquiv_majority : ruleTableEquiv majority = majorityTable := by
  decide +kernel

theorem indexOfTable_majorityTable : indexOfTable majorityTable = 232 := by
  decide +kernel

theorem check_majorityTable : check majorityTable = true := by
  decide +kernel

/-- The bounded search keeps exactly the majority table among all 256 tables. -/
theorem filter_check_allTables : allTables.filter check = [majorityTable] := by
  decide +kernel

theorem check_iff_eq_majorityTable (t : Table) : check t = true ↔ t = majorityTable := by
  have h := congrArg (t ∈ ·) filter_check_allTables
  simpa [List.mem_filter, mem_allTables] using h

/-- **Certified uniqueness.** A rule for three labelled voters and two alternatives is anonymous,
neutral and one-vote monotone exactly when it is simple majority. -/
theorem axioms_iff_eq_majority (f : Rule (Fin 3)) :
    Anonymous f ∧ Neutral f ∧ OneVoteMonotone f ↔ f = majority := by
  have h := (check_iff (ruleTableEquiv f)).symm.trans (check_iff_eq_majorityTable _)
  rw [Equiv.symm_apply_apply, ← ruleTableEquiv_majority] at h
  exact h.trans ruleTableEquiv.injective.eq_iff

theorem majority_anonymous : Anonymous (majority : Rule (Fin 3)) :=
  ((axioms_iff_eq_majority _).mpr rfl).1

theorem majority_neutral : Neutral (majority : Rule (Fin 3)) :=
  ((axioms_iff_eq_majority _).mpr rfl).2.1

theorem majority_oneVoteMonotone : OneVoteMonotone (majority : Rule (Fin 3)) :=
  ((axioms_iff_eq_majority _).mpr rfl).2.2

theorem existsUnique_axioms :
    ∃! f : Rule (Fin 3), Anonymous f ∧ Neutral f ∧ OneVoteMonotone f :=
  ⟨majority, (axioms_iff_eq_majority _).mpr rfl, fun f hf => (axioms_iff_eq_majority f).mp hf⟩

/-- The search rejects the projection onto voter `0` because the anonymity check fails. -/
theorem checkAnonymous_dictator :
    checkAnonymous (ruleTableEquiv (dictator 0)) = false := by
  decide +kernel

end MathlibExt.GameTheory.SocialChoice.BinaryRuleTables
