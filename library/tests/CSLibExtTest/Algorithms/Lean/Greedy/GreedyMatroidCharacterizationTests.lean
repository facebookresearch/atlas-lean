/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.GreedyMatroidCharacterization
public meta import CSLibExt.Algorithms.Lean.Greedy.GreedyMatroidCharacterization
import CSLibExt.Algorithms.Lean.Greedy.GreedyAudit
public import Mathlib.Combinatorics.Matroid.Constructions

/-!
# Greedy-characterization tests

Worked examples for the matroid greedy algorithm (CLRS, third edition, §16.4, procedure GREEDY
and Theorem 16.11) and its converse `greedyOptimal_iff_exists_matroid`. The declarations are
public so that a client can import them as certificates.

Write `c = 0`, `a = 1` and `b = 2` in `Fin 3`.

* **The bad family.** `pairOrSingleton` accepts the subsets of `{a, b}` and of `{c}`, that is
  `∅, {c}, {a}, {b}, {a, b}`. It is an independence system (`pairOrSingleton_isIndepSystem`) and
  rejects the pair `{a, c}` (`pairOrSingleton_rejects_pair`). The singleton `{c}` is maximal
  (`pairOrSingleton_singleton_maximal`) but smaller than the feasible pair `{a, b}`, so no
  element of `{a, b}` augments `{c}` (`pairOrSingleton_not_augment`).
* **The oracle run.** With weights `a, b ↦ 2` and `c ↦ 3` (`pairWeight`, the weights
  `|I| + 1` and `|I| + 2` with `I = {c}` from the proof of `augment_of_greedyOptimal`), the list
  `[c, a, b]` is a valid nonincreasing listing of the whole ground set
  (`pairListing_valid`); the scan returns `{c}` (`pairOrSingleton_greedy_ret`), of weight `3`
  (`pairOrSingleton_greedy_value`), in three ticks. The pair `{a, b}` is feasible of weight `4`
  and every feasible set weighs at most `4` (`pairOrSingleton_le_four`), so `4` is the optimum
  (`pairOrSingleton_optimum`). Hence `¬ GreedyOptimal pairOrSingleton` directly from the run
  (`pairOrSingleton_not_greedyOptimal`), again from `augment_of_greedyOptimal`
  (`pairOrSingleton_not_greedyOptimal_of_augment`), and no matroid has these independent sets
  (`pairOrSingleton_not_matroid`).
* **A matroid.** `uniformTwoThree` is the uniform matroid of rank two on `Fin 3`, with oracle
  `atMostTwo` (`atMostTwo_iff`). It is greedy-optimal by `greedyOptimal_iff_exists_matroid`
  (`atMostTwo_greedyOptimal`). With weights `5, 4, 4` (`tieWeight`) both orders of the tied pair
  are valid listings; the scans return the bases `{0, 1}` and `{0, 2}`, both of weight `9`, and
  `matroidGreedy_optimal` bounds every independent set by `9` (`tieWeight_optimal_left`,
  `tieWeight_optimal_right`).
* **A negative singleton.** On `Unit` with the free matroid, the weight `-1` makes the scan
  return the base `{()}`, of weight `-1`. It is optimal among bases (`negSingleton_base_optimal`)
  but not among independent sets, since `∅` weighs `0` (`negSingleton_not_indep_optimal`); the
  nonnegativity hypothesis of `matroidGreedy_int_optimal` fails (`negWeight_not_nonneg`).
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.Greedy.GreedyMatroidCharacterizationTests

open Cslib.Algorithms.Lean.TimeM

/-! ## The bad family: subsets of `{a, b}` or of `{c}` -/

/-- The independence oracle on `Fin 3` accepting exactly `∅, {0}, {1}, {2}, {1, 2}`: the subsets
of `{a, b} = {1, 2}` and of `{c} = {0}`. -/
def pairOrSingleton (S : Finset (Fin 3)) : Bool :=
  decide (S ∈ ({∅, {0}, {1}, {2}, {1, 2}} : Finset (Finset (Fin 3))))

/-- `pairOrSingleton` accepts `∅` and is closed under subsets. -/
theorem pairOrSingleton_isIndepSystem : IsIndepSystem pairOrSingleton where
  empty := by decide
  subset := by decide

/-- The pair `{a, c}` is infeasible. -/
theorem pairOrSingleton_rejects_pair : pairOrSingleton {0, 1} = false := by decide

/-- `{c}` is maximal: adding any other element gives an infeasible set. -/
theorem pairOrSingleton_singleton_maximal :
    ∀ e : Fin 3, e ∉ ({0} : Finset (Fin 3)) → pairOrSingleton (insert e {0}) = false := by
  decide

/-- The maximal feasible set `{c}` has fewer elements than the feasible pair `{a, b}`. -/
theorem pairOrSingleton_card_lt :
    pairOrSingleton {0} = true ∧ pairOrSingleton {1, 2} = true ∧
      ({0} : Finset (Fin 3)).card < ({1, 2} : Finset (Fin 3)).card := by
  decide

/-- **Exchange fails.** No element of `{a, b}` outside `{c}` augments `{c}`. -/
theorem pairOrSingleton_not_augment :
    ¬ ∃ e ∈ ({1, 2} : Finset (Fin 3)), e ∉ ({0} : Finset (Fin 3)) ∧
      pairOrSingleton (insert e {0}) = true := by
  decide

/-! ## The oracle run -/

/-- Weights `c ↦ 3` and `a, b ↦ 2`. -/
def pairWeight (i : Fin 3) : ℕ := if i = 0 then 3 else 2

/-- `[c, a, b]` lists every element of `Fin 3` once, in nonincreasing order of `pairWeight`. -/
theorem pairListing_valid :
    ([0, 1, 2] : List (Fin 3)).Nodup ∧ (∀ x : Fin 3, x ∈ ([0, 1, 2] : List (Fin 3))) ∧
      ([0, 1, 2] : List (Fin 3)).Pairwise fun a b => pairWeight b ≤ pairWeight a := by
  decide

/-- The greedy scan of `[c, a, b]` keeps `c` and rejects `a` and `b`. -/
theorem pairOrSingleton_greedy_ret : (matroidGreedy pairOrSingleton [0, 1, 2]).ret = {0} := by
  decide

/-- The greedy result weighs `3`. -/
theorem pairOrSingleton_greedy_value :
    ∑ x ∈ (matroidGreedy pairOrSingleton [0, 1, 2]).ret, pairWeight x = 3 := by
  rw [pairOrSingleton_greedy_ret]
  decide

/-- The scan charges one tick per listed element, three in all. -/
example : (matroidGreedy pairOrSingleton [0, 1, 2]).time = 3 :=
  matroidGreedy_time pairOrSingleton [0, 1, 2]

#guard (matroidGreedy pairOrSingleton [0, 1, 2]).ret == {0}
#guard (matroidGreedy pairOrSingleton [0, 1, 2]).time == 3
#guard ∑ x ∈ (matroidGreedy pairOrSingleton [0, 1, 2]).ret, pairWeight x == 3
#guard ∑ x ∈ ({1, 2} : Finset (Fin 3)), pairWeight x == 4

/-- Every feasible set weighs at most `4`. -/
theorem pairOrSingleton_le_four :
    ∀ I : Finset (Fin 3), pairOrSingleton I = true → ∑ x ∈ I, pairWeight x ≤ 4 := by
  decide

/-- **The optimum is `4`.** `{a, b}` is feasible of weight `4` and every feasible set weighs at
most `4`, while greedy returns weight `3`. -/
theorem pairOrSingleton_optimum :
    pairOrSingleton {1, 2} = true ∧ ∑ x ∈ ({1, 2} : Finset (Fin 3)), pairWeight x = 4 ∧
      (∀ I : Finset (Fin 3), pairOrSingleton I = true → ∑ x ∈ I, pairWeight x ≤ 4) ∧
      ∑ x ∈ (matroidGreedy pairOrSingleton [0, 1, 2]).ret, pairWeight x <
        ∑ x ∈ ({1, 2} : Finset (Fin 3)), pairWeight x :=
  ⟨by decide, by decide, pairOrSingleton_le_four, by rw [pairOrSingleton_greedy_value]; decide⟩

/-! ## Not greedy-optimal, not a matroid -/

/-- The run is a counterexample to `GreedyOptimal pairOrSingleton`. -/
theorem pairOrSingleton_not_greedyOptimal : ¬ GreedyOptimal pairOrSingleton := fun h => by
  obtain ⟨hnd, hcov, hsort⟩ := pairListing_valid
  have h4 := h pairWeight [0, 1, 2] hnd hcov hsort {1, 2} (by decide)
  rw [pairOrSingleton_greedy_value] at h4
  exact absurd h4 (by decide)

/-- The same conclusion through `augment_of_greedyOptimal` and `pairOrSingleton_not_augment`. -/
theorem pairOrSingleton_not_greedyOptimal_of_augment : ¬ GreedyOptimal pairOrSingleton :=
  fun h => pairOrSingleton_not_augment
    (augment_of_greedyOptimal pairOrSingleton_isIndepSystem h (I := {0}) (J := {1, 2})
      (by decide) (by decide) (by decide))

/-- No matroid on `Fin 3` has the independent sets accepted by `pairOrSingleton`: every
singleton is accepted, so the ground set would have to be `Set.univ`. -/
theorem pairOrSingleton_not_matroid :
    ¬ ∃ M : Matroid (Fin 3), ∀ S : Finset (Fin 3), M.Indep ↑S ↔ pairOrSingleton S = true := by
  rintro ⟨M, hM⟩
  have hall : ∀ i : Fin 3, pairOrSingleton {i} = true := by decide
  have hE : M.E = Set.univ := Set.eq_univ_of_forall fun i =>
    ((hM {i}).2 (hall i)).subset_ground (by simp)
  exact pairOrSingleton_not_greedyOptimal
    ((greedyOptimal_iff_exists_matroid pairOrSingleton_isIndepSystem).2 ⟨M, hE, hM⟩)

/-! ## A matroid: the uniform matroid of rank two on `Fin 3` -/

/-- The uniform matroid of rank two on `Fin 3`: the sets of at most two elements. -/
def uniformTwoThree : Matroid (Fin 3) :=
  (IndepMatroid.ofFinset Set.univ (fun I : Finset (Fin 3) => I.card ≤ 2) (by simp)
    (fun _ _ hJ hIJ => (Finset.card_le_card hIJ).trans hJ)
    (fun I J hI hJ hlt => by
      obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨e, heJ, heI, by rw [Finset.card_insert_of_notMem heI]; omega⟩)
    (fun _ _ => Set.subset_univ _)).matroid

/-- The oracle accepting the sets of at most two elements. -/
def atMostTwo (S : Finset (Fin 3)) : Bool := decide (S.card ≤ 2)

/-- `atMostTwo` decides independence in `uniformTwoThree`. -/
theorem atMostTwo_iff : ∀ S, atMostTwo S = true ↔ uniformTwoThree.Indep ↑S := by
  intro S
  simp only [uniformTwoThree, IndepMatroid.matroid_Indep, atMostTwo, decide_eq_true_eq]
  exact (IndepMatroid.ofFinset_indep (α := Fin 3) Set.univ
    (fun I : Finset (Fin 3) => I.card ≤ 2) _ _ _ _ (I := S)).symm

/-- `uniformTwoThree` has ground set `Set.univ`. -/
theorem uniformTwoThree_ground : uniformTwoThree.E = Set.univ := rfl

/-- `atMostTwo` is greedy-optimal, by `greedyOptimal_iff_exists_matroid`. -/
theorem atMostTwo_greedyOptimal : GreedyOptimal atMostTwo :=
  (greedyOptimal_iff_exists_matroid ⟨by decide, by decide⟩).2
    ⟨uniformTwoThree, uniformTwoThree_ground, fun S => (atMostTwo_iff S).symm⟩

/-- Weights `5, 4, 4`, with a tie between `1` and `2`. -/
def tieWeight (i : Fin 3) : ℕ := if i = 0 then 5 else 4

/-- Neither tie order repeats an element. -/
theorem tieListings_nodup :
    ([0, 1, 2] : List (Fin 3)).Nodup ∧ ([0, 2, 1] : List (Fin 3)).Nodup := by decide

/-- Both orders of the tied pair have nonincreasing weights. -/
theorem tieListings_sorted :
    ([0, 1, 2] : List (Fin 3)).Pairwise (fun a b => tieWeight b ≤ tieWeight a) ∧
      ([0, 2, 1] : List (Fin 3)).Pairwise fun a b => tieWeight b ≤ tieWeight a := by
  decide

/-- Both listings contain every element of `Fin 3`. -/
theorem tieListings_cover :
    (∀ x : Fin 3, x ∈ ([0, 1, 2] : List (Fin 3))) ∧
      ∀ x : Fin 3, x ∈ ([0, 2, 1] : List (Fin 3)) := by
  decide

/-- The two tie-breaks give different sets of the same weight `9`. -/
theorem tieWeight_greedy_ret :
    (matroidGreedy atMostTwo [0, 1, 2]).ret = {0, 1} ∧
      (matroidGreedy atMostTwo [0, 2, 1]).ret = {0, 2} ∧
      ∑ x ∈ ({0, 1} : Finset (Fin 3)), tieWeight x = 9 ∧
      ∑ x ∈ ({0, 2} : Finset (Fin 3)), tieWeight x = 9 := by
  decide

/-- With the listing `[0, 1, 2]` greedy returns a base, and every independent set weighs at most
the result, by `matroidGreedy_isBase` and `matroidGreedy_optimal`. -/
theorem tieWeight_optimal_left :
    uniformTwoThree.IsBase ↑(matroidGreedy atMostTwo [0, 1, 2]).ret ∧
      ∀ I : Finset (Fin 3), uniformTwoThree.Indep ↑I →
        ∑ x ∈ I, tieWeight x ≤ ∑ x ∈ (matroidGreedy atMostTwo [0, 1, 2]).ret, tieWeight x :=
  ⟨matroidGreedy_isBase atMostTwo_iff [0, 1, 2]
      fun x => ⟨fun _ => tieListings_cover.1 x, fun _ => Set.mem_univ x⟩,
    fun _ hI => matroidGreedy_optimal atMostTwo_iff tieWeight tieListings_sorted.1 hI
      fun x _ => tieListings_cover.1 x⟩

/-- The same for the listing `[0, 2, 1]`. -/
theorem tieWeight_optimal_right :
    uniformTwoThree.IsBase ↑(matroidGreedy atMostTwo [0, 2, 1]).ret ∧
      ∀ I : Finset (Fin 3), uniformTwoThree.Indep ↑I →
        ∑ x ∈ I, tieWeight x ≤ ∑ x ∈ (matroidGreedy atMostTwo [0, 2, 1]).ret, tieWeight x :=
  ⟨matroidGreedy_isBase atMostTwo_iff [0, 2, 1]
      fun x => ⟨fun _ => tieListings_cover.2 x, fun _ => Set.mem_univ x⟩,
    fun _ hI => matroidGreedy_optimal atMostTwo_iff tieWeight tieListings_sorted.2 hI
      fun x _ => tieListings_cover.2 x⟩

/-- On the matroid, the bad family's weights `3, 2, 2` give greedy value `5` (the base
`{c, a}`), above every set that `pairOrSingleton` accepts. -/
example : (matroidGreedy atMostTwo [0, 1, 2]).ret = {0, 1} ∧
    ∑ x ∈ (matroidGreedy atMostTwo [0, 1, 2]).ret, pairWeight x = 5 ∧
    ∀ I : Finset (Fin 3), pairOrSingleton I = true → ∑ x ∈ I, pairWeight x < 5 := by decide

/-! ## A negative singleton: bases versus independent sets -/

/-- The free matroid on `Unit`: every set is independent. -/
abbrev freeUnit : Matroid Unit := Matroid.freeOn Set.univ

/-- The oracle accepting every set. -/
def acceptAll (_ : Finset Unit) : Bool := true

/-- `acceptAll` decides independence in `freeUnit`. -/
theorem acceptAll_iff : ∀ S, acceptAll S = true ↔ freeUnit.Indep ↑S := fun S => by
  simp [acceptAll, freeUnit, Matroid.freeOn_indep_iff]

/-- The weight `-1`. -/
def negWeight (_ : Unit) : ℤ := -1

/-- The scan of `[()]` keeps `()`. -/
theorem negSingleton_ret : (matroidGreedy acceptAll [()]).ret = {()} := by decide

/-- The result is a base, by `matroidGreedy_isBase`. -/
theorem negSingleton_isBase : freeUnit.IsBase ↑(matroidGreedy acceptAll [()]).ret :=
  matroidGreedy_isBase acceptAll_iff [()] fun x => by simp [freeUnit]

/-- Among bases the result is optimal: `{()}` is the only base. -/
theorem negSingleton_base_optimal :
    ∀ B : Finset Unit, freeUnit.IsBase ↑B →
      ∑ x ∈ B, negWeight x ≤ ∑ x ∈ (matroidGreedy acceptAll [()]).ret, negWeight x := by
  intro B hB
  rw [freeUnit, Matroid.freeOn_isBase_iff, Finset.coe_eq_univ] at hB
  subst hB
  rw [negSingleton_ret]
  decide

/-- Among independent sets it is not: `∅` weighs `0 > -1`. -/
theorem negSingleton_not_indep_optimal :
    ¬ ∀ I : Finset Unit, freeUnit.Indep ↑I →
      ∑ x ∈ I, negWeight x ≤ ∑ x ∈ (matroidGreedy acceptAll [()]).ret, negWeight x := fun h =>
  absurd (h ∅ ((acceptAll_iff ∅).1 rfl)) (by rw [negSingleton_ret]; decide)

/-- The nonnegativity hypothesis of `matroidGreedy_int_optimal` fails here. -/
theorem negWeight_not_nonneg : ¬ ∀ x ∈ freeUnit.E, 0 ≤ negWeight x := fun hw =>
  negSingleton_not_indep_optimal ((matroidGreedy_int_optimal acceptAll_iff negWeight hw
    (es := [()]) (fun x => by simp [freeUnit]) (by decide)).2)

#print axioms pairOrSingleton_not_greedyOptimal
#print axioms pairOrSingleton_not_greedyOptimal_of_augment
#print axioms pairOrSingleton_not_matroid
#print axioms pairOrSingleton_optimum
#print axioms atMostTwo_greedyOptimal
#print axioms tieWeight_optimal_left
#print axioms tieWeight_optimal_right
#print axioms negSingleton_base_optimal
#print axioms negSingleton_not_indep_optimal
#print axioms augment_of_greedyOptimal
#print axioms exists_matroid_of_greedyOptimal
#print axioms greedyOptimal_iff_exists_matroid

end CSLibExtTest.Algorithms.Lean.Greedy.GreedyMatroidCharacterizationTests
