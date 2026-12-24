/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.RandomWalkCuckooInsertion

/-!
# Tests for random-walk insertion for d-ary cuckoo hashing

Client examples with three hash functions into three slots:

- placing a key into an empty slot settles the configuration, and placing it into an occupied
  slot evicts the stored key;
- the uniform rule weights each slot by the number of indices that map to it;
- the rule without immediate return excludes the slot just left. With distinct candidates it
  chooses uniformly among the other two. When the slot just left is two of the candidates, it
  takes the remaining one, and when it is all three, it stays;
- both rules choose candidate slots, for any hash functions;
- a rule that takes a free candidate, else a uniform candidate, is free-slot-first, whereas
  the uniform rule need not be free-slot-first (see `hDistinct`);
- the insertion time of a trajectory is its first settled time, or infinity;
- random-walk insertion starts at the pending configuration of the new key.
-/

namespace Cslib.Algorithms.Lean.RandomWalkCuckooInsertionTests

open MeasureTheory
open Cslib.Algorithms.Lean.RandomWalkCuckooInsertion
open Cslib.Probability.PMF (uniformOfFinset uniformOfFinset_apply uniformOfFintype)

/-- Three hash functions sending every key to the slots `0`, `1` and `2`. -/
private def hDistinct : Fin 3 → ℕ → Fin 3 := fun i _ => i

/-- Three hash functions with a repeated slot: indices `0` and `1` give slot `0`, index `2`
gives slot `1`. -/
private def hRepeat : Fin 3 → ℕ → Fin 3 := fun i _ => if i = 2 then 1 else 0

/-- Three hash functions that all send every key to slot `0`. -/
private def hSame : Fin 3 → ℕ → Fin 3 := fun _ _ => 0

/-- Key `5` in slot `0`, the other two slots empty. -/
private def tableOne : Fin 3 → Option ℕ := fun y => if y = 0 then some 5 else none

example : place tableOne 7 1 = .settled (Function.update tableOne 1 (some 7)) := by
  simp [place, tableOne]

example : place tableOne 7 0 = .pending (Function.update tableOne 0 (some 7)) 5 (some 0) := by
  simp [place, tableOne]

example (ρ : SlotRule ℕ (Fin 3)) (T : Fin 3 → Option ℕ) :
    step ρ (.settled T) = PMF.pure (.settled T) :=
  rfl

example : uniformRule hDistinct tableOne 7 none 2 = 3⁻¹ := by
  simp [uniformRule, PMF.map_apply, tsum_fintype, hDistinct]

example : uniformRule hRepeat tableOne 7 none 0 = 3⁻¹ + 3⁻¹ := by
  simp [uniformRule, PMF.map_apply, tsum_fintype, Fin.sum_univ_three, hRepeat]

example : noImmediateReturnRule hDistinct tableOne 5 (some 0) 1 = 2⁻¹ := by
  have hI : (Finset.univ.filter fun i : Fin 3 => hDistinct i 5 ≠ 0).Nonempty := ⟨1, by decide⟩
  have h0 : (0 : Fin 3) ∉ Finset.univ.filter (fun i : Fin 3 => hDistinct i 5 ≠ 0) := by decide
  have h1 : (1 : Fin 3) ∈ Finset.univ.filter (fun i : Fin 3 => hDistinct i 5 ≠ 0) := by decide
  have h2 : (2 : Fin 3) ∈ Finset.univ.filter (fun i : Fin 3 => hDistinct i 5 ≠ 0) := by decide
  have hcard : (Finset.univ.filter fun i : Fin 3 => hDistinct i 5 ≠ 0).card = 2 := by decide
  rw [noImmediateReturnRule, dite_eq_left hI, PMF.map_apply, tsum_fintype, Fin.sum_univ_three,
    uniformOfFinset_apply, uniformOfFinset_apply, uniformOfFinset_apply, ite_eq_right h0,
    ite_eq_left h1, ite_eq_left h2, hcard]
  simp [hDistinct]

example : noImmediateReturnRule hDistinct tableOne 5 (some 0) 0 = 0 := by
  have hI : (Finset.univ.filter fun i : Fin 3 => hDistinct i 5 ≠ 0).Nonempty := ⟨1, by decide⟩
  have h0 : (0 : Fin 3) ∉ Finset.univ.filter (fun i : Fin 3 => hDistinct i 5 ≠ 0) := by decide
  rw [noImmediateReturnRule, dite_eq_left hI, PMF.map_apply, tsum_fintype, Fin.sum_univ_three,
    uniformOfFinset_apply, ite_eq_right h0]
  simp [hDistinct]

example : noImmediateReturnRule hRepeat tableOne 5 (some 0) 1 = 1 := by
  have hI : (Finset.univ.filter fun i : Fin 3 => hRepeat i 5 ≠ 0).Nonempty := ⟨2, by decide⟩
  have h2 : (2 : Fin 3) ∈ Finset.univ.filter (fun i : Fin 3 => hRepeat i 5 ≠ 0) := by decide
  have hcard : (Finset.univ.filter fun i : Fin 3 => hRepeat i 5 ≠ 0).card = 1 := by decide
  rw [noImmediateReturnRule, dite_eq_left hI, PMF.map_apply, tsum_fintype, Fin.sum_univ_three,
    uniformOfFinset_apply, uniformOfFinset_apply, uniformOfFinset_apply, ite_eq_left h2, hcard]
  simp [hRepeat]

example : noImmediateReturnRule hSame tableOne 5 (some 0) = PMF.pure 0 := by
  have hI : ¬(Finset.univ.filter fun i : Fin 3 => hSame i 5 ≠ 0).Nonempty := by decide
  rw [noImmediateReturnRule, dite_eq_right hI]

example {U Y : Type*} {d : ℕ} [NeZero d] (h : Fin d → U → Y) :
    IsCandidateRule h (uniformRule h) := by
  intro T x e y hy
  obtain ⟨i, -, hi⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact ⟨i, hi⟩

example {U Y : Type*} [DecidableEq Y] {d : ℕ} [NeZero d] (h : Fin d → U → Y) :
    IsCandidateRule h (noImmediateReturnRule h) := by
  intro T x e y hy
  cases e with
  | none =>
    obtain ⟨i, -, hi⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact ⟨i, hi⟩
  | some e =>
    simp only [noImmediateReturnRule] at hy
    split_ifs at hy with hI
    · obtain ⟨i, -, hi⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact ⟨i, hi⟩
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨0, ?_⟩
      by_contra hne
      exact hI ⟨0, by simpa using hne⟩

/-- Take a free candidate slot if there is one, and otherwise a uniform candidate. -/
private noncomputable def freeFirstRule {U Y : Type*} {d : ℕ} [NeZero d]
    (h : Fin d → U → Y) : SlotRule U Y := fun T x _ =>
  open scoped Classical in
  if hfree : ∃ i, T (h i x) = none then PMF.pure (h (Classical.choose hfree) x)
  else (uniformOfFintype (Fin d)).map fun i => h i x

example {U Y : Type*} {d : ℕ} [NeZero d] (h : Fin d → U → Y) :
    IsFreeSlotFirst h (freeFirstRule h) := by
  classical
  intro T x e
  refine ⟨fun hfree y hy => ?_, fun hfull => ?_⟩
  · simp only [freeFirstRule, dite_eq_left hfree, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨⟨_, rfl⟩, Classical.choose_spec hfree⟩
  · have hnot : ¬∃ i, T (h i x) = none := fun ⟨i, hi⟩ => hfull i hi
    simp only [freeFirstRule, dite_eq_right hnot]

example : ¬IsFreeSlotFirst hDistinct (uniformRule hDistinct) := by
  intro hfs
  have h0 : (0 : Fin 3) ∈ (uniformRule hDistinct tableOne 7 none).support := by
    rw [PMF.mem_support_iff]
    simp [uniformRule, PMF.map_apply, tsum_fintype, hDistinct]
  have := ((hfs tableOne 7 none).1 ⟨1, by simp [hDistinct, tableOne]⟩ 0 h0).2
  simp [tableOne] at this

/-- A trajectory that is pending at times `0` and `1` and settled from time `2` on. -/
private def trajectoryTwo : ℕ → Configuration ℕ (Fin 3) := fun t =>
  if t < 2 then .pending tableOne 7 none else .settled tableOne

example : insertionTime trajectoryTwo = 2 := by
  refine le_antisymm ?_ (not_lt.mp fun hlt => ?_)
  · exact hittingAfter_le_of_mem (Nat.zero_le 2) ⟨tableOne, by simp [trajectoryTwo]⟩
  · obtain ⟨j, hj, ⟨T, hT⟩⟩ := hittingAfter_lt_iff.mp hlt
    have hj2 : j < 2 := hj.2
    simp [trajectoryTwo, hj2] at hT

example : insertionTime (fun _ : ℕ => (.pending tableOne 7 none : Configuration ℕ (Fin 3))) = ⊤ :=
  hittingAfter_eq_top_iff.mpr fun _ _ ⟨_, hT⟩ => by cases hT

example (ρ : SlotRule ℕ (Fin 3)) :
    (walk ρ tableOne 7).map (fun ω => ω 0) = Measure.dirac (.pending tableOne 7 none) :=
  MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure_initial_distribution _ _

end Cslib.Algorithms.Lean.RandomWalkCuckooInsertionTests
