/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.PRAMBroadcast
public import CSLibExt.Parallel.PRAMSortingSimulation

/-!
# Compiling sorted requests to exclusive stages

The permutations depend only on the instruction. The final round reads by inverse read
position and computes at the original processor. Write marks are indexed by processor too.
-/

@[expose] public section

namespace Cslib.Parallel.PRAM

variable {α : Type*} {p : ℕ}

namespace Routing

/-- Return each reply from the final bank by processor index, compute locally and
perform the original write shifted by `2 * p` only if its position is marked. -/
def scatter (s : PramProg α p) (pos : Fin p → Fin p) (mark : Fin p → Bool) :
    PramProg α p where
  readAddr i := bank (side (Nat.clog 2 p)) (pos i)
  compute := s.compute
  writeAddr i := if mark i then (s.writeAddr i).map (2 * p + ·) else none

/-- Write-run marks indexed by the original processors. The disabled run is harmless
since `scatter` retains the original write option. -/
def marks (s : PramProg α p) (τ : Equiv.Perm (Fin p)) (i : Fin p) : Bool :=
  first (tags (writeKey s) τ) (τ.symm i)

private theorem scatter_write (s : PramProg α p) (σ τ : Equiv.Perm (Fin p)) (i : Fin p) (z : ℕ) :
    (scatter s σ.symm (marks s τ)).writeAddr i = some z ↔
      ∃ a, z = 2 * p + a ∧ marks s τ i ∧ s.writeAddr i = some a := by
  cases h : s.writeAddr i <;> simp [scatter, h, @eq_comm ℕ z, and_comm]

private theorem scatter_crew {s : PramProg α p} (σ : Equiv.Perm (Fin p))
    {τ : Equiv.Perm (Fin p)} (ht : Monotone (writeKey s ∘ τ)) :
    CREW (scatter s σ.symm (marks s τ)) := by
  intro i j h
  cases hi : (scatter s σ.symm (marks s τ)).writeAddr i with
  | none => exact Or.inl rfl
  | some z =>
    right
    obtain ⟨a, rfl, hmi, hwi⟩ := (scatter_write s σ τ i z).mp hi
    obtain ⟨b, hab, hmj, hwj⟩ := (scatter_write s σ τ j _).mp (h.symm.trans hi)
    obtain rfl := Nat.add_left_cancel hab
    have ha : (writers s a).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩⟩
    exact (first_writer ht ha i).mp ⟨hmi, hwi⟩ |>.trans
      ((first_writer ht ha j).mp ⟨hmj, hwj⟩).symm

end Routing

open Routing

/-- A broadcast of sorted read requests followed by a single write round. Both
permutations map sorted positions to processors. -/
def sortedStages (s : PramProg α p) (σ τ : Equiv.Perm (Fin p)) : List (PramProg α p) :=
  broadcast (tags (readKey s) σ) (Nat.clog 2 p) ++ [scatter s σ.symm (marks s τ)]

/-- Only the banks `[0,p)` and `[p,2p)` are available for scratch. Above them, every
read must be a shifted read of `s` and every write a shifted write of `s`. -/
def TwoBanks (s r : PramProg α p) : Prop :=
  (∀ i, r.readAddr i < 2 * p ∨ ∃ j, r.readAddr i = 2 * p + s.readAddr j) ∧
    ∀ i z, r.writeAddr i = some z →
      z < 2 * p ∨ ∃ j a, z = 2 * p + a ∧ s.writeAddr j = some a

/-- The broadcast and scatter together cost exactly two rounds per doubling plus
two rounds, independently of the two permutations. -/
theorem sortedStages_length (s : PramProg α p) (σ τ : Equiv.Perm (Fin p)) :
    (sortedStages s σ τ).length = 2 * Nat.clog 2 p + 2 := by
  simp [sortedStages, broadcast_length, Nat.add_assoc]

variable {s : PramProg α p} {σ τ : Equiv.Perm (Fin p)}

/-- Given lexicographically sorted read and write permutations, all stages are EREW
with no read/write overlap and use only the two scratch banks and requested cells. -/
theorem sortedStages_legal (hs : Monotone (readKey s ∘ σ)) (ht : Monotone (writeKey s ∘ τ))
    (r : PramProg α p) (hr : r ∈ sortedStages s σ τ) :
    EREW r ∧ SeparateBanks r ∧ TwoBanks s r := by
  rw [sortedStages, List.mem_append, List.mem_singleton] at hr
  rcases hr with h | rfl
  · obtain ⟨her, hsep, hw, hread⟩ := broadcast_round (tags_mono hs) _ r h
    refine ⟨her, hsep, ?_, fun i z h => Or.inl (hw i z h)⟩
    intro i
    rcases hread i with hi | ⟨j, hj⟩
    · exact Or.inl hi
    · exact Or.inr ⟨σ j, hj⟩
  · refine ⟨⟨(bank_injective _).comp σ.symm.injective, scatter_crew σ ht⟩, ?_,
      fun i => Or.inl (bank_lt _ _), ?_⟩
    · intro i j hij
      obtain ⟨a, he, _⟩ := (scatter_write s σ τ i _).mp hij
      change bank (side (Nat.clog 2 p)) (σ.symm j) = 2 * p + a at he
      have := bank_lt (side (Nat.clog 2 p)) (σ.symm j)
      omega
    · intro i z hz
      obtain ⟨a, he, _, hw⟩ := (scatter_write s σ τ i z).mp hz
      exact Or.inr ⟨i, a, he, hw⟩

/-- For sorted read and write permutations and arbitrary initial scratch, executing
the stages on a shifted memory gives the priority result at every shifted address. -/
theorem run_sortedStages (hs : Monotone (readKey s ∘ σ)) (ht : Monotone (writeKey s ∘ τ))
    (mem init : ℕ → α) (h : ∀ a, init (2 * p + a) = mem a) (a : ℕ) :
    run (sortedStages s σ τ) init (2 * p + a) = stepCRCW mem s a := by
  let m := run (broadcast (tags (readKey s) σ) (Nat.clog 2 p)) init
  have hreply := broadcast_correct (tags_mono hs) init
  rw [sortedStages, run, List.foldl_append, List.foldl_cons, List.foldl_nil, ← run]
  change stepCRCW m _ _ = _
  by_cases ha : (writers s a).Nonempty
  · let i := (writers s a).min' ha
    have hw : (scatter s σ.symm (marks s τ)).writeAddr i = some (2 * p + a) :=
      (scatter_write s σ τ i _).mpr ⟨a, rfl, (first_writer ht ha i).mpr rfl⟩
    rw [stepCRCW_of_crew m (scatter_crew σ ht) hw, stepCRCW, dite_eq_left ha]
    change s.compute i (m (bank (side (Nat.clog 2 p)) (σ.symm i))) =
      s.compute i (mem (s.readAddr i))
    have hv : m (bank (side (Nat.clog 2 p)) (σ.symm i)) =
        init (2 * p + s.readAddr (σ (σ.symm i))) := hreply.1 _
    rw [hv, σ.apply_symm_apply, h]
  · have hn : ∀ i, (scatter s σ.symm (marks s τ)).writeAddr i ≠ some (2 * p + a) := by
      intro i hi
      obtain ⟨b, he, _, hw⟩ := (scatter_write s σ τ i _).mp hi
      obtain rfl := Nat.add_left_cancel he
      exact ha ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    rw [stepCRCW_of_no_writer m hn, stepCRCW, dite_eq_right ha]
    exact (hreply.2 a).trans (h a)

/-- For sorted permutations and shifted initial memory, the exclusive stages agree
on every shifted cell with the functional sorting simulator by `stepBySorting_eq_stepCRCW`. -/
theorem run_sortedStages_eq_stepBySorting (hs : Monotone (readKey s ∘ σ))
    (ht : Monotone (writeKey s ∘ τ)) (mem init : ℕ → α)
    (h : ∀ a, init (2 * p + a) = mem a) (a : ℕ) :
    run (sortedStages s σ τ) init (2 * p + a) = stepBySorting mem s a := by
  rw [stepBySorting_eq_stepCRCW]
  exact run_sortedStages hs ht mem init h a

/-- Compile the two fixed permutations with `Tuple.sort` (via `Finset.sort` and
`List.mergeSort`). Compilation does not inspect payload memory. -/
def compileStep (s : PramProg α p) : List (PramProg α p) :=
  sortedStages s (Tuple.sort (readKey s)) (Tuple.sort (writeKey s))

/-- At every width the compiled instruction has exactly two rounds per doubling plus
two, is exclusive with two scratch banks, and simulates the priority step on any shifted
initial memory. This runtime bound uses `Tuple.monotone_sort` and excludes compilation. -/
theorem compileStep_spec (s : PramProg α p) :
    (compileStep s).length = 2 * Nat.clog 2 p + 2 ∧
    (∀ r ∈ compileStep s, EREW r ∧ SeparateBanks r ∧ TwoBanks s r) ∧
    ∀ mem init : ℕ → α, (∀ a, init (2 * p + a) = mem a) →
      ∀ a, run (compileStep s) init (2 * p + a) = stepCRCW mem s a :=
  ⟨sortedStages_length .., sortedStages_legal (Tuple.monotone_sort _) (Tuple.monotone_sort _),
    run_sortedStages (Tuple.monotone_sort _) (Tuple.monotone_sort _)⟩

end Cslib.Parallel.PRAM
