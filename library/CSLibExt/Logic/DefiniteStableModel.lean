/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Definite
public import CSLibExt.Languages.LogicProgramming.NormalProgram.StableModelInstance

/-!
# A definite program has exactly one stable model

## Main results

`Cslib.LogicProgramming.DefiniteStableModelWanted.unique_stableModel_eq_leastModel`: a definite
finite ground normal program has exactly one stable model, the forward-chaining closure of its
Gelfond–Lifschitz reduct, and that model is the least Herbrand model of its definite clauses.
Since a definite program has no negated body atoms, its reduct does not depend on the candidate
interpretation.

## References

- P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden,
  winter semester 2004/05, https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf,
  Theorem 2.22(iii) and Theorem 2.25(ii).
- M. Gelfond and V. Lifschitz, "The stable model semantics for logic programming", in
  *Logic Programming: Proceedings of the Fifth International Conference and Symposium*,
  MIT Press, 1988, pp. 1070–1080, https://www.cs.utexas.edu/~vl/papers/stable.ps,
  Sections 2 and 3 (not read; unverified).
-/

@[expose] public section

namespace Cslib.LogicProgramming.DefiniteStableModelWanted

open MetaMathlibExt.Complexity.NPComplete.StableModelExistence
open Cslib.Algorithms.SAT

/-- For a definite program, the Gelfond–Lifschitz reduct does not depend on the candidate
interpretation. -/
private theorem reduct_toStableModelInstance_eq {P : NormalProgram ℕ} (hP : P.IsDefinite)
    (M : Finset ℕ) :
    reduct P.toStableModelInstance M = reduct P.toStableModelInstance ∅ := by
  have key : ∀ N : Finset ℕ,
      (P.toStableModelInstance.filter fun r => r.2.2.all fun c => c ∉ N) =
        P.toStableModelInstance := by
    intro N
    rw [List.filter_eq_self]
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have hneg : r.neg = ∅ := hP r (Finset.mem_toList.mp hr)
    simp [hneg]
  unfold reduct
  rw [key M, key ∅]

/-- The clauses of the reduct of a definite program: one clause `a ∨ ¬b₁ ∨ … ∨ ¬bₖ` for each
rule `a ← b₁, …, bₖ`. -/
private theorem mem_reduct_toStableModelInstance {P : NormalProgram ℕ} (hP : P.IsDefinite)
    (C : List (ℕ × Bool)) :
    C ∈ reduct P.toStableModelInstance ∅ ↔
      ∃ r ∈ P, C = (r.head, true) :: r.pos.toList.map fun b => (b, false) := by
  unfold reduct NormalProgram.toStableModelInstance
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    obtain ⟨ha, -⟩ := List.mem_filter.mp ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact ⟨r, Finset.mem_toList.mp hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    refine List.mem_map.mpr ⟨(r.head, r.pos.toList, r.neg.toList),
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, rfl⟩, ?_⟩, rfl⟩
    have hneg : r.neg = ∅ := hP r hr
    simp [hneg]

/-- One forward-chaining step on the reduct of a definite program derives the heads of the rules
whose positive body lies in `T`. -/
private theorem mem_derive_reduct {P : NormalProgram ℕ} (hP : P.IsDefinite) (T : Finset ℕ)
    (x : ℕ) :
    x ∈ Horn.derive (reduct P.toStableModelInstance ∅) T ↔
      ∃ r ∈ P, r.head = x ∧ ∀ b ∈ r.pos, b ∈ T := by
  rw [Horn.mem_derive]
  constructor
  · rintro ⟨C, hC, hbody, hx⟩
    obtain ⟨r, hr, rfl⟩ := (mem_reduct_toStableModelInstance hP C).1 hC
    refine ⟨r, hr, ?_, fun b hb => hbody (b, false) (by simp [hb]) rfl⟩
    have : x = r.head := by simpa using hx
    exact this.symm
  · rintro ⟨r, hr, rfl, hpos⟩
    refine ⟨_, (mem_reduct_toStableModelInstance hP _).2 ⟨r, hr, rfl⟩, ?_, by simp⟩
    intro l hl hl2
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList] at hl
    rcases hl with rfl | ⟨b, hb, rfl⟩
    · simp at hl2
    · exact hpos b hb

/-- A definite finite ground program has exactly one stable model, its least Herbrand model.
Ground atoms use natural-number labels, as required by the stable-model representation;
finiteness is built into `NormalProgram`. Empty negative bodies make the reduct independent
of the candidate interpretation, so closure of the reduct at the empty interpretation gives
that unique model. The conversions preserve rule heads and positive bodies.

Sources: P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, 2004/05,
Theorems 2.22(iii) and 2.25(ii); M. Gelfond and V. Lifschitz, *The stable model semantics for
logic programming*, ICLP/SLP 1988, pp. 1070–1080, Sections 2–3. -/
theorem unique_stableModel_eq_leastModel (P : NormalProgram ℕ) (hP : P.IsDefinite) :
    let M := Cslib.Algorithms.SAT.Horn.close (reduct P.toStableModelInstance ∅) ∅
    IsStableModel P.toStableModelInstance M ∧
      (∀ N : Finset ℕ, IsStableModel P.toStableModelInstance N → N = M) ∧
      (M : Set ℕ) = Cslib.LogicProgramming.leastModel P.toDefiniteClauses := by
  intro M
  have hM : Horn.derive (reduct P.toStableModelInstance ∅) M ⊆ M := Horn.derive_close_subset _ _
  refine ⟨?_, ?_, ?_⟩
  · unfold IsStableModel
    rw [reduct_toStableModelInstance_eq hP M]
  · intro N hN
    unfold IsStableModel at hN
    rw [reduct_toStableModelInstance_eq hP N] at hN
    exact hN.symm
  · refine IsLeast.unique ⟨?_, ?_⟩ (leastModel_characterization _).2.1
    · rintro _ ⟨r, hr, rfl⟩ hb
      exact hM ((mem_derive_reduct hP M r.head).2
        ⟨r, Finset.mem_coe.mp hr, rfl, fun b hb' => hb b (Finset.mem_toList.mpr hb')⟩)
    · intro I hI
      classical
      have hS : Horn.derive (reduct P.toStableModelInstance ∅) (M.filter (· ∈ I)) ⊆
          M.filter (· ∈ I) := by
        intro x hx
        obtain ⟨r, hr, rfl, hpos⟩ := (mem_derive_reduct hP _ x).1 hx
        refine Finset.mem_filter.2 ⟨?_, ?_⟩
        · exact hM ((mem_derive_reduct hP M r.head).2
            ⟨r, hr, rfl, fun b hb => (Finset.mem_filter.1 (hpos b hb)).1⟩)
        · exact hI _ ⟨r, Finset.mem_coe.2 hr, rfl⟩
            fun b hb => (Finset.mem_filter.1 (hpos b (Finset.mem_toList.1 hb))).2
      intro x hx
      exact (Finset.mem_filter.1 (Horn.close_subset (Finset.empty_subset _) hS hx)).2

end Cslib.LogicProgramming.DefiniteStableModelWanted
