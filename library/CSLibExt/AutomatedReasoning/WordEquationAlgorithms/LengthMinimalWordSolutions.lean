/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
public import Mathlib.Data.Set.Finite.Basic
import CSLibExt.AutomatedReasoning.StringConstraints.Bounded
import Mathlib.Data.Nat.Find

/-!
# Length-minimal solutions to word equations

A nonerasing solution sends each occurring variable to a nonempty word and each unused
variable to the empty word. Minimality compares the lengths of the evaluated sides,
not the sum of distinct variable-image lengths. Existence follows by minimization in
`ℕ`, and finiteness over a finite alphabet follows from bounding each occurring variable
by the common solution length and using the existing bounded assignment enumeration.

Erasing solutions are handled by deleting exactly those occurring variables whose images
are empty. This is an equivalence of satisfiability, not a general decision procedure.

Source: Artur Jeż, [*Recompression: a simple and powerful technique for word equations*,
§2](https://arxiv.org/abs/1203.3705v3).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.StringConstraints.WordEq

variable {α V : Type*} (e : WordEq α V)

/-- A variable occurs in at least one side of the equation. -/
def Occurs (i : V) : Prop := Sum.inr i ∈ e.lhs ++ e.rhs

/-- A solution is nonerasing on occurring variables, and normalized to `[]` elsewhere. -/
def NonerasingSolution (σ : V → List α) : Prop :=
  e.Satisfies σ ∧ ∀ i, σ i ≠ [] ↔ e.Occurs i

/-- A nonerasing solution with the least possible length of the common evaluated word. -/
structure IsLengthMinimal (σ : V → List α) : Prop where
  /-- The given substitution is a normalized nonerasing solution. -/
  solution : e.NonerasingSolution σ
  /-- No nonerasing solution has a shorter evaluated word. -/
  le_length : ∀ τ, e.NonerasingSolution τ → (evalWord σ e.lhs).length ≤ (evalWord τ e.lhs).length

/-- Whenever a nonerasing solution exists, the set of its possible lengths has a minimum. -/
theorem exists_isLengthMinimal_iff : (∃ σ, e.IsLengthMinimal σ) ↔ ∃ σ, e.NonerasingSolution σ := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ.solution⟩
  · rintro ⟨σ, hσ⟩
    classical
    let P (n : ℕ) := ∃ τ, e.NonerasingSolution τ ∧ (evalWord τ e.lhs).length = n
    have hP : ∃ n, P n := ⟨_, σ, hσ, rfl⟩
    obtain ⟨τ, ht, he⟩ := Nat.find_spec hP
    exact ⟨τ, ht, fun ρ hρ => he ▸ Nat.find_min' hP ⟨ρ, hρ, rfl⟩⟩

/-- All length-minimal solutions have the same solution length. -/
theorem IsLengthMinimal.length_eq {σ τ : V → List α}
    (hσ : e.IsLengthMinimal σ) (hτ : e.IsLengthMinimal τ) :
    (evalWord σ e.lhs).length = (evalWord τ e.lhs).length :=
  Nat.le_antisymm (hσ.le_length τ hτ.solution) (hτ.le_length σ hσ.solution)

/-- The image of every variable is at most as long as the solution word. This includes
variables appearing only on the right and unused variables, whose normalized image is empty. -/
theorem NonerasingSolution.image_length_le {σ : V → List α} (hσ : e.NonerasingSolution σ)
    (i : V) : (σ i).length ≤ (evalWord σ e.lhs).length := by
  classical
  by_cases h : e.Occurs i
  · rcases List.mem_append.mp h with hl | hr
    · exact length_le_evalWord_of_mem σ hl
    · rw [hσ.1]
      exact length_le_evalWord_of_mem σ hr
  · have hz : σ i = [] := by simpa using mt (hσ.2 i).mp h
    simp [hz]

/-- The finite list of occurring variable names, with multiplicity. -/
def varNames : List V := (e.lhs ++ e.rhs).filterMap (Sum.elim (fun _ => none) some)

@[simp] theorem mem_variables {i : V} : i ∈ e.varNames ↔ e.Occurs i := by
  constructor
  · intro h
    obtain ⟨a, ha, hai⟩ := List.mem_filterMap.mp h
    cases a with
    | inl a => cases hai
    | inr j => cases Option.some.inj hai; exact ha
  · intro h
    exact List.mem_filterMap.mpr ⟨.inr i, h, rfl⟩

private theorem getVal_map_of_not_mem [DecidableEq V] (vs : List V) (σ : V → List α)
    {i : V} (hi : i ∉ vs) : getVal (vs.map fun j => (j, σ j)) i = [] := by
  induction vs with
  | nil => rfl
  | cons j vs ih =>
    have hij : i ≠ j := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have hiv : i ∉ vs := fun h => hi (List.mem_cons_of_mem _ h)
    simp [getVal, hij, ih hiv]

/-- Over a finite alphabet there are only finitely many normalized minimal solutions.
No finiteness assumption on the ambient variable type is needed: the equation bounds its support. -/
theorem finite_isLengthMinimal [Finite α] : Set.Finite {σ | e.IsLengthMinimal σ} := by
  classical
  by_cases hex : ∃ σ, e.IsLengthMinimal σ
  · obtain ⟨τ, hτ⟩ := hex
    let _ := Fintype.ofFinite α
    let N := (evalWord τ e.lhs).length
    let candidates := (assignLists (α := α) e.varNames N).toFinset
    refine (candidates.finite_toSet.image getVal).subset ?_
    intro σ hσ
    have hσ : e.IsLengthMinimal σ := hσ
    let l := e.varNames.map fun i => (i, σ i)
    have hkeys : l.map Prod.fst = e.varNames :=
      (List.map_map (l := e.varNames)).trans (List.map_id e.varNames)
    have hvalues : l.map Prod.snd = e.varNames.map σ := List.map_map
    refine ⟨l, List.mem_toFinset.mpr (mem_assignLists.mpr ⟨hkeys, ?_⟩), ?_⟩
    · intro w hw
      rw [hvalues] at hw
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      exact (hσ.solution.image_length_le e i).trans (hσ.le_length τ hτ.solution)
    · funext i
      by_cases hi : i ∈ e.varNames
      · exact getVal_map hi
      · have hz : σ i = [] := by simpa using mt (hσ.solution.2 i).mp (mt e.mem_variables.mpr hi)
        exact (getVal_map_of_not_mem e.varNames σ hi).trans hz.symm
  · have he : {σ | e.IsLengthMinimal σ} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun σ hσ => hex ⟨σ, hσ⟩)
    rw [he]
    exact Set.finite_empty

/-- Filter predicate that preserves letters and discards the designated variables. -/
def kept [DecidableEq V] (s : Finset V) : α ⊕ V → Bool
  | .inl _ => true
  | .inr i => decide (i ∉ s)

/-- Delete every occurrence of each variable in `s`, leaving constants in place. -/
def eraseVars [DecidableEq V] (s : Finset V) : WordEq α V :=
  ⟨e.lhs.filter (kept s), e.rhs.filter (kept s)⟩

@[simp] theorem occurs_eraseVars [DecidableEq V] (s : Finset V) (i : V) :
    (e.eraseVars s).Occurs i ↔ e.Occurs i ∧ i ∉ s := by
  simp only [Occurs, eraseVars, ← List.filter_append, List.mem_filter, kept, decide_eq_true_eq]

private theorem evalWord_filter_kept [DecidableEq V] (s : Finset V) (σ : V → List α)
    (hz : ∀ i ∈ s, σ i = []) (w : List (α ⊕ V)) :
    evalWord σ (w.filter (kept s)) = evalWord σ w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl a =>
      have hf : (Sum.inl a :: w).filter (kept s) = Sum.inl a :: w.filter (kept s) := rfl
      rw [hf]
      simpa only [evalWord, List.flatMap_cons, Sum.elim_inl] using congrArg ([a] ++ ·) ih
    | inr i =>
      by_cases hi : i ∈ s
      · have hf : (Sum.inr i :: w).filter (kept s) = w.filter (kept s) := by
          simp [kept, hi]
        rw [hf]
        simpa only [evalWord, List.flatMap_cons, Sum.elim_inr, hz i hi, List.nil_append] using ih
      · have hf : (Sum.inr i :: w).filter (kept s) = Sum.inr i :: w.filter (kept s) := by
          simp [kept, hi]
        rw [hf]
        simpa only [evalWord, List.flatMap_cons, Sum.elim_inr] using congrArg (σ i ++ ·) ih

/-- Erasing variables with empty images preserves satisfaction under that substitution. -/
theorem satisfies_eraseVars_iff [DecidableEq V] (s : Finset V) (σ : V → List α)
    (hz : ∀ i ∈ s, σ i = []) : (e.eraseVars s).Satisfies σ ↔ e.Satisfies σ := by
  simp only [Satisfies, eraseVars, evalWord_filter_kept s σ hz]

/-- Satisfiability reduces to nonerasing satisfiability by guessing the occurring variables
with empty images and deleting them everywhere. -/
theorem exists_satisfies_iff_eraseVars [DecidableEq V] :
    (∃ σ, e.Satisfies σ) ↔ ∃ s : Finset V, (∀ i ∈ s, e.Occurs i) ∧
      ∃ σ, (e.eraseVars s).NonerasingSolution σ := by
  classical
  constructor
  · rintro ⟨σ, hs⟩
    let τ := normalizeWordSubst σ (e.lhs ++ e.rhs)
    let s := e.varNames.toFinset.filter fun i => σ i = []
    have smem (i : V) : i ∈ s ↔ e.Occurs i ∧ σ i = [] := by simp [s]
    have hmem (i : V) (hi : e.Occurs i) : τ i = σ i := normalizeWordSubst_of_mem σ hi
    have hnmem (i : V) (hi : ¬ e.Occurs i) : τ i = [] := normalizeWordSubst_of_not_mem σ hi
    have hzero (i : V) (hi : i ∈ s) : τ i = [] := by
      obtain ⟨ho, hz⟩ := (smem i).mp hi
      exact (hmem i ho).trans hz
    have heq : e.Satisfies τ := by
      unfold Satisfies at hs ⊢
      rw [evalWord_eq_of_agree_on_vars (fun i h => hmem i (List.mem_append_left _ h)),
        evalWord_eq_of_agree_on_vars (fun i h => hmem i (List.mem_append_right _ h))]
      exact hs
    refine ⟨s, fun i h => ((smem i).mp h).1, τ, (e.satisfies_eraseVars_iff s τ hzero).mpr heq, ?_⟩
    intro i
    rw [e.occurs_eraseVars]
    constructor
    · intro hi
      exact ⟨by_contra (fun hn => hi (hnmem i hn)), fun h => hi (hzero i h)⟩
    · rintro ⟨ho, hns⟩ hz
      exact hns ((smem i).mpr ⟨ho, (hmem i ho).symm.trans hz⟩)
  · rintro ⟨s, _, σ, hs⟩
    refine ⟨σ, (e.satisfies_eraseVars_iff s σ ?_).mp hs.1⟩
    intro i hi
    by_contra hn
    exact ((e.occurs_eraseVars s i).mp ((hs.2 i).mp hn)).2 hi

end Cslib.AutomatedReasoning.StringConstraints.WordEq
