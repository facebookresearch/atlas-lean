/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PDA.PushdownSaturationCost.Accounting

/-!
# Time and space for pushdown predecessor saturation

The direct agenda handles arbitrary pushes by indexing their prefixes. The split agenda
uses dense normalization, but scans only original destinations, even for a rule starting at
a fresh control. Lifting the base and mapping the destination enumeration are changes of
tags on queries and iterators, not input scans. The iterator carries the original state count,
so no state is visited for an empty rule list. Only the new table is restricted on output.
Both algorithms share the input transitions and finals.
-/

noncomputable section

namespace Cslib.Automata.PushdownSaturation.Cost

open DenseNormalForm

variable {P Q Γ : Type} [Fintype P] [Fintype Q] [Fintype Γ]
  [DecidableEq P] [DecidableEq Q] [DecidableEq Γ]

/-- Run the prefix agenda on the given rules with all original states as destinations.
Charge packing once and return a view of the input extended by the added edges. -/
public def runDirect (rs : List (Rule P Γ)) (A : StackAutomaton P Q Γ) : RunResult P Q Γ :=
  let l := execute rs A Finset.univ
  account ⟨A.edges ∪ l.added, A.final⟩ l A.edges.card (rs.length + letters rs) 0

/-- Split the rules through fresh controls, run with original destinations, then drop the
auxiliary edges. Charge splitting, packing and a restriction pass over the new records. -/
public def runSplit (rs : List (Rule P Γ)) (A : StackAutomaton P Q Γ) : RunResult P Q Γ :=
  let rules := normalize rs
  let l := execute rules (liftAutomaton A) (Finset.univ.map embedState)
  account ⟨A.edges ∪ restrictEdges l.added, A.final⟩ l A.edges.card
    (rs.length + letters rs + rules.length + letters rules) l.added.card

private lemma direct_spec (rs : List (Rule P Γ)) (hr : rs.Nodup) (A : StackAutomaton P Q Γ)
    (hn : rs.length + freshCount rs = 0 ∨ 0 < Fintype.card P + Fintype.card Q) :
    (runDirect rs A).out = saturate rs.toFinset A ∧
    Bounds A (runDirect rs A) (rs.length + freshCount rs) := by
  obtain ⟨out, events, _, peak⟩ := execute_spec hr A Finset.univ (fun _ _ _ _ ↦ Finset.mem_univ _)
  refine ⟨out, ?_⟩
  simp only [Finset.card_univ, Fintype.card_sum] at events peak
  have hl := letters_le rs
  apply account_bounds _ _ _ _ _ _ _ hn _ _ _ events peak
  · exact Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul_right _ hl)
  · omega
  · exact Nat.zero_le _

private lemma split_spec (rs : List (Rule P Γ)) (hr : rs.Nodup) (A : StackAutomaton P Q Γ)
    (hn : rs.length + freshCount rs = 0 ∨ 0 < Fintype.card P + Fintype.card Q) :
    (runSplit rs A).out = restrictAutomaton (saturate (normalize rs).toFinset
      (liftAutomaton (cap := freshCount rs) A)) ∧
    Bounds A (runSplit rs A) (rs.length + freshCount rs) := by
  let B := liftAutomaton (cap := freshCount rs) A
  let U : Finset (Control P (freshCount rs) ⊕ Q) := Finset.univ.map embedState
  have hU : U.card = Fintype.card P + Fintype.card Q := by
    simp [U]
  have ht := targets_original_of_least rs A (saturate_isLeast (normalize rs).toFinset B).2.2.2
  obtain ⟨out, events, size, peak⟩ := execute_spec (normalize_nodup hr) B U (by
    intro u a v he
    obtain ⟨x, rfl⟩ := ht he
    exact Finset.mem_map_of_mem _ (Finset.mem_univ x))
  constructor
  · change _ = restrictAutomaton (saturate (normalize rs).toFinset B)
    rw [← out]
    let l := execute (normalize rs) B U
    let C := StackAutomaton.mk (B.edges ∪ l.added) B.final
    have edge : (restrictAutomaton C).edges = A.edges ∪ restrictEdges l.added := by
      ext e
      rw [restrictAutomaton_edges, mem_restrictEdges]
      simp only [C, B, liftAutomaton, Finset.mem_union, Finset.mem_map', mem_restrictEdges]
    have final : (restrictAutomaton C).final = A.final := restrict_final_eq_of_lifted rfl
    exact congrArg₂ StackAutomaton.mk edge.symm final.symm
  · rw [hU] at events size peak
    have hl := letters_le rs
    have hs := letters_le (normalize rs)
    rw [freshCount_eq_zero _ (normalize_short rs), Nat.add_zero] at hs
    apply account_bounds _ _ _ _ _ _ _ hn _ _ size events peak
    · exact Nat.add_le_add (normalize_length rs).le
        (Nat.mul_le_mul_right _ (hs.trans (by rw [normalize_length])))
    · rw [normalize_length] at hs ⊢
      omega

/-- For finite control, auxiliary and symbol types with decidable equality, distinct rules
and an initial automaton without transitions into controls, the bounded direct agenda
computes the least saturation and accepts exactly the reflexive transitive predecessors.
With `n` original states, `m` base edges and `d` rules after splitting, its indexed-table
work is at most `1024 (1 + n² d)` and its peak storage at most `256 (1 + m + n d)`.
For pushes of length at most two the original rule count suffices. Splitting introduces
one extra rule per letter beyond two in each push, leaving only pushes of length at most
two. The split run computes the restriction of the lifted saturation, accepts exactly the
same predecessors, and has the same bounds in `n`, `m` and `d`, including restriction.

The bounds for these prefix agendas are derived here. For the saturation problem and
complexity bounds see S. Schwoon, *Model-checking pushdown systems*, PhD thesis, 2002,
§3.1.1 and Theorems 3.2 and 3.4 (not read; unverified). -/
public theorem saturation_work_space (rs : List (Rule P Γ)) (hr : rs.Nodup)
    (A : StackAutomaton P Q Γ) (hA : A.NoControlEntry) :
    let d := rs.length + freshCount rs
    let direct := runDirect rs A
    let split := runSplit rs A
    direct.out = saturate rs.toFinset A ∧
    (∀ x, direct.out.accepts x ↔ preStar rs.toFinset A x) ∧ Bounds A direct d ∧
    ((∀ r ∈ rs, r.push.length ≤ 2) → Bounds A direct rs.length) ∧
    (normalize rs).length = d ∧ (∀ r ∈ normalize rs, r.push.length ≤ 2) ∧
    split.out = restrictAutomaton (saturate (normalize rs).toFinset
      (liftAutomaton (cap := freshCount rs) A)) ∧
    (∀ x, split.out.accepts x ↔ preStar rs.toFinset A x) ∧ Bounds A split d := by
  have hn : rs.length + freshCount rs = 0 ∨ 0 < Fintype.card P + Fintype.card Q := by
    cases rs with
    | nil => exact .inl (by rw [freshCount_eq_zero [] (by simp)]; rfl)
    | cons r _ =>
      have hp := Fintype.card_pos_iff.mpr (show Nonempty P from ⟨r.source⟩)
      exact .inr (by omega)
  obtain ⟨hd, bd⟩ := direct_spec rs hr A hn
  obtain ⟨hs, bs⟩ := split_spec rs hr A hn
  refine ⟨hd, ?_, bd, ?_, normalize_length rs, normalize_short rs, hs, ?_, bs⟩
  · rw [hd]
    exact saturate_accepts_iff_preStar _ hA
  · intro h
    simpa only [freshCount_eq_zero rs h, Nat.add_zero] using bd
  · rw [hs]
    exact restrict_saturate_lift_accepts_iff rs hA

end Cslib.Automata.PushdownSaturation.Cost
