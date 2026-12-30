/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.BlockedClauses
public import CSLibExt.AutomatedReasoning.Certificates.RupRat

/-!
# Soundness of RUP clause addition

If reverse unit propagation certifies a clause $C$ with respect to a CNF formula $F$, then every
assignment that satisfies $F$ also satisfies $C$. Hence $F$ and $F$ with $C$ appended are
logically equivalent and satisfiability-equivalent.

## Main results

* `Cslib.Logic.LegacyPL.CNF.isRUP_sound`: soundness of adding a RUP clause.
-/

public section

namespace Cslib.Logic.LegacyPL.CNF

open Cslib.Algorithms.SAT.UnitPropagation

-- An assignment that satisfies `F` and falsifies `C` satisfies the formula of duplicate-free
-- clauses of `F` followed by the negated units of `C`, on which `IsRUP` propagates.
private theorem satisfies_rup_formula {F : CNF} {C : CNFClause} {assignment : Nat → Bool}
    (hF : F.Satisfies assignment) (hC : ¬C.Satisfies assignment) :
    CNF.Satisfies assignment (F.map List.dedup ++ C.map fun l ↦ [(l.1, !l.2)]) := by
  intro clause hclause
  rcases List.mem_append.mp hclause with h | h
  · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h
    obtain ⟨l, hl, hsat⟩ := hF D hD
    exact ⟨l, List.mem_dedup.mpr hl, hsat⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    have hne : assignment l.1 ≠ l.2 := fun heq ↦ hC ⟨l, hl, heq⟩
    refine ⟨(l.1, !l.2), List.mem_singleton_self _, ?_⟩
    simp only [CNFLiteral.satisfies_def]
    cases h1 : assignment l.1 <;> cases h2 : l.2 <;> simp_all

/-- **Soundness of RUP clause addition.** Let $F$ be a CNF formula and $C$ a clause that is not
a tautology (`Cslib.Logic.LegacyPL.CNF.Blocked.IsTautology`: no variable occurs in $C$ with both
polarities), with literals over variables indexed by $\mathbb{N}$. Suppose $C$ is a reverse unit
propagation (RUP)
clause for $F$ (`Cslib.Logic.LegacyPL.CNF.IsRUP`): unit propagation on $F$ together with the
unit clauses $\{\bar\ell\}$, one for each literal $\ell$ of $C$, derives the empty clause. Then
$F$ semantically entails $C$: every assignment of truth values to the variables that satisfies
$F$ also satisfies $C$. Moreover $F$ and the formula $F \cup \{C\}$ obtained by appending $C$ to
$F$ are logically equivalent, that is, they have the same satisfying assignments, and they are
satisfiability-equivalent: both are satisfiable or both are unsatisfiable. The hypothesis that
$C$ is not a tautology is kept because the repository page cited below states it; the proof
does not use it.

Source: as stated on the repository page `graph/roadmap/Logic/proof-theory/proof-complexity/`
`extended-frege-and-bounded-arithmetic/cdcl-and-certified-clausal-proofs/`
`rup-soundness-via-unit-propagation.md`, which credits [E. Goldberg and Y. Novikov,
*Verification of proofs of unsatisfiability for CNF formulas* (Section 2: RUP check soundness
via unit propagation)][goldberg2003verification] (not read; unverified) and [N. Wetzler,
M. J. H. Heule, and W. A. Hunt Jr., *DRAT-trim: efficient checking and trimming using expressive
clausal proofs* (Section 2: AT/RUP soundness)][wetzler2014drattrim] (not read; unverified). -/
theorem isRUP_sound {F : CNF} {C : CNFClause} (_hC : ¬Blocked.IsTautology C) (h : F.IsRUP C) :
    (∀ assignment : Nat → Bool, F.Satisfies assignment → C.Satisfies assignment) ∧
      F.LogicallyEquivalent (F ++ [C]) ∧ F.SatEquivalent (F ++ [C]) := by
  have hentails : ∀ assignment : Nat → Bool, F.Satisfies assignment →
      C.Satisfies assignment := by
    intro assignment hF
    by_contra hC
    exact not_cnfSat_of_upConflict (isRUP_iff_upConflict.mp h)
      (cnfSat_iff_exists_satisfies.mpr ⟨assignment, satisfies_rup_formula hF hC⟩)
  have hequiv : F.LogicallyEquivalent (F ++ [C]) := by
    intro assignment
    constructor
    · intro hF clause hclause
      rcases List.mem_append.mp hclause with hmem | hmem
      · exact hF clause hmem
      · rw [List.mem_singleton.mp hmem]
        exact hentails assignment hF
    · intro hFC clause hclause
      exact hFC clause (List.mem_append_left _ hclause)
  refine ⟨hentails, hequiv, ?_⟩
  rw [satEquivalent_iff, cnfSat_iff_exists_satisfies, cnfSat_iff_exists_satisfies]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (hequiv a).mp ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, (hequiv a).mpr ha⟩⟩

end Cslib.Logic.LegacyPL.CNF
