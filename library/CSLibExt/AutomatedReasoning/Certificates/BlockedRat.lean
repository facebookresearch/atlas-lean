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
# Blocking literals certify resolution asymmetric tautologies

A literal $p$ blocks $C$ relative to $F$ when $p \in C$ and every resolvent on $p$ with a clause
of $F$ containing $\bar p$ is a tautology. Blocking depends only on the set of clauses in $F$.
The RAT certificate uses the original list of clauses: the two opposite literals in a tautological
resolvent give opposite unit clauses for reverse unit propagation.

## References

- [B. Kiesl, A. Rebola-Pardo, M. J. H. Heule and A. Biere, *Simulating Strong Practical Proof
  Systems with Extended Resolution* (§5, Definition 7 and the remark after Example 6)][kiesl2020er]
- [M. Järvisalo, A. Biere and M. Heule, *Blocked Clause Elimination*
  (§4, Definitions 1–2)][jarvisalo2010bce]
-/

public section

namespace Cslib.Logic.LegacyPL.CNF.Blocked

private theorem isRUP_of_isTautology {R : CNFClause} (hR : IsTautology R) (F : CNF) :
    F.IsRUP R := by
  obtain ⟨x, hpos, hneg⟩ := hR
  apply isRUP_iff_upConflict.mpr
  refine .step _ (x, false) (List.mem_append_right _ (List.mem_map.mpr ⟨(x, true), hpos, rfl⟩)) ?_
  apply Cslib.Algorithms.SAT.UnitPropagation.UPConflict.empty
  exact mem_restrict_iff.mpr ⟨[(x, true)],
    List.mem_append_right _ (List.mem_map.mpr ⟨(x, false), hneg, rfl⟩), by simp,
    by simp [CNFClause.restrict]⟩

/-- **Every blocked clause is a RAT.** If $p$ blocks $C$ relative to the clauses of a CNF formula
$F$, then $C$ is a resolution asymmetric tautology on that same $p$ relative to $F$.

Source: [B. Kiesl, A. Rebola-Pardo, M. J. H. Heule and A. Biere, *Simulating Strong Practical
Proof Systems with Extended Resolution* (§5, remark after Example 6)][kiesl2020er]. -/
theorem IsBlockedBy.isRAT {F : CNF} {C : CNFClause} {p : Nat × Bool}
    (h : IsBlockedBy {D | D ∈ F} C p) : F.IsRAT C p :=
  ⟨h.1, fun D hD hneg ↦ isRUP_of_isTautology (h.2 D hD hneg) F⟩

/-- **A blocked clause has a RAT pivot.** If $C$ is blocked relative to the clauses of $F$, then
some literal $p$ both blocks $C$ and certifies that $C$ is a resolution asymmetric tautology on $p$
relative to $F$.

Source: [B. Kiesl, A. Rebola-Pardo, M. J. H. Heule and A. Biere, *Simulating Strong Practical
Proof Systems with Extended Resolution* (§5, Definition 7 and the paragraph after
Example 6)][kiesl2020er]. -/
theorem IsBlocked.isRAT {F : CNF} {C : CNFClause} (h : IsBlocked {D | D ∈ F} C) :
    ∃ p, IsBlockedBy {D | D ∈ F} C p ∧ F.IsRAT C p := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, hp, hp.isRAT⟩

end Cslib.Logic.LegacyPL.CNF.Blocked
