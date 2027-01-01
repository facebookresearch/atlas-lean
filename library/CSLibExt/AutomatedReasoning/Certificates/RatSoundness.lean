/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.Certificates.RupRat

/-!
# Satisfiability under RAT addition

If a model falsifies the proposed clause, the RAT condition lets us set its pivot
to true while keeping every clause of the original formula satisfied.
-/

public section

namespace Cslib.Logic.LegacyPL.CNF

open Cslib.Algorithms.SAT.UnitPropagation

variable {F : CNF} {C : CNFClause} {p : Nat × Bool}

-- The checker keeps the whole proposed clause C in front of the filtered old clause E.
private theorem satisfies_checker_tail {E : CNFClause} {v : Nat → Bool}
    (h : F.IsRUP (C ++ E)) (hv : F.Satisfies v) (hC : ¬ C.Satisfies v) :
    E.Satisfies v := by
  by_contra hE
  apply upConflict_unsat (isRUP_iff_upConflict.mp h)
  refine ⟨v, satisfies_append.mpr ⟨?_, ?_⟩⟩
  · intro D hD
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hD
    simpa only [CNFClause.satisfies_def, List.mem_dedup] using hv B hB
  · intro D hD
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hD
    refine ⟨_, List.mem_singleton_self _, Bool.eq_not_of_ne ?_⟩
    intro htrue
    rcases List.mem_append.mp hl with hl | hl
    · exact hC ⟨l, hl, htrue⟩
    · exact hE ⟨l, hl, htrue⟩

/-- If a clause `C` is a resolution asymmetric tautology on a literal `p` with respect
to a CNF formula `F`, then `F` is satisfiable if and only if `C :: F` is satisfiable.
The pivot may have either polarity, and the satisfying assignments may differ.

Source: B. Kiesl, A. Rebola-Pardo, M. J. H. Heule and A. Biere, *Simulating strong practical
proof systems with extended resolution*, Journal of Automated Reasoning 64:1247–1267, 2020,
<https://cca.informatik.uni-freiburg.de/papers/KieslRebolaPardoHeuleBiere-JAR20.pdf>,
§3.2, statement and proof idea after Example 1, citing Järvisalo, Heule and Biere (IJCAR 2012)
(not read; unverified).

Source: N. Wetzler, M. J. H. Heule and W. A. Hunt Jr., *DRAT-trim: efficient checking and
trimming using expressive clausal proofs*, Theory and Applications of Satisfiability Testing
(SAT 2014), LNCS 8561, Springer, 2014, pp. 422–429,
<https://www.cs.utexas.edu/~marijn/publications/drat-trim.pdf>, §2, the case $C \notin F$
(not read; unverified). -/
theorem IsRAT.satEquivalent_cons (h : F.IsRAT C p) : F.SatEquivalent (C :: F) := by
  rw [satEquivalent_iff, cnfSat_iff_exists_satisfies, cnfSat_iff_exists_satisfies]
  constructor
  · rintro ⟨v, hv⟩
    by_cases hC : C.Satisfies v
    · exact ⟨v, satisfies_cons.mpr ⟨hC, hv⟩⟩
    obtain ⟨hp, hcheck⟩ := isRAT_iff_checker.mp h
    have hneg : v p.1 = !p.2 := Bool.eq_not_of_ne fun heq ↦ hC ⟨p, hp, heq⟩
    refine ⟨_, satisfies_of_satisfies_restrict (assignment := v) (literal := p) ?_⟩
    rw [restrict_cons, ite_eq_left hp]
    intro E hE
    obtain ⟨D, hD, _, rfl⟩ := mem_restrict_iff.mp hE
    by_cases hbar : (p.1, !p.2) ∈ D
    · obtain ⟨l, hl, htrue⟩ := satisfies_checker_tail (hcheck D hD hbar) hv hC
      obtain ⟨hlD, hne⟩ := List.mem_filter.mp hl
      refine ⟨l, CNFClause.mem_restrict.mpr ⟨hlD, ?_⟩, htrue⟩
      intro heq
      have hpol : l.2 = !p.2 := by rw [← CNFLiteral.satisfies_def.mp htrue, heq, hneg]
      exact of_decide_eq_true hne (Prod.ext heq hpol)
    · exact (CNFClause.satisfies_restrict_iff (literal := (p.1, !p.2)) hneg hbar).mpr (hv D hD)
  · rintro ⟨v, hv⟩
    exact ⟨v, (satisfies_cons.mp hv).2⟩

end Cslib.Logic.LegacyPL.CNF
