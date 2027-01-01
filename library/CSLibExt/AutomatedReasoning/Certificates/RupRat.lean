/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.UnitPropagation.Basic
public import CSLibExt.Logics.Propositional.CNF.Resolution
public import Mathlib.Data.List.AList
public import Mathlib.Data.List.Dedup

import CSLibExt.Logics.Propositional.CNF.RestrictionCons

/-!
# RUP and RAT clauses

Reverse unit propagation (RUP) tests for a propagation conflict after adding the negation of
each literal of the proposed clause as a unit. Pivoted resolution asymmetric tautology (RAT)
requires that the resolvent with every formula clause containing the complementary pivot be RUP.
The equivalent checker formulation keeps the pivot in the tested clause. These are predicates
on clauses, not checks of a particular sequence of LRAT hints.

The namespace `LRAT` adds the hint-guided checks of one LRAT proof step, on a formula stored as a
finite map from clause identifiers to clauses. `LRAT.step_certifies` shows that every accepted
step preserves satisfiability, that a clause accepted by its positive hints is RUP, and that a
clause accepted by its groups of hints is RAT on its first literal.

## References

- Luís Cruz-Filipe, Marijn Heule, Warren Hunt, Matt Kaufmann, and Peter Schneider-Kamp,
  *Efficient Certified RAT Verification*, CADE 2017, LNCS 10395, Springer, §2
  (unit propagation, AT, and the checker clause): https://www.cs.cmu.edu/~mheule/publications/lrat.pdf
- Matti Järvisalo, Marijn Heule, and Armin Biere, *Inprocessing Rules*, IJCAR 2012,
  LNCS 7364, Springer, §2 and Definition 3(ii) (resolvents, the two equivalence notions,
  and the pivoted part of the resolution variant): https://fmv.jku.at/papers/JarvisaloHeuleBiere-IJCAR12.pdf
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.CNF

open Cslib.Algorithms.SAT.UnitPropagation

/-- **Reverse unit propagation (RUP).** A clause $C$ is an asymmetric tautology (AT) with
respect to $F$ if unit propagation from $F \land \bar C$ reaches an empty clause. Each literal of
$C$ contributes a unit containing its complement, given by flipping its Boolean polarity.
Duplicate occurrences in each input clause of $F$ are discarded before propagation, so that a
clause with just one distinct literal counts as a unit. The empty clause contributes no units.
See *Efficient Certified RAT Verification*, §2. -/
def IsRUP (F : CNF) (C : CNFClause) : Prop :=
  UPConflict (F.map List.dedup ++ C.map fun l ↦ [(l.1, !l.2)])

/-- **RUP in terms of conflict derivations.** $C$ is RUP with respect to $F$ exactly when the
formula of duplicate-free input clauses, followed by one negated unit per occurrence in $C$,
admits a unit-propagation conflict derivation. -/
theorem isRUP_iff_upConflict {F : CNF} {C : CNFClause} :
    F.IsRUP C ↔ UPConflict (F.map List.dedup ++ C.map fun l ↦ [(l.1, !l.2)]) := Iff.rfl

/-- **Resolution asymmetric tautology on a pivot.** A clause $C$ is RAT on $p$ with respect to
$F$ if $p \in C$ and, for every $D \in F$ containing $\bar p$, the resolvent
$(C \setminus \{p\}) \cup (D \setminus \{\bar p\})$ is RUP with respect to $F$. Resolution takes
its positive parent first, so the parents swap when $p$ is negative. If no $D$ contains $\bar p$,
only pivot membership is required; the empty clause has no pivot. This is the pivoted condition
of *Inprocessing Rules*, Definition 3(ii), with the property AT. -/
def IsRAT (F : CNF) (C : CNFClause) (p : Nat × Bool) : Prop :=
  p ∈ C ∧ ∀ D ∈ F, (p.1, !p.2) ∈ D →
    F.IsRUP (if p.2 then CNFClause.resolvent p.1 C D else CNFClause.resolvent p.1 D C)

/-- **Pivoted RAT in terms of resolvents.** $C$ is RAT on $p$ with respect to $F$ exactly when
$p$ occurs in $C$ and each clause of $F$ containing its complement gives a RUP resolvent. The
positive parent is $C$ for a positive pivot and the formula clause for a negative pivot. -/
theorem isRAT_iff_resolvent {F : CNF} {C : CNFClause} {p : Nat × Bool} :
    F.IsRAT C p ↔ p ∈ C ∧ ∀ D ∈ F, (p.1, !p.2) ∈ D →
      F.IsRUP (if p.2 then CNFClause.resolvent p.1 C D else CNFClause.resolvent p.1 D C) := Iff.rfl

/-- **Logical equivalence of CNF formulas.** $F$ and $G$ are logically equivalent if every
Boolean assignment to the natural-number variables satisfies $F$ exactly when it satisfies $G$.
See *Inprocessing Rules*, §2. -/
def LogicallyEquivalent (F G : CNF) : Prop :=
  ∀ assignment : Nat → Bool, F.Satisfies assignment ↔ G.Satisfies assignment

/-- **Logical equivalence via assignments.** Two CNF formulas are logically equivalent exactly
when each Boolean assignment satisfies either both formulas or neither. -/
theorem logicallyEquivalent_iff {F G : CNF} :
    F.LogicallyEquivalent G ↔
      ∀ assignment : Nat → Bool, F.Satisfies assignment ↔ G.Satisfies assignment := Iff.rfl

/-- **Satisfiability equivalence of CNF formulas.** $F$ and $G$ are satisfiability-equivalent if
both are satisfiable or both are unsatisfiable. Satisfying assignments need not coincide.
See *Inprocessing Rules*, §2. -/
def SatEquivalent (F G : CNF) : Prop := CNFSat F ↔ CNFSat G

/-- **Satisfiability equivalence via satisfiability.** $F$ and $G$ are satisfiability-equivalent
exactly when satisfiability of each formula implies satisfiability of the other. -/
theorem satEquivalent_iff {F G : CNF} : F.SatEquivalent G ↔ (CNFSat F ↔ CNFSat G) := Iff.rfl

private theorem upConflict_mono {F G : CNF} (h : UPConflict F) (hsub : F ⊆ G) : UPConflict G := by
  induction h generalizing G with
  | empty _ hnil => exact .empty G (hsub hnil)
  | step _ l hl _ ih =>
    refine .step G l (hsub hl) (ih ?_)
    intro D hD
    obtain ⟨E, hE, hnot, heq⟩ := mem_restrict_iff.mp hD
    exact mem_restrict_iff.mpr ⟨E, hsub hE, hnot, heq⟩

private theorem restrict_comm {l m : Nat × Bool} (hne : l.1 ≠ m.1) (F : CNF) :
    (F.restrict l).restrict m = (F.restrict m).restrict l := by
  induction F with
  | nil => simp
  | cons D F ih =>
    by_cases hlD : l ∈ D <;> by_cases hmD : m ∈ D <;>
      simp [hlD, hmD, hne, Ne.symm hne, ih, CNFClause.restrict, List.filter_filter, Bool.and_comm]

-- Fixing a literal cannot destroy a propagation conflict: a step on that variable is
-- either already performed or immediately contradictory, and other steps commute.
private theorem upConflict_restrict {F : CNF} (h : UPConflict F) (l : Nat × Bool) :
    UPConflict (F.restrict l) := by
  induction h with
  | empty F hnil =>
    exact .empty _ (mem_restrict_iff.mpr ⟨[], hnil, by simp, by simp⟩)
  | step F m hm hrest ih =>
    by_cases heq : m = l
    · subst m
      exact hrest
    have hnot : l ∉ [m] := by simpa [eq_comm] using heq
    by_cases hx : m.1 = l.1
    · exact .empty _ (mem_restrict_iff.mpr ⟨[m], hm, hnot, by simp [hx]⟩)
    · refine .step _ m (mem_restrict_iff.mpr ⟨[m], hm, hnot, by simp [hx]⟩) ?_
      rw [restrict_comm (Ne.symm hx)]
      exact ih

-- The complementary units either expose the remaining literal or already yield a conflict.
-- Thus a conflict obtained with the extra unit can also be obtained without it.
private theorem upConflict_of_forced_unit {F : CNF} {D : CNFClause} {p : Nat × Bool}
    (hD : D ∈ F) (hN : D.Nodup) (hp : p ∈ D)
    (hneg : ∀ m ∈ D, m ≠ p → [(m.1, !m.2)] ∈ F)
    (h : UPConflict ([p] :: F)) : UPConflict F := by
  by_cases hpF : [p] ∈ F
  · apply upConflict_mono h
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hE
    · exact hpF
    · exact hE
  by_cases hother : ∃ m ∈ D, m ≠ p
  · obtain ⟨m, hm, hmp⟩ := hother
    let n := (m.1, !m.2)
    have hn : [n] ∈ F := hneg m hm hmp
    have hvar : p.1 ≠ n.1 := by
      intro hv
      have hb : p.2 ≠ m.2 := fun he ↦ hmp (Prod.ext hv.symm he.symm)
      have heq : p = n := Prod.ext hv (Bool.eq_not_of_ne hb)
      exact hpF (heq.symm ▸ hn)
    by_cases hnD : n ∈ D
    · have hmF : [m] ∈ F := by
        simpa [n] using hneg n hnD (fun he ↦ hvar (congrArg Prod.fst he.symm))
      have hnot : n ∉ [m] := by
        obtain ⟨x, b⟩ := m
        cases b <;> simp [n]
      exact .step F n hn (.empty _ (mem_restrict_iff.mpr ⟨[m], hmF, hnot, by simp [n]⟩))
    · refine .step F n hn (upConflict_of_forced_unit (D := D.restrict n)
        (mem_restrict_iff.mpr ⟨D, hD, hnD, rfl⟩)
        (List.filter_sublist.nodup hN) (CNFClause.mem_restrict.mpr ⟨hp, hvar⟩) ?_ ?_)
      · intro q hq hqp
        obtain ⟨hqD, hqvar⟩ := CNFClause.mem_restrict.mp hq
        refine mem_restrict_iff.mpr ⟨_, hneg q hqD hqp, ?_, by simp [hqvar]⟩
        intro hmem
        have heq : n = (q.1, !q.2) := List.mem_singleton.mp hmem
        have hfst : (q.1, !q.2).1 = n.1 := congrArg Prod.fst heq.symm
        exact hqvar hfst
      · have hr := upConflict_restrict h n
        have hnot : n ∉ [p] := fun he ↦ hvar (congrArg Prod.fst (List.mem_singleton.mp he).symm)
        simpa only [restrict_cons, hnot, ite_false, CNFClause.restrict_cons, hvar,
          CNFClause.restrict_nil] using hr
  · have hsub : D ⊆ [p] := by
      intro m hm
      exact List.mem_singleton.mpr (not_ne_iff.mp (fun hmp ↦ hother ⟨m, hm, hmp⟩))
    have heq : D = [p] := List.Perm.eq_singleton
      ((List.perm_ext_iff_of_nodup hN (by simp)).mpr fun _ ↦
        ⟨fun hmem ↦ hsub hmem, fun hmem ↦ (List.mem_singleton.mp hmem).symm ▸ hp⟩)
    exact (hpF (heq ▸ hD)).elim
termination_by D.length
decreasing_by
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro heq
  have := List.length_filter_eq_length_iff.mp heq m hm
  simp at this

private theorem isRUP_mono {F : CNF} {C E : CNFClause} (h : F.IsRUP C) (hsub : C ⊆ E) :
    F.IsRUP E := by
  apply upConflict_mono h
  intro U hU
  rcases List.mem_append.mp hU with hU | hU
  · exact List.mem_append_left _ hU
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hU
    exact List.mem_append_right _ (List.mem_map.mpr ⟨l, hsub hl, rfl⟩)

private theorem isRUP_cons_of_complementary_clause {F : CNF} {R D : CNFClause}
    {p : Nat × Bool} (hD : D ∈ F) (hp : (p.1, !p.2) ∈ D)
    (hsub : ∀ l ∈ D, l ≠ (p.1, !p.2) → l ∈ R) (h : F.IsRUP (p :: R)) : F.IsRUP R := by
  apply upConflict_of_forced_unit (D := D.dedup) (p := (p.1, !p.2))
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨D, hD, rfl⟩)
  · exact List.nodup_dedup D
  · exact List.mem_dedup.mpr hp
  · intro l hl hne
    exact List.mem_append_right _ (List.mem_map.mpr ⟨l, hsub l (List.mem_dedup.mp hl) hne, rfl⟩)
  · apply upConflict_mono h
    simp only [List.map_cons, List.subset_def, List.mem_append, List.mem_cons]
    tauto

/-- **The LRAT RAT condition retaining the pivot.** A clause $C$ is RAT on $p$ with respect to
$F$ exactly when $p \in C$ and, for every $D \in F$ containing $\bar p$,
$C \cup (D \setminus \{\bar p\})$ is RUP with respect to $F$. The list on the right appends the
literals of $D$ other than $\bar p$ to all of $C$, including the pivot.
This is the pivoted test of *Efficient Certified RAT Verification*, §2, not the separate AT
branch or a claim about which hint sequences the executable checker accepts. -/
theorem isRAT_iff_checker {F : CNF} {C : CNFClause} {p : Nat × Bool} :
    F.IsRAT C p ↔ p ∈ C ∧ ∀ D ∈ F, (p.1, !p.2) ∈ D →
      F.IsRUP (C ++ D.filter (· ≠ (p.1, !p.2))) := by
  have check (D : CNFClause) (hD : D ∈ F) (hpD : (p.1, !p.2) ∈ D) :
      F.IsRUP (if p.2 then CNFClause.resolvent p.1 C D else CNFClause.resolvent p.1 D C) ↔
      F.IsRUP (C ++ D.filter (· ≠ (p.1, !p.2))) := by
    let R := if p.2 then CNFClause.resolvent p.1 C D else CNFClause.resolvent p.1 D C
    have hmem (l : Nat × Bool) : l ∈ R ↔
        (l ∈ C ∧ l ≠ p) ∨ (l ∈ D ∧ l ≠ (p.1, !p.2)) := by
      obtain ⟨x, b⟩ := p
      cases b <;> simp [R, or_comm]
    constructor
    · intro h
      apply isRUP_mono h
      intro l hl
      simpa [List.mem_filter] using (hmem l).mp hl |>.imp_left And.left
    · intro h
      apply isRUP_cons_of_complementary_clause (R := R) hD hpD
        (fun l hl hne ↦ (hmem l).mpr (Or.inr ⟨hl, hne⟩))
      apply isRUP_mono h
      intro l hl
      rw [List.mem_append, List.mem_filter, decide_eq_true_eq] at hl
      rw [List.mem_cons, hmem]
      by_cases heq : l = p <;> tauto
  exact isRAT_iff_resolvent.trans ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun D hD hpD ↦ (check D hD hpD).mp
    (h D hD hpD)⟩, fun ⟨hp, h⟩ ↦ ⟨hp, fun D hD hpD ↦ (check D hD hpD).mpr (h D hD hpD)⟩⟩

namespace LRAT

/-- **Indexed CNF formula.** An indexed formula is a finite map from natural-number clause
identifiers to clauses: a list of pairs of an identifier and a clause in which no identifier
occurs twice. -/
abbrev ClauseMap := AList fun _ : Nat ↦ CNFClause

/-- **Clauses of an indexed formula.** The CNF formula of an indexed formula $F$ is the list of
the clauses that $F$ stores, without their identifiers. -/
def clauses (F : ClauseMap) : CNF := F.entries.map Sigma.snd

/-- **Result of following hints.** Following a list of hints ends in one of three ways: a conflict,
a rejection, or the list of literals reached when no hint is left. -/
inductive HintResult
  /-- Some hinted clause has no literal outside the current list. -/
  | conflict
  /-- Some hint names no clause, or a clause with two or more literals outside the current list. -/
  | reject
  /-- The hints ran out, leaving this list of literals. -/
  | extended (C : CNFClause)
  deriving DecidableEq

/-- **Following LRAT hints.** Let $F$ be an indexed formula, $C$ a list of literals and
$i_1, \dots, i_r$ a list of identifiers. For each hint $i$ in turn, compute the set
$C_i \setminus C$ of literals of the clause $C_i$ that $F$ stores under $i$ and that are not in the
current list $C$. If the set is empty, stop with a conflict. If it is a single literal $m$, append
the complement $\bar m$ at the end of $C$ and go on with the next hint. If it has two or more
literals, or if $F$ stores no clause under $i$, reject. If no hint is left, return the list $C$
reached.

Source: L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann and P. Schneider-Kamp,
*Efficient certified RAT verification*, CADE 2017, LNCS 10395, Springer (Section 4, algorithm
check_RAT) (not read; unverified). -/
def followHints (F : ClauseMap) : List Nat → CNFClause → HintResult
  | [], C => .extended C
  | i :: hints, C =>
    match F.lookup i with
    | none => .reject
    | some D =>
      match (D.filter (· ∉ C)).dedup with
      | [] => .conflict
      | [m] => followHints F hints (C ++ [(m.1, !m.2)])
      | _ => .reject

/-- **Checking the groups of an LRAT addition step.** Let $F$ be an indexed formula, $C$ a list of
literals, $p$ a literal, and let each group consist of an identifier and a list of hints. The check
succeeds when every clause $C_i$ that $F$ stores under an identifier $i$ and that contains
$\bar p$ passes one of two tests: $C_i$ has a literal $l$ on a variable other than that of $p$ with
$\bar l \in C$; or some group with identifier $i$ has hints that, followed from
$C \cup (C_i \setminus \{\bar p\})$, reach a conflict.

Source: L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann and P. Schneider-Kamp,
*Efficient certified RAT verification*, CADE 2017, LNCS 10395, Springer (Section 4, algorithm
check_RAT) (not read; unverified). -/
def GroupsAccept (F : ClauseMap) (C : CNFClause) (p : Nat × Bool)
    (groups : List (Nat × List Nat)) : Prop :=
  ∀ e ∈ F.entries, (p.1, !p.2) ∈ e.2 →
    (∃ l ∈ e.2, l.1 ≠ p.1 ∧ (l.1, !l.2) ∈ C) ∨
      ∃ g ∈ groups, g.1 = e.1 ∧
        followHints F g.2 (C ++ e.2.filter (· ≠ (p.1, !p.2))) = .conflict

instance instDecidableGroupsAccept (F : ClauseMap) (C : CNFClause) (p : Nat × Bool)
    (groups : List (Nat × List Nat)) : Decidable (GroupsAccept F C p groups) :=
  inferInstanceAs (Decidable (∀ e ∈ F.entries, _ → _))

/-- **Verdict on an LRAT addition step.** An addition step is rejected, accepted by its positive
hints, or accepted by its groups of hints on a pivot literal. -/
inductive Verdict
  /-- The step is rejected. -/
  | rejected
  /-- The positive hints reach a conflict. -/
  | byHints
  /-- The groups of hints are accepted on the pivot `p`. -/
  | byGroups (p : Nat × Bool)
  deriving DecidableEq

/-- **Checking an LRAT addition step.** Let $F$ be an indexed formula and $C$ a new clause, given
with a list of positive hints and a list of groups, each an identifier with its own hints (the
proof format writes the identifier of a group with a minus sign). Follow the positive hints from
$C$. If they reach a conflict, accept the step by its positive hints. If they are rejected, reject
the step. Otherwise they end with a list $C'$ that extends $C$ at its end. Reject the step if $C$ is
empty; if not, take as pivot $p$ the first literal of $C$, which is also the first literal of
$C'$, and accept the step on $p$ exactly when the check of the groups succeeds for $C'$ and $p$.

Source: L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann and P. Schneider-Kamp,
*Efficient certified RAT verification*, CADE 2017, LNCS 10395, Springer (Section 4, algorithm
check_RAT) (not read; unverified). -/
def checkAddition (F : ClauseMap) (C : CNFClause) (hints : List Nat)
    (groups : List (Nat × List Nat)) : Verdict :=
  match followHints F hints C with
  | .conflict => .byHints
  | .reject => .rejected
  | .extended C' =>
    match C with
    | [] => .rejected
    | p :: _ => if GroupsAccept F C' p groups then .byGroups p else .rejected

/-- **LRAT proof step.** A step either deletes a list of clause identifiers, or adds a clause under
an identifier, with a list of positive hints and a list of groups of hints. -/
inductive Step
  /-- Delete the clauses with these identifiers. -/
  | delete (ids : List Nat)
  /-- Add the clause `C` under the identifier `j`. -/
  | add (j : Nat) (C : CNFClause) (hints : List Nat) (groups : List (Nat × List Nat))

/-- **Applying an LRAT proof step.** A deletion step turns an indexed formula $F$ into $F$ without
the listed identifiers; an identifier that $F$ does not use has no effect. An addition step of a
clause $C$ under an identifier $j$ has no result if the check of the step rejects it, and otherwise
stores $C$ under $j$, in place of the clause stored there before, if there was one. -/
def applyStep (F : ClauseMap) : Step → Option ClauseMap
  | .delete ids => some (ids.foldl (fun G i ↦ G.erase i) F)
  | .add j C hints groups =>
    if checkAddition F C hints groups = .rejected then none else some (F.insert j C)

/-- **Adding a clause under a new identifier.** If the indexed formula $F$ does not use the
identifier $j$, then storing the clause $C$ under $j$ gives a formula whose clauses are $C$ followed
by the clauses of $F$. -/
theorem clauses_insert_of_notMem {F : ClauseMap} {j : Nat} {C : CNFClause} (hj : j ∉ F) :
    clauses (F.insert j C) = C :: clauses F := by
  rw [clauses, AList.entries_insert_of_notMem hj, List.map_cons, clauses]

private theorem mem_clauses_of_lookup {F : ClauseMap} {i : Nat} {D : CNFClause}
    (h : F.lookup i = some D) : D ∈ clauses F :=
  List.mem_map.mpr ⟨⟨i, D⟩, AList.mem_lookup_iff.mp h, rfl⟩

private theorem isRUP_of_complementary_pair {F : CNF} {C : CNFClause} {l : Nat × Bool}
    (hl : l ∈ C) (hl' : (l.1, !l.2) ∈ C) : F.IsRUP C := by
  refine .step _ l (List.mem_append_right _ (List.mem_map.mpr ⟨_, hl', by simp⟩))
    (.empty _ (mem_restrict_iff.mpr ⟨[(l.1, !l.2)],
      List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩), ?_, by simp⟩))
  obtain ⟨x, b⟩ := l
  cases b <;> simp

private theorem isRUP_of_subset {F : CNF} {C D : CNFClause} (hD : D ∈ F) (hsub : D ⊆ C) :
    F.IsRUP C := by
  cases D with
  | nil => exact .empty _ (List.mem_append_left _ (List.mem_map.mpr ⟨[], hD, rfl⟩))
  | cons l D =>
    have hl : l ∈ C := hsub List.mem_cons_self
    exact isRUP_cons_of_complementary_clause (p := (l.1, !l.2)) hD (by simp)
      (fun m hm _ ↦ hsub hm)
      (isRUP_of_complementary_pair (l := l) (List.mem_cons_of_mem _ hl) List.mem_cons_self)

-- A tested clause may carry the literals `E` of a clause of the formula along with `C`.
private theorem isRUP_of_followHints {F : ClauseMap} {hints : List Nat} {C : CNFClause} :
    (followHints F hints C = .conflict → (clauses F).IsRUP C) ∧
      ∀ C' E, followHints F hints C = .extended C' → (clauses F).IsRUP (C' ++ E) →
        (clauses F).IsRUP (C ++ E) := by
  induction hints generalizing C with
  | nil =>
    refine ⟨by simp [followHints], fun C' E h hR ↦ ?_⟩
    obtain rfl := HintResult.extended.inj h
    exact hR
  | cons i hints ih =>
    unfold followHints
    split
    · simp
    · rename_i D hlook
      have hD := mem_clauses_of_lookup hlook
      split
      · rename_i hnil
        refine ⟨fun _ ↦ isRUP_of_subset hD fun l hl ↦ ?_, by simp⟩
        by_contra hlC
        exact List.not_mem_nil (hnil ▸ (by simp [hl, hlC] : l ∈ (D.filter (· ∉ C)).dedup))
      · rename_i m hm
        have hmem (l : Nat × Bool) : l ∈ D ∧ l ∉ C ↔ l = m := by
          simpa using congrArg (l ∈ ·) hm
        have hforced (E : CNFClause) (h : (clauses F).IsRUP ((C ++ [(m.1, !m.2)]) ++ E)) :
            (clauses F).IsRUP (C ++ E) := by
          refine isRUP_cons_of_complementary_clause (p := (m.1, !m.2)) hD
            (by simpa using ((hmem m).mpr rfl).1) (fun l hl hne ↦ ?_) (isRUP_mono h ?_)
          · by_contra hlE
            exact hne (by simpa using (hmem l).mp ⟨hl, fun h ↦ hlE (List.mem_append_left _ h)⟩)
          · intro l hl
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
            tauto
        refine ⟨fun h ↦ ?_, fun C' E h hR ↦ hforced E (ih.2 C' E h hR)⟩
        simpa using hforced [] (by simpa using ih.1 h)
      · simp

private theorem isRAT_of_checkAddition {F : ClauseMap} {C : CNFClause} {hints : List Nat}
    {groups : List (Nat × List Nat)} {p : Nat × Bool}
    (h : checkAddition F C hints groups = .byGroups p) :
    C.head? = some p ∧ (clauses F).IsRAT C p := by
  unfold checkAddition at h
  split at h
  · simp at h
  · simp at h
  · rename_i C' hC'
    split at h
    · simp at h
    · rename_i q C
      split at h
      · rename_i hgroups
        obtain rfl : q = p := by simpa using h
        refine ⟨rfl, isRAT_iff_checker.mpr ⟨List.mem_cons_self, fun D hD hq ↦ ?_⟩⟩
        obtain ⟨⟨i, D⟩, he, rfl⟩ := List.mem_map.mp hD
        apply isRUP_of_followHints.2 C' _ hC'
        rcases hgroups _ he hq with ⟨l, hl, hvar, hbar⟩ | ⟨g, _, _, hg⟩
        · refine isRUP_of_complementary_pair (l := l) (List.mem_append_right _ ?_)
            (List.mem_append_left _ hbar)
          exact List.mem_filter.mpr ⟨hl, decide_eq_true fun he ↦ hvar (by rw [he])⟩
        · exact isRUP_of_followHints.1 hg
      · simp at h

private theorem satisfies_of_isRUP {F : CNF} {C : CNFClause} (h : F.IsRUP C) {v : Nat → Bool}
    (hv : F.Satisfies v) : C.Satisfies v := by
  by_contra hC
  refine upConflict_unsat h ⟨v, fun D hD ↦ ?_⟩
  rcases List.mem_append.mp hD with hD | hD
  · obtain ⟨D, hDF, rfl⟩ := List.mem_map.mp hD
    obtain ⟨l, hl, hvl⟩ := hv D hDF
    exact ⟨l, List.mem_dedup.mpr hl, hvl⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hD
    exact ⟨_, List.mem_singleton_self _, Bool.eq_not_of_ne fun hvl ↦ hC ⟨l, hl, hvl⟩⟩

-- A model of `F` that falsifies `C` becomes a model of both once the pivot is made true.
private theorem cnfSat_cons_of_isRAT {F : CNF} {C : CNFClause} {p : Nat × Bool}
    (h : F.IsRAT C p) (hF : CNFSat F) : CNFSat (C :: F) := by
  rw [cnfSat_iff_exists_satisfies] at hF ⊢
  obtain ⟨v, hv⟩ := hF
  by_cases hC : C.Satisfies v
  · exact ⟨v, satisfies_cons.mpr ⟨hC, hv⟩⟩
  obtain ⟨hp, hres⟩ := isRAT_iff_checker.mp h
  refine ⟨Function.update v p.1 p.2, satisfies_cons.mpr
    ⟨⟨p, hp, Function.update_self ..⟩, fun D hD ↦ ?_⟩⟩
  have keep (l : Nat × Bool) (hl : l ∈ D) (hvl : v l.1 = l.2) (hne : l ≠ (p.1, !p.2)) :
      D.Satisfies (Function.update v p.1 p.2) := by
    refine ⟨l, hl, ?_⟩
    by_cases hx : l.1 = p.1
    · have : l.2 = p.2 := by
        by_contra hb
        exact hne (Prod.ext hx (Bool.eq_not_of_ne hb))
      simp [CNFLiteral.Satisfies, hx, this]
    · simpa [CNFLiteral.Satisfies, Function.update_of_ne hx] using hvl
  by_cases hbar : (p.1, !p.2) ∈ D
  · obtain ⟨l, hl, hvl⟩ := satisfies_of_isRUP (hres D hD hbar) hv
    rcases List.mem_append.mp hl with hl | hl
    · exact (hC ⟨l, hl, hvl⟩).elim
    · obtain ⟨hl, hne⟩ := List.mem_filter.mp hl
      exact keep l hl hvl (by simpa using hne)
  · obtain ⟨l, hl, hvl⟩ := hv D hD
    exact keep l hl hvl fun he ↦ hbar (he ▸ hl)

private theorem cnfSat_of_subset {F G : CNF} (hsub : G ⊆ F) (hF : CNFSat F) : CNFSat G :=
  hF.imp fun _ hv C hC ↦ hv C (hsub hC)

private theorem clauses_foldl_erase_subset (ids : List Nat) (F : ClauseMap) :
    clauses (ids.foldl (fun G i ↦ G.erase i) F) ⊆ clauses F := by
  induction ids generalizing F with
  | nil => exact List.Subset.refl _
  | cons i ids ih =>
    exact List.Subset.trans (ih _)
      (List.map_subset _ (List.kerase_sublist i F.entries).subset)

private theorem clauses_insert_subset (F : ClauseMap) (j : Nat) (C : CNFClause) :
    clauses (F.insert j C) ⊆ C :: clauses F := by
  rw [clauses, AList.entries_insert]
  exact List.cons_subset_cons _ (List.map_subset _ (List.kerase_sublist j F.entries).subset)

/-- **LRAT addition steps certify RUP and RAT clauses.** Let $F$ be an indexed CNF formula, a
finite map from natural-number identifiers to clauses.

* If a deletion step or an accepted addition step turns $F$ into $F'$, then $F'$ is satisfiable
  whenever $F$ is.
* If the check of an addition step for a clause $C$ accepts it by its positive hints, then $C$ is
  RUP with respect to $F$, every assignment that satisfies $F$ satisfies $C$, and $F \cup \{C\}$
  is logically equivalent to $F$.
* If the check of an addition step for a clause $C$ accepts it by its groups of hints on the pivot
  $p$, then $p$ is the first literal of $C$, $C$ is RAT on $p$ with respect to $F$, and
  $F \cup \{C\}$ is satisfiability-equivalent to $F$.
* In the previous case $F \cup \{C\}$ need not be logically equivalent to $F$: some indexed formula
  $F$ and some step accepted by its groups give a formula $F \cup \{C\}$ that is not.

Here $F \cup \{C\}$ is the list of clauses of $F$ with $C$ put in front. An accepted addition step
turns $F$ into this formula if its identifier is new, and otherwise replaces the clause stored
under that identifier.

Source: L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann and P. Schneider-Kamp,
*Efficient certified RAT verification*, CADE 2017, LNCS 10395, Springer (Sections 2 to 4)
(not read; unverified), and M. Järvisalo, M. J. H. Heule and A. Biere, *Inprocessing rules*,
IJCAR 2012, LNCS 7364, Springer (Proposition 1 and Figure 2) (not read; unverified). -/
theorem step_certifies :
    (∀ (F F' : ClauseMap) (s : Step), applyStep F s = some F' →
      CNFSat (clauses F) → CNFSat (clauses F')) ∧
    (∀ (F : ClauseMap) (C : CNFClause) (hints : List Nat) (groups : List (Nat × List Nat)),
      checkAddition F C hints groups = .byHints →
        (clauses F).IsRUP C ∧
        (∀ v : Nat → Bool, (clauses F).Satisfies v → C.Satisfies v) ∧
        LogicallyEquivalent (C :: clauses F) (clauses F)) ∧
    (∀ (F : ClauseMap) (C : CNFClause) (hints : List Nat) (groups : List (Nat × List Nat))
      (p : Nat × Bool), checkAddition F C hints groups = .byGroups p →
        C.head? = some p ∧ (clauses F).IsRAT C p ∧
        SatEquivalent (C :: clauses F) (clauses F)) ∧
    ∃ (F : ClauseMap) (C : CNFClause) (hints : List Nat) (groups : List (Nat × List Nat))
      (p : Nat × Bool), checkAddition F C hints groups = .byGroups p ∧
        ¬LogicallyEquivalent (C :: clauses F) (clauses F) := by
  have hrup {F : ClauseMap} {C : CNFClause} {hints : List Nat} {groups : List (Nat × List Nat)}
      (h : checkAddition F C hints groups = .byHints) : (clauses F).IsRUP C := by
    unfold checkAddition at h
    split at h
    · exact isRUP_of_followHints.1 ‹_›
    · simp at h
    · split at h
      · simp at h
      · split at h <;> simp at h
  refine ⟨fun F F' s h hF ↦ ?_, fun F C hints groups h ↦ ?_, fun F C hints groups p h ↦ ?_, ?_⟩
  · cases s with
    | delete ids =>
      obtain rfl := Option.some.inj h
      exact cnfSat_of_subset (clauses_foldl_erase_subset ids F) hF
    | add j C hints groups =>
      simp only [applyStep] at h
      split at h
      · simp at h
      · rename_i hacc
        obtain rfl := Option.some.inj h
        apply cnfSat_of_subset (clauses_insert_subset F j C)
        cases hver : checkAddition F C hints groups with
        | rejected => exact (hacc hver).elim
        | byHints =>
          rw [cnfSat_iff_exists_satisfies] at hF ⊢
          exact hF.imp fun v hv ↦ satisfies_cons.mpr ⟨satisfies_of_isRUP (hrup hver) hv, hv⟩
        | byGroups p => exact cnfSat_cons_of_isRAT (isRAT_of_checkAddition hver).2 hF
  · exact ⟨hrup h, fun _ hv ↦ satisfies_of_isRUP (hrup h) hv, fun _ ↦
      ⟨fun hv ↦ (satisfies_cons.mp hv).2,
        fun hv ↦ satisfies_cons.mpr ⟨satisfies_of_isRUP (hrup h) hv, hv⟩⟩⟩
  · obtain ⟨hhead, hrat⟩ := isRAT_of_checkAddition h
    exact ⟨hhead, hrat, cnfSat_of_subset (List.subset_cons_self _ _), cnfSat_cons_of_isRAT hrat⟩
  · refine ⟨∅, [(0, true)], [], [], (0, true), by decide, fun h ↦ ?_⟩
    have := (h fun _ ↦ false).mpr (satisfies_nil _)
    simp at this

end LRAT

end Cslib.Logic.LegacyPL.CNF
