/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Resolution
public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Basic

/-!
# Blocked clauses and blocked clause elimination

A clause `C` is blocked by a literal `p ∈ C` with respect to a set `F` of clauses when every
resolvent of `C` upon `p` with a clause of `F` containing the complement `p̄` is a tautology.
If an assignment satisfies every clause of `F` except `C`, making `p` true satisfies `C` as well
and keeps every other clause satisfied: a clause made false would contain `p̄`, and the
tautological resolvent supplies another of its literals that the assignment makes true. Being
blocked is preserved when clauses are removed, so a clause removed in one finite sequence of
removals that ends with no blocked clause is absent from the result of every other such finite
sequence: blocked clause elimination is confluent for finite terminal sequences.

Source: [M. Järvisalo, A. Biere and M. Heule, *Blocked clause elimination*
(Section 4: Definitions 1 and 2, Propositions 2, 3 and 4)][jarvisalo2010bce].
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.CNF.Blocked

/-- **Tautological clause.** A clause $C$ is a tautology if it contains both literals of some
variable $x$: $(x, \mathrm{true}) \in C$ and $(x, \mathrm{false}) \in C$.

Source: [M. Järvisalo, A. Biere and M. Heule, *Blocked clause elimination*
(Section 2)][jarvisalo2010bce]. -/
def IsTautology (C : CNFClause) : Prop :=
  ∃ x, (x, true) ∈ C ∧ (x, false) ∈ C

/-- **Resolvent upon a literal.** Let $p$ be a literal with complement $\bar p$, and let $C$ and
$D$ be clauses, given as lists of literals. Remove all copies of $p$ from $C$ and of $\bar p$ from
$D$, preserving order in each list. The resolvent of $C$ upon $p$ with $D$ concatenates filtered $C$
before filtered $D$ if $p$ is positive, and filtered $D$ before filtered $C$ otherwise.

Source: [M. Järvisalo, A. Biere and M. Heule, *Blocked clause elimination*
(Section 3 and Definition 1)][jarvisalo2010bce], for the resolvent as a set of literals; the list
order is a convention of this formalization. -/
def resolventOn (p : Nat × Bool) (C D : CNFClause) : CNFClause :=
  if p.2 then CNFClause.resolvent p.1 C D else CNFClause.resolvent p.1 D C

/-- **Blocked clause.** Let $F$ be a set of clauses. A clause $C$ is blocked by a literal $p \in C$
with respect to $F$ if, for every clause $D \in F$ containing the complement $\bar p$, the
resolvent of $C$ upon $p$ with $D$ is a tautology.

Source: [M. Järvisalo, A. Biere and M. Heule, *Blocked clause elimination*
(Section 4, Definition 1)][jarvisalo2010bce]. -/
def IsBlockedBy (F : Set CNFClause) (C : CNFClause) (p : Nat × Bool) : Prop :=
  p ∈ C ∧ ∀ D ∈ F, (p.1, !p.2) ∈ D → IsTautology (resolventOn p C D)

/-- **Blocked clause with respect to a set.** Let $F$ be a set of clauses. A clause $C$ is blocked
with respect to $F$ if some literal $p \in C$ blocks it, that is, every resolvent of $C$ upon $p$
with a clause of $F$ containing $\bar p$ is a tautology.

Source: [M. Järvisalo, A. Biere and M. Heule, *Blocked clause elimination*
(Section 4, Definitions 1 and 2)][jarvisalo2010bce]. -/
def IsBlocked (F : Set CNFClause) (C : CNFClause) : Prop :=
  ∃ p, IsBlockedBy F C p

/-- **Satisfiable set of clauses.** A set $F$ of clauses is satisfiable if one assignment
$v : \mathbb{N} \to \{\mathrm{true}, \mathrm{false}\}$ satisfies every clause of $F$, that is,
makes at least one literal of each clause true.

Source: defined here. -/
def Satisfiable (F : Set CNFClause) : Prop :=
  ∃ v : Nat → Bool, ∀ C ∈ F, C.Satisfies v

/-- **Step of blocked clause elimination.** For sets $F$ and $G$ of clauses, $G$ arises from $F$
by one step if $G = F \setminus \{C\}$ for a clause $C \in F$ blocked with respect to $F$.

Source: [M. Järvisalo, A. Biere and M. Heule, *Blocked clause elimination*
(Section 4)][jarvisalo2010bce]. -/
def EliminationStep (F G : Set CNFClause) : Prop :=
  ∃ C ∈ F, IsBlocked F C ∧ G = F \ {C}

/-- **Result of blocked clause elimination.** For sets $F$ and $G$ of clauses, $G$ is a result of
blocked clause elimination from $F$ if $G$ arises from $F$ by finitely many steps, possibly none,
each removing a clause blocked with respect to the current set, and no clause of $G$ is blocked
with respect to $G$.

Source: defined here, for the blocked clause elimination of [M. Järvisalo, A. Biere and
M. Heule, *Blocked clause elimination* (Section 4)][jarvisalo2010bce]. -/
def IsEliminationResult (F G : Set CNFClause) : Prop :=
  Relation.ReflTransGen EliminationStep F G ∧ ∀ C ∈ G, ¬ IsBlocked G C

private theorem mem_resolventOn {p l : Nat × Bool} {C D : CNFClause} :
    l ∈ resolventOn p C D ↔ (l ∈ C ∧ l ≠ p) ∨ (l ∈ D ∧ l ≠ (p.1, !p.2)) := by
  obtain ⟨x, b⟩ := p
  cases b <;> simp [resolventOn, CNFClause.mem_resolvent, or_comm]

private theorem IsBlocked.mono {F G : Set CNFClause} {C : CNFClause} (h : IsBlocked F C)
    (hGF : G ⊆ F) : IsBlocked G C := by
  obtain ⟨p, hp, hres⟩ := h
  exact ⟨p, hp, fun D hD => hres D (hGF hD)⟩

private theorem satisfiable_of_diff {F : Set CNFClause} {C : CNFClause} (hC : IsBlocked F C)
    (h : Satisfiable (F \ {C})) : Satisfiable F := by
  classical
  obtain ⟨v, hv⟩ := h
  by_cases hvC : C.Satisfies v
  · refine ⟨v, fun D hD => ?_⟩
    by_cases hDC : D = C
    · exact hDC ▸ hvC
    · exact hv D ⟨hD, hDC⟩
  obtain ⟨p, hpC, hres⟩ := hC
  let v' := Function.update v p.1 p.2
  have hv'p : v' p.1 = p.2 := Function.update_self _ _ _
  have hv'l : ∀ l : Nat × Bool, l.1 ≠ p.1 → v' l.1 = v l.1 := fun l hl =>
    Function.update_of_ne hl _ _
  refine ⟨v', fun D hD => ?_⟩
  by_cases hDC : D = C
  · subst hDC
    exact ⟨p, hpC, hv'p⟩
  obtain ⟨l, hlD, hl⟩ := hv D ⟨hD, hDC⟩
  by_cases hl1 : l.1 = p.1
  · by_cases hl2 : l.2 = p.2
    · exact ⟨l, hlD, CNFLiteral.satisfies_def.mpr (by rw [hl1, hv'p, hl2])⟩
    · -- `D` contains `p̄`; the tautological resolvent gives a literal of `D` true under `v'`.
      have hlp : l = (p.1, !p.2) := by
        obtain ⟨x, b⟩ := l
        obtain ⟨y, c⟩ := p
        simp only at hl1 hl2
        subst hl1
        cases b <;> cases c <;> simp_all
      obtain ⟨x, hxt, hxf⟩ := hres D hD (hlp ▸ hlD)
      -- One of `(x, true)` and `(x, false)` is true under `v`; it is not a literal of `C`.
      have hCfalse : ∀ m ∈ C, v m.1 ≠ m.2 := fun m hm hvm => hvC ⟨m, hm, hvm⟩
      obtain ⟨t, ht, hvt⟩ : ∃ t ∈ resolventOn p C D, v t.1 = t.2 := by
        cases hvx : v x
        · exact ⟨(x, false), hxf, hvx⟩
        · exact ⟨(x, true), hxt, hvx⟩
      rcases mem_resolventOn.mp ht with ⟨htC, -⟩ | ⟨htD, htne⟩
      · exact absurd hvt (hCfalse t htC)
      · by_cases ht1 : t.1 = p.1
        · have htp : t = p := by
            obtain ⟨y, b⟩ := t
            obtain ⟨z, c⟩ := p
            simp only at ht1
            subst ht1
            cases b <;> cases c <;> simp_all
          exact ⟨t, htD, CNFLiteral.satisfies_def.mpr (by rw [htp, hv'p])⟩
        · exact ⟨t, htD, CNFLiteral.satisfies_def.mpr (by rw [hv'l t ht1, hvt])⟩
  · refine ⟨l, hlD, CNFLiteral.satisfies_def.mpr ?_⟩
    rw [hv'l l hl1, CNFLiteral.satisfies_def.mp hl]

private theorem subset_of_reflTransGen {F G : Set CNFClause}
    (h : Relation.ReflTransGen EliminationStep F G) : G ⊆ F := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    obtain ⟨C, -, -, rfl⟩ := hstep
    exact Set.sdiff_subset.trans ih

private theorem subset_of_noBlocked {F G R : Set CNFClause}
    (h : Relation.ReflTransGen EliminationStep F G) (hRF : R ⊆ F)
    (hR : ∀ C ∈ R, ¬ IsBlocked R C) : R ⊆ G := by
  induction h with
  | refl => exact hRF
  | tail _ hstep ih =>
    obtain ⟨C, -, hC, rfl⟩ := hstep
    intro D hD
    refine ⟨ih hD, fun hDC => ?_⟩
    rw [Set.mem_singleton_iff.mp hDC] at hD
    exact hR C hD (hC.mono ih)

/-- **Blocked clause elimination.** Let $F$ be a set of clauses, and call a clause blocked with
respect to $F$ if some literal blocks it with respect to $F$.

1. Removing a blocked clause from $F$ preserves satisfiability.
2. If $C \in F$ is blocked with respect to $F$, then every other clause of $F$ blocked with
   respect to $F$ is blocked with respect to $F \setminus \{C\}$.
3. Consequently blocked clause elimination is confluent: if each of two sets of clauses arises
   from $F$ by finitely many removals of a clause blocked with respect to the current set, and no
   clause of either set is blocked with respect to that set, then the two sets are equal.

Source: [M. Järvisalo, A. Biere and M. Heule, *Blocked clause elimination*
(Section 4, Propositions 2, 3 and 4)][jarvisalo2010bce]. The source states these results for
finite CNF formulas; item 3 for arbitrary sets of clauses, with finitely many removals, is the
generalization proved here. -/
theorem blockedClauseElimination :
    (∀ (F : Set CNFClause) (C : CNFClause), C ∈ F → IsBlocked F C →
      (Satisfiable F ↔ Satisfiable (F \ {C}))) ∧
    (∀ (F : Set CNFClause) (C D : CNFClause), C ∈ F → IsBlocked F C → D ∈ F → D ≠ C →
      IsBlocked F D → IsBlocked (F \ {C}) D) ∧
    ∀ F G G' : Set CNFClause, IsEliminationResult F G → IsEliminationResult F G' → G = G' := by
  refine ⟨fun F C _ hC => ⟨fun ⟨v, hv⟩ => ⟨v, fun D hD => hv D hD.1⟩,
      satisfiable_of_diff hC⟩,
    fun F C D _ _ _ _ hD => hD.mono Set.sdiff_subset,
    fun F G G' ⟨hG, hGb⟩ ⟨hG', hG'b⟩ => Set.Subset.antisymm ?_ ?_⟩
  · exact subset_of_noBlocked hG' (subset_of_reflTransGen hG) hGb
  · exact subset_of_noBlocked hG (subset_of_reflTransGen hG') hG'b

end Cslib.Logic.LegacyPL.CNF.Blocked
