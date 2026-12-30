/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.BlockedClauses
public import CSLibExt.AutomatedReasoning.Certificates.RupRat
public import CSLibExt.Logics.Propositional.CNF.ResolutionSize
public import Std.Sat.CNF.Literal

/-!
# Short resolution derivations for RUP clauses

A counted unit-propagation conflict yields a resolution tree for a subclause of
the non-tautological target. Only the internal resolution nodes count toward
the bound. The final subsumption uses literal membership, allowing duplicates.
-/

@[expose] public section

open Cslib.Logic.LegacyPL

namespace Cslib.Algorithms.SAT.UnitPropagation

/-- A unit-propagation conflict after exactly the indicated number of unit
restrictions. Finding the empty clause costs no additional step. -/
inductive UPConflictIn : CNF → ℕ → Prop where
  /-- A conflict is already present. -/
  | empty {F : CNF} (h : [] ∈ F) : UPConflictIn F 0
  /-- Propagate one unit and continue with the restricted formula. -/
  | step {F : CNF} {l : Nat × Bool} {n : ℕ} (hu : [l] ∈ F)
      (h : UPConflictIn (F.restrict l) n) : UPConflictIn F (n + 1)

/-- A unit-propagation conflict is exactly a counted conflict of some length. -/
theorem upConflict_iff_exists_upConflictIn {F : CNF} :
    UPConflict F ↔ ∃ n, UPConflictIn F n := by
  constructor
  · intro h
    induction h with
    | empty _ he => exact ⟨0, .empty he⟩
    | step _ _ hu _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .step hu hn⟩
  · rintro ⟨n, h⟩
    induction h with
    | empty he => exact .empty _ he
    | step hu _ ih => exact .step _ _ hu ih

end Cslib.Algorithms.SAT.UnitPropagation

namespace Cslib.Logic.LegacyPL.CNF

open Cslib.Algorithms.SAT.UnitPropagation
open Std.Sat.Literal (negate)

variable {F H : CNF} {C D : CNFClause} {n : ℕ}

/-- The number of resolution inferences in a tree. Axiom leaves cost zero. -/
def TreeDerivation.resolutionSteps {D : CNFClause} : TreeDerivation F D → ℕ
  | .ax _ => 0
  | .resolve _ left right _ _ => left.resolutionSteps + right.resolutionSteps + 1

/-- The total number of nodes, including all input leaves, is twice the
number of resolution inferences plus one. -/
theorem TreeDerivation.size_eq_twice_resolutionSteps_add_one (t : TreeDerivation F D) :
    t.size = 2 * t.resolutionSteps + 1 := by
  induction t with
  | ax => rfl
  | resolve _ _ _ _ _ ih₁ ih₂ =>
    simp only [TreeDerivation.size, resolutionSteps]
    omega

/-- Reverse unit propagation in exactly `n` steps. As in `IsRUP`, remove
duplicates within each input clause before adding one complementary unit
for each literal occurrence of the proposed clause. -/
def IsRUPIn (F : CNF) (C : CNFClause) (n : ℕ) : Prop :=
  UPConflictIn (F.map List.dedup ++ C.map fun l => [negate l]) n

/-- Forgetting the count gives exactly `IsRUP`, by `isRUP_iff_upConflict`
and `upConflict_iff_exists_upConflictIn`. -/
theorem isRUP_iff_exists_isRUPIn : F.IsRUP C ↔ ∃ n, F.IsRUPIn C n := by
  rw [isRUP_iff_upConflict, upConflict_iff_exists_upConflictIn]
  rfl

-- Each remaining clause either covers an original axiom together with C,
-- or contains a literal assumed by negating C.
private def Covers (F H : CNF) (C : CNFClause) : Prop :=
  ∀ D ∈ H, (∃ E ∈ F, E ⊆ D ++ C) ∨ ∃ l ∈ D, negate l ∈ C

private theorem Covers.restrict {l : Nat × Bool} (cover : Covers F H C) (hl : l ∉ C) :
    Covers F (H.restrict l) (negate l :: C) := by
  intro B hB
  obtain ⟨A, hA, hna, rfl⟩ := mem_restrict_iff.mp hB
  have keep (p) (hp : p ∈ A) : p ∈ A.restrict l ∨ p = negate l := by
    by_cases he : p.1 = l.1
    · refine Or.inr (Prod.ext he (Bool.eq_not_of_ne fun hb => ?_))
      exact hna (Prod.ext he hb ▸ hp)
    · exact Or.inl (CNFClause.mem_restrict.mpr ⟨hp, he⟩)
  rcases cover A hA with ⟨E, hE, sub⟩ | ⟨p, hp, hc⟩
  · refine Or.inl ⟨E, hE, ?_⟩
    intro p hp
    simp only [List.mem_append, List.mem_cons]
    rcases List.mem_append.mp (sub hp) with ha | hc
    · exact (keep p ha).imp_right Or.inl
    · exact Or.inr (Or.inr hc)
  · rcases keep p hp with h | rfl
    · exact Or.inr ⟨p, h, List.mem_cons_of_mem _ hc⟩
    · exact (hl (by simpa [negate] using hc)).elim

-- When the recursive proof needs the new literal, the axiom responsible
-- for the propagated unit supplies the other parent of the last resolution.
private theorem discharge {l : Nat × Bool} (t : TreeDerivation F D)
    (hs : D ⊆ negate l :: C) (hu : (∃ E ∈ F, E ⊆ l :: C) ∨ negate l ∈ C) :
    ∃ B, ∃ d : TreeDerivation F B, d.resolutionSteps ≤ t.resolutionSteps + 1 ∧ B ⊆ C := by
  have rest (p) (hp : p ∈ D) (hne : p ≠ negate l) : p ∈ C :=
    (List.mem_cons.mp (hs hp)).resolve_left hne
  by_cases hd : negate l ∈ D
  · rcases hu with ⟨E, hE, sub⟩ | hc
    · have other (p) (hp : p ∈ E) (hne : p ≠ l) : p ∈ C :=
        (List.mem_cons.mp (sub hp)).resolve_left hne
      by_cases he : l ∈ E
      · obtain ⟨x, b⟩ := l
        cases b
        · refine ⟨_, .resolve x t (.ax hE) hd he, le_rfl, ?_⟩
          intro p hp
          rcases CNFClause.mem_resolvent.mp hp with h | h
          · exact rest p h.1 h.2
          · exact other p h.1 h.2
        · refine ⟨_, .resolve x (.ax hE) t he hd, by simp [TreeDerivation.resolutionSteps], ?_⟩
          intro p hp
          rcases CNFClause.mem_resolvent.mp hp with h | h
          · exact other p h.1 h.2
          · exact rest p h.1 h.2
      · exact ⟨E, .ax hE, Nat.zero_le _, fun p hp => other p hp (fun eq => he (eq ▸ hp))⟩
    · refine ⟨D, t, Nat.le_succ _, ?_⟩
      intro p hp
      exact (List.mem_cons.mp (hs hp)).elim (fun eq => eq.symm ▸ hc) id
  · exact ⟨D, t, Nat.le_succ _, fun p hp => rest p hp (fun eq => hd (eq ▸ hp))⟩

private theorem not_tautology_cons {l : Nat × Bool} (hc : ¬ Blocked.IsTautology C)
    (hl : l ∉ C) : ¬ Blocked.IsTautology (negate l :: C) := by
  rintro ⟨x, hx, hy⟩
  have hpair : (x, true) ∈ C → (x, false) ∈ C → False := fun a b => hc ⟨x, a, b⟩
  obtain ⟨p, b⟩ := l
  cases b
  · have h : (x = p ∨ (x, true) ∈ C) ∧ (x, false) ∈ C := by
      simpa [negate] using And.intro hx hy
    rcases h with ⟨rfl | ha, hb⟩
    · exact hl hb
    · exact hpair ha hb
  · have h : (x, true) ∈ C ∧ (x = p ∨ (x, false) ∈ C) := by
      simpa [negate] using And.intro hx hy
    rcases h with ⟨ha, rfl | hb⟩
    · exact hl ha
    · exact hpair ha hb

private theorem short_of_conflict (h : UPConflictIn H n) (hc : ¬ Blocked.IsTautology C)
    (cover : Covers F H C) :
    ∃ D, ∃ t : TreeDerivation F D, t.resolutionSteps ≤ n ∧ D ⊆ C := by
  induction h generalizing C with
  | empty he =>
    obtain ⟨D, hD, sub⟩ : ∃ D ∈ F, D ⊆ C := by simpa using cover [] he
    exact ⟨D, .ax hD, le_rfl, sub⟩
  | @step H l n hu _ ih =>
    have unit : (∃ E ∈ F, E ⊆ l :: C) ∨ negate l ∈ C := by simpa using cover [l] hu
    by_cases hl : l ∈ C
    · rcases unit with ⟨E, hE, sub⟩ | hneg
      · refine ⟨E, .ax hE, Nat.zero_le _, ?_⟩
        intro p hp
        exact (List.mem_cons.mp (sub hp)).elim (fun eq => eq.symm ▸ hl) id
      · obtain ⟨x, _ | _⟩ := l
        · exact (hc ⟨x, hneg, hl⟩).elim
        · exact (hc ⟨x, hl, hneg⟩).elim
    obtain ⟨D, t, ht, sub⟩ := ih (not_tautology_cons hc hl) (cover.restrict hl)
    obtain ⟨B, d, hd, hb⟩ := discharge t sub unit
    exact ⟨B, d, hd.trans (Nat.succ_le_succ ht), hb⟩

/-- If a non-tautological clause `C` is RUP in `F` via `n` propagations,
some clause `D` subsuming `C` has a resolution tree from `F` with at most
`n` resolution inferences. The inclusion `D ⊆ C` allows one final
subsumed-clause addition. Neither this addition nor axiom leaves count
toward the resolution bound.

Source: B. Kiesl, A. Rebola-Pardo, M. J. H. Heule and A. Biere, "Simulating strong practical
proof systems with extended resolution", *Journal of Automated Reasoning* 64:1247–1267, 2020,
<https://cca.informatik.uni-freiburg.de/papers/KieslRebolaPardoHeuleBiere-JAR20.pdf>,
Section 4.3: Algorithm 1, Lemma 1 (the clause $C_1$ subsumes $C$) and Theorem 2.
(not read; unverified) -/
theorem IsRUPIn.exists_short_resolution (h : F.IsRUPIn C n) (hc : ¬ Blocked.IsTautology C) :
    ∃ D, ∃ t : TreeDerivation F D,
      t.resolutionSteps ≤ n ∧ F.ResolutionDerivable D ∧ D ⊆ C := by
  have cover : Covers F (F.map List.dedup ++ C.map fun l => [negate l]) C := by
    intro D hD
    rcases List.mem_append.mp hD with hd | hu
    · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hd
      exact Or.inl ⟨E, hE, fun _ hp => List.mem_append_left _ (List.mem_dedup.mpr hp)⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
      exact Or.inr ⟨negate l, List.mem_singleton_self _, by simpa [negate] using hl⟩
  obtain ⟨D, t, ht, sub⟩ := short_of_conflict h hc cover
  exact ⟨D, t, ht, t.toDerivable, sub⟩

end Cslib.Logic.LegacyPL.CNF
