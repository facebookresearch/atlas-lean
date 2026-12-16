/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Resolution

/-!
# Size and width of resolution proofs

Proof objects for resolution with the weakening rule, in the two forms of Ben-Sasson and
Wigderson (*Short proofs are narrow — resolution made simple*, J. ACM 48 (2001), 149-169,
Section 2.1): tree-like derivations (`ResolutionTree`) and general derivations given as a
sequence of lines (`IsResolutionDerivation`), together with their size (number of lines) and
width (largest number of distinct literals in a line). Both are sound
(`ResolutionTree.not_cnfSat`, `not_cnfSat_of_isResolutionRefutation`). The size-width relations
of Ben-Sasson and Wigderson are proved in
`CSLibExt.Logics.Propositional.CNF.BenSassonWigderson` and
`CSLibExt.Logics.Propositional.CNF.BenSassonWigdersonGeneral`; the width facts both proofs
share are stated here: `WithinWidth` and its rules, `derivationWidth_le_iff`, and the
flattening of a tree into a derivation, `ResolutionTree.exists_derivation_width_le`.

Clauses are lists of literals, so the width of a clause counts its distinct literals.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL

namespace CNFClause

/-- **Width of a clause.** The number of distinct literals of the clause (Ben-Sasson and
Wigderson, J. ACM 48 (2001), Section 2.3). -/
def width (C : CNFClause) : ℕ := C.toFinset.card

/-- A subclause has at most the width of a clause that contains it. -/
theorem width_le_of_subset {C D : CNFClause} (h : C ⊆ D) :
    C.width ≤ D.width :=
  Finset.card_le_card (fun _ hl ↦ List.mem_toFinset.mpr (h (List.mem_toFinset.mp hl)))

/-- Adjoining one literal raises the width of a clause by at most one. -/
theorem width_cons_le (l : (ℕ × Bool)) (C : CNFClause) :
    CNFClause.width (l :: C) ≤ C.width + 1 := by
  simpa only [CNFClause.width, List.toFinset_cons] using Finset.card_insert_le l C.toFinset

/-- If a clause does not contain the literal `(x, b)`, each of its literals survives the
restriction by `(x, b)` or is the complementary literal `(x, !b)`. -/
theorem mem_restrict_or_complement {x : ℕ} {b : Bool} {C : CNFClause}
    (hb : (x, b) ∉ C) {l : (ℕ × Bool)} (hl : l ∈ C) :
    l ∈ C.restrict (x, b) ∨ l = (x, !b) := by
  by_cases hx : l.1 = x
  · obtain ⟨y, c⟩ := l
    change y = x at hx
    subst y
    cases b <;> cases c <;> simp_all
  · exact Or.inl (CNFClause.mem_restrict.mpr ⟨hl, hx⟩)

end CNFClause

namespace CNF

/-- **Width of a CNF formula.** The largest width of one of its clauses, `0` for the empty
formula (Ben-Sasson and Wigderson, J. ACM 48 (2001), Section 2.3). -/
def maxClauseWidth (φ : CNF) : ℕ := (φ.map CNFClause.width).foldr max 0

/-- **Tree-like resolution derivation.** A tree-like derivation of the clause `C` from the
clauses of `φ`: a leaf is a clause of `φ`, an inner node applies the resolution rule (from
`E ∨ x` and `F ∨ ¬x` derive `E ∨ F`) or the weakening rule (from `E` derive any clause
containing all literals of `E`). Clauses of `φ` may be used at several leaves (Ben-Sasson and
Wigderson, J. ACM 48 (2001), Section 2.1). -/
inductive ResolutionTree (φ : CNF) : CNFClause → Type
  /-- A clause of the formula. -/
  | ax {C : CNFClause} : C ∈ φ → ResolutionTree φ C
  /-- Resolve a clause containing `(x, true)` with one containing `(x, false)`. -/
  | resolve {C D : CNFClause} (x : ℕ) : ResolutionTree φ C → ResolutionTree φ D →
      (x, true) ∈ C → (x, false) ∈ D → ResolutionTree φ (CNFClause.resolvent x C D)
  /-- Weaken a clause to one containing all of its literals. -/
  | weaken {C D : CNFClause} : ResolutionTree φ C → (∀ l ∈ C, l ∈ D) → ResolutionTree φ D

namespace ResolutionTree

variable {φ : CNF}

/-- **Size of a tree-like derivation.** The number of lines (nodes) of the tree. -/
def proofSize : {C : CNFClause} → ResolutionTree φ C → ℕ
  | _, ax _ => 1
  | _, resolve _ t u _ _ => t.proofSize + u.proofSize + 1
  | _, weaken t _ => t.proofSize + 1

/-- **Width of a tree-like derivation.** The largest width of a line of the tree. -/
def proofWidth : {C : CNFClause} → ResolutionTree φ C → ℕ
  | C, ax _ => C.width
  | _, @resolve _ C D x t u _ _ =>
    max (CNFClause.resolvent x C D).width (max t.proofWidth u.proofWidth)
  | C, weaken t _ => max C.width t.proofWidth

/-- **Soundness of tree-like resolution.** Every clause with a tree-like derivation from `φ`
holds under every assignment satisfying `φ`. -/
theorem satisfies {C : CNFClause} (t : ResolutionTree φ C) {assignment : Nat → Bool}
    (hφ : φ.Satisfies assignment) : C.Satisfies assignment := by
  induction t with
  | ax hC => exact hφ _ hC
  | resolve x _ _ _ _ ihC ihD => exact CNFClause.satisfies_resolvent ihC ihD
  | weaken _ hsub ih =>
    obtain ⟨l, hl, hsat⟩ := ih
    exact ⟨l, hsub l hl, hsat⟩

/-- **A tree-like refutation proves unsatisfiability.** A formula with a tree-like derivation of
the empty clause is unsatisfiable. -/
theorem not_cnfSat (t : ResolutionTree φ []) : ¬ CNFSat φ := by
  rw [cnfSat_iff_exists_satisfies]
  rintro ⟨assignment, hφ⟩
  simpa using t.satisfies hφ

end ResolutionTree

/-- **One step of a resolution derivation.** The clause `C` may follow the lines `earlier`
in a resolution derivation from `φ`: it is a clause of `φ`, the resolvent on some variable of
two earlier lines, or a weakening of an earlier line. -/
def IsResolutionStep (φ : CNF) (earlier : List CNFClause) (C : CNFClause) : Prop :=
  C ∈ φ ∨
    (∃ x : ℕ, ∃ D ∈ earlier, ∃ E ∈ earlier,
      (x, true) ∈ D ∧ (x, false) ∈ E ∧ C = CNFClause.resolvent x D E) ∨
    (∃ D ∈ earlier, ∀ l ∈ D, l ∈ C)

/-- **Resolution derivation.** A list `π` of clauses is a resolution derivation from `φ` when
every line is a clause of `φ` or follows from earlier lines by the resolution rule or the
weakening rule (Ben-Sasson and Wigderson, J. ACM 48 (2001), Section 2.1). Its size is the
length of `π`. -/
def IsResolutionDerivation (φ : CNF) (π : List CNFClause) : Prop :=
  ∀ i (h : i < π.length), IsResolutionStep φ (π.take i) π[i]

/-- **Resolution refutation.** A resolution derivation from `φ` whose last line is the empty
clause. -/
def IsResolutionRefutation (φ : CNF) (π : List CNFClause) : Prop :=
  IsResolutionDerivation φ π ∧ π.getLast? = some []

/-- **Width of a derivation.** The largest width of one of its lines. -/
def derivationWidth (π : List CNFClause) : ℕ := (π.map CNFClause.width).foldr max 0

/-- **Soundness of resolution derivations.** Every line of a resolution derivation from `φ`
holds under every assignment satisfying `φ`. -/
theorem IsResolutionDerivation.satisfies_of_mem {φ : CNF} {π : List CNFClause}
    (h : IsResolutionDerivation φ π) {assignment : Nat → Bool} (hφ : φ.Satisfies assignment) :
    ∀ C ∈ π, C.Satisfies assignment := by
  have key : ∀ i (hi : i < π.length), π[i].Satisfies assignment := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hearlier : ∀ D ∈ π.take i, D.Satisfies assignment := by
        intro D hD
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hD
        rw [List.length_take] at hj
        rw [List.getElem_take]
        exact ih j (lt_of_lt_of_le hj (min_le_left _ _)) _
      rcases h i hi with hax | ⟨x, D, hD, E, hE, hx, hx', heq⟩ | ⟨D, hD, hsub⟩
      · exact hφ _ hax
      · rw [heq]; exact CNFClause.satisfies_resolvent (hearlier D hD) (hearlier E hE)
      · obtain ⟨l, hl, hsat⟩ := hearlier D hD
        exact ⟨l, hsub l hl, hsat⟩
  intro C hC
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
  exact key i hi

/-- **A refutation proves unsatisfiability.** A formula with a resolution refutation is
unsatisfiable. -/
theorem not_cnfSat_of_isResolutionRefutation {φ : CNF} {π : List CNFClause}
    (h : IsResolutionRefutation φ π) : ¬ CNFSat φ := by
  rw [cnfSat_iff_exists_satisfies]
  rintro ⟨assignment, hφ⟩
  have hmem : [] ∈ π := List.mem_of_getLast? h.2
  simpa using h.1.satisfies_of_mem hφ [] hmem

/-- A derivation has width at most `w` exactly when each of its clauses does. -/
theorem derivationWidth_le_iff {π : List CNFClause} {w : ℕ} :
    derivationWidth π ≤ w ↔ ∀ C ∈ π, C.width ≤ w := by
  induction π with
  | nil => simp [derivationWidth]
  | cons C π ih =>
    change max C.width (derivationWidth π) ≤ w ↔ _
    simp [max_le_iff, ih]

/-- `WithinWidth φ w C`: the clause `C` has a resolution tree from `φ` of width at most `w`. -/
abbrev WithinWidth (φ : CNF) (w : ℕ) (C : CNFClause) : Prop :=
  ∃ t : ResolutionTree φ C, t.proofWidth ≤ w

/-- A clause of `φ` has a tree of width at most `w` once `w` bounds the clauses of `φ`. -/
theorem WithinWidth.ax {φ : CNF} {w : ℕ} {C : CNFClause}
    (hC : C ∈ φ) (hw : φ.maxClauseWidth ≤ w) : WithinWidth φ w C :=
  ⟨.ax hC, derivationWidth_le_iff.mp hw C hC⟩

/-- Weakening a clause with a tree of width at most `w` to a clause of width at most `w` keeps
the bound. -/
theorem WithinWidth.weaken {φ : CNF} {w : ℕ} {C D : CNFClause}
    (h : WithinWidth φ w C) (hsub : C ⊆ D) (hD : D.width ≤ w) : WithinWidth φ w D := by
  obtain ⟨t, ht⟩ := h
  exact ⟨.weaken t hsub, max_le hD ht⟩

/-- Resolving two clauses with trees of width at most `w` gives a tree of width at most `w`
when the resolvent has width at most `w`. -/
theorem WithinWidth.resolve {φ : CNF} {w x : ℕ} {C D : CNFClause}
    (hC : WithinWidth φ w C) (hD : WithinWidth φ w D)
    (hxC : (x, true) ∈ C) (hxD : (x, false) ∈ D)
    (hw : (CNFClause.resolvent x C D).width ≤ w) :
    WithinWidth φ w (CNFClause.resolvent x C D) := by
  obtain ⟨t, ht⟩ := hC
  obtain ⟨u, hu⟩ := hD
  exact ⟨.resolve x t u hxC hxD, max_le hw (max_le ht hu)⟩

/-- A resolution step from some earlier clauses is a step from any list containing them. -/
theorem IsResolutionStep.mono {φ : CNF} {π π' : List CNFClause} {C : CNFClause}
    (h : IsResolutionStep φ π C) (hsub : π ⊆ π') : IsResolutionStep φ π' C := by
  rcases h with h | ⟨x, D, hD, E, hE, hxD, hxE, rfl⟩ | ⟨D, hD, hsubD⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨x, D, hsub hD, E, hsub hE, hxD, hxE, rfl⟩)
  · exact Or.inr (Or.inr ⟨D, hsub hD, hsubD⟩)

/-- The concatenation of two derivations from `φ` is a derivation from `φ`. -/
theorem IsResolutionDerivation.append {φ : CNF} {π ρ : List CNFClause}
    (hπ : IsResolutionDerivation φ π) (hρ : IsResolutionDerivation φ ρ) :
    IsResolutionDerivation φ (π ++ ρ) := by
  intro i hi
  by_cases h : i < π.length
  · simpa only [List.getElem_append_left h, List.take_append_of_le_length h.le] using hπ i h
  · have hle : π.length ≤ i := Nat.le_of_not_lt h
    have hi' : i - π.length < ρ.length := by simp only [List.length_append] at hi; omega
    rw [List.getElem_append_right hle, List.take_append]
    exact (hρ _ hi').mono (List.subset_append_right _ _)

/-- A derivation followed by one resolution step from its clauses is a derivation. -/
theorem IsResolutionDerivation.snoc {φ : CNF} {π : List CNFClause} {C : CNFClause}
    (hπ : IsResolutionDerivation φ π) (hC : IsResolutionStep φ π C) :
    IsResolutionDerivation φ (π ++ [C]) := by
  intro i hi
  by_cases h : i < π.length
  · simpa only [List.getElem_append_left h, List.take_append_of_le_length h.le] using hπ i h
  · have heq : i = π.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    simpa only [List.take_append_of_le_length le_rfl, List.take_length,
      List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] using hC

/-- A resolution tree flattens into a derivation that ends with the root clause and whose width
is at most the width of the tree. -/
theorem ResolutionTree.exists_derivation_width_le {φ : CNF} {C : CNFClause}
    (t : ResolutionTree φ C) :
    ∃ π, IsResolutionDerivation φ π ∧ π.getLast? = some C ∧
      derivationWidth π ≤ t.proofWidth := by
  induction t with
  | @ax C hC =>
    refine ⟨[C], ?_, rfl, ?_⟩
    · exact IsResolutionDerivation.snoc (π := []) (by simp [IsResolutionDerivation]) (Or.inl hC)
    · simp [derivationWidth, ResolutionTree.proofWidth]
  | @weaken C D t hsub ih =>
    obtain ⟨π, hπ, hlast, hw⟩ := ih
    refine ⟨π ++ [D], hπ.snoc (Or.inr (Or.inr ⟨C, List.mem_of_getLast? hlast, hsub⟩)),
      List.getLast?_concat, ?_⟩
    simp only [derivationWidth_le_iff, List.forall_mem_append, List.forall_mem_singleton,
      ResolutionTree.proofWidth]
    exact ⟨fun E hE ↦ (derivationWidth_le_iff.mp hw E hE).trans (le_max_right _ _),
      le_max_left _ _⟩
  | @resolve C D x t u hxC hxD ihC ihD =>
    obtain ⟨π, hπ, hlastπ, hwπ⟩ := ihC
    obtain ⟨ρ, hρ, hlastρ, hwρ⟩ := ihD
    have hstep : IsResolutionStep φ (π ++ ρ) (CNFClause.resolvent x C D) :=
      Or.inr (Or.inl ⟨x, C, List.mem_append_left _ (List.mem_of_getLast? hlastπ),
        D, List.mem_append_right _ (List.mem_of_getLast? hlastρ), hxC, hxD, rfl⟩)
    refine ⟨(π ++ ρ) ++ [_], (hπ.append hρ).snoc hstep,
      List.getLast?_concat, ?_⟩
    simp only [derivationWidth_le_iff, List.forall_mem_append, List.forall_mem_singleton,
      ResolutionTree.proofWidth]
    exact ⟨⟨fun E hE ↦ le_max_of_le_right (le_max_of_le_left (derivationWidth_le_iff.mp hwπ E hE)),
      fun E hE ↦ le_max_of_le_right (le_max_of_le_right (derivationWidth_le_iff.mp hwρ E hE))⟩,
      le_max_left _ _⟩

end CNF

end Cslib.Logic.LegacyPL
