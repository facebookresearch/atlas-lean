/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Limit
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Tests

/-! # Passing from marked quotient systems to two-variable laws -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)

private def testWord (k : ℕ) (tail : Bool) : FreeGroup (Fin 2) :=
  marker (.of 0) (.of 1) k (if tail then .of 1 else 1)

private theorem eval_test {G : Type} [Group G] (x y : G) (k : ℕ) (t : Bool) :
    pairMap x y (testWord k t) = marker x y k (if t then y else 1) := by
  cases t <;> simp only [testWord, map_marker, pairMap_first, pairMap_second, map_one,
    Bool.false_eq_true, ↓reduceIte]

private def triple : Tests where
  left := testWord 4 true
  right := testWord 8 true
  aux := testWord 2 false
  left_one G _ t := by rw [eval_test, marker_of_commute (Commute.one_left t)]; rfl
  right_one G _ t := by rw [eval_test, marker_of_commute (Commute.one_left t)]; rfl
  aux_comm G _ x y hc := by rw [eval_test, marker_of_commute hc]; rfl

private def labels (p q r k : ℕ) : ℕ := if k = 2 then r else if k = 4 then p else q

open scoped commutatorElement

private theorem eval_tail {G : Type} [Group G] (a b : G) (k : ℕ) :
    pairMap a b (testWord k true) = marker a b k b := by
  rw [eval_test, ite_eq_left rfl]

private theorem eval_empty {G : Type} [Group G] (a b : G) (k : ℕ) :
    pairMap a b (testWord k false) = marker a b k 1 := by
  rw [eval_test, ite_eq_right Bool.false_ne_true]

private theorem coloured_iff {G : Type} [Group G] {p q r : ℕ} (a b : G) :
    triple.Coloured p q r a b ↔ (marker a b 4 b) ^ p = 1 ∧ (marker a b 8 b) ^ q = 1 ∧
      (marker a b 2 1) ^ r = 1 ∧ ¬ Commute (marker a b 2 1) ⁅a, b⁆ := by
  rw [Tests.Coloured, show triple.left = testWord 4 true from rfl,
    show triple.right = testWord 8 true from rfl, show triple.aux = testWord 2 false from rfl,
    eval_tail, eval_tail, eval_empty]

private theorem limit_coloured {p q r : ℕ} (D : Tower (labels p q r))
    (a b : FreeGroup (Fin 2) ⧸ D.killed) (h : ¬ Commute a b) : triple.Coloured p q r a b := by
  apply (coloured_iff a b).mpr
  obtain ⟨h₁, _⟩ := D.marker_spec a b b 4 h (by decide) (by decide) (Or.inr rfl)
  obtain ⟨h₂, _⟩ := D.marker_spec a b b 8 h (by decide) (by decide) (Or.inr rfl)
  obtain ⟨h₃, hn⟩ := D.marker_spec a b 1 2 h (by decide) (by decide) (Or.inl rfl)
  exact ⟨h₁, h₂, h₃, hn⟩

/-- Existence of a marked tower for every labelling by sufficiently large primes. -/
@[expose] public def Supply : Prop :=
  ∃ B : ℕ, ∀ μ : ℕ → ℕ, (∀ i, (μ i).Prime ∧ B < μ i) → Nonempty (Tower μ)

private theorem tests_of_supply (h : Supply) : ∃ p q : ℕ, p.Coprime q ∧ triple.Models p q := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (p+1)
  refine ⟨p, q, (Nat.coprime_primes hpp hqp).mpr (by omega), ?_⟩
  intro N
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (max B N + 1)
  obtain ⟨D⟩ := hB (labels p q r) (by
    intro i
    unfold labels
    split
    · exact ⟨hrp, by omega⟩
    · split
      · exact ⟨hpp, by omega⟩
      · exact ⟨hqp, by omega⟩)
  exact ⟨r, hrp, by omega, FreeGroup (Fin 2) ⧸ D.killed, inferInstance, limit_coloured D,
    D.nonabelian⟩

/-- A uniform supply of labelled towers gives a nonabelian variety with abelian periodic members. -/
public theorem laws_of_supply (h : Supply) :
    ∃ W : Set (FreeGroup ℕ), (∃ (G : Type) (_ : Group G),
      SatisfiesLaws W G ∧ ∃ x y : G, x * y ≠ y * x) ∧
      ∀ (H : Type) [Group H], IsMulTorsion H → SatisfiesLaws W H → ∀ x y : H, x * y = y * x := by
  obtain ⟨p, q, hc, hm⟩ := tests_of_supply h
  exact exists_laws_of_coloured hc hm

/-- A nonempty family of valid marked groups with advances from every member gives a tower. -/
public theorem tower_of_step {μ : ℕ → ℕ} {I : Type*} (start : I) (P : I → Marked)
    (valid : ∀ i, Valid (P i).G μ) (step : ∀ i, ∃ j, Nonempty (Advance (P i) (P j))) :
    Nonempty (Tower μ) := by
  classical
  choose f hf using step
  let seq : ℕ → I := Nat.rec start (fun _ i => f i)
  exact ⟨⟨fun n => P (seq n), fun n => Classical.choice (hf (seq n)), fun n => valid (seq n)⟩⟩

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
