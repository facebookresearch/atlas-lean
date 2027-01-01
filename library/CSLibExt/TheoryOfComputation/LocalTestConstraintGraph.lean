/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.LocalTest
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Local tests as constraint graphs

`LocalTestConstraintGraphWanted.Labelling`, `LocalTestConstraintGraphWanted.edgeEndpoints`,
`LocalTestConstraintGraphWanted.edgeSatisfied`,
`LocalTestConstraintGraphWanted.violationFraction`, `LocalTestConstraintGraphWanted.unsat`,
and `LocalTestConstraintGraphWanted.maxAcceptance` describe the labellings, edge constraints,
endpoints, and objectives of the constraint graph of a local test.

## Main results

`LocalTestConstraintGraphWanted.local_test_constraint_graph_wanted` proves the satisfiability
criterion, the per-labelling and minimum violation bounds, and attainment of both extrema.
The private helpers `LocalTestConstraintGraphWanted.acceptance_eq_card`,
`LocalTestConstraintGraphWanted.acceptance_eq_one_iff`,
`LocalTestConstraintGraphWanted.rejecting_card_le`, and
`LocalTestConstraintGraphWanted.labelling_bound` express uniform acceptance by counting seeds,
characterize acceptance one, inject rejecting seeds into violated edges, and normalize that count.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009.

Source: I. Dinur, “The PCP Theorem by Gap Amplification”, *Journal of the ACM* 54(3), 2007.
-/

@[expose] public section

namespace LocalTestConstraintGraphWanted

open LocalTestWanted

abbrev Labelling (P Γ R Q : Type*) := (P → Γ) × (R → Q → Γ)

def edgeEndpoints {P Γ R Q : Type*} (T : LocalTest P Γ R Q)
    (e : R × Q) : (P ⊕ R) × (P ⊕ R) :=
  (Sum.inr e.1, Sum.inl (T.query e))

def edgeSatisfied {P Γ R Q : Type*} (T : LocalTest P Γ R Q)
    (σ : Labelling P Γ R Q) (e : R × Q) : Prop :=
  T.decision e.1 (σ.2 e.1) = true ∧ σ.2 e.1 e.2 = σ.1 (T.query e)

noncomputable def violationFraction {P Γ R Q : Type*} [Fintype R] [Fintype Q]
    (T : LocalTest P Γ R Q) (σ : Labelling P Γ R Q) : ℝ := by
  classical
  exact ((Finset.univ.filter fun e : R × Q => ¬ edgeSatisfied T σ e).card : ℝ) /
    Fintype.card (R × Q)

noncomputable def unsat {P Γ R Q : Type*} [Fintype R] [Fintype Q]
    (T : LocalTest P Γ R Q) : ℝ :=
  sInf (Set.range (violationFraction T))

noncomputable def maxAcceptance {P Γ R Q : Type*} [Fintype R] [Nonempty R]
    (T : LocalTest P Γ R Q) : ℝ :=
  sSup (Set.range T.acceptanceProb)

open scoped Classical in
private theorem acceptance_eq_card {P Γ R Q : Type*} [Fintype R] [Nonempty R]
    (T : LocalTest P Γ R Q) (π : P → Γ) :
    T.acceptanceProb π =
      ((Finset.univ.filter (T.passes π)).card : ℝ) / Fintype.card R := by
  classical
  let : MeasurableSpace R := ⊤
  rw [LocalTest.acceptanceProb, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div]
  simp

private theorem acceptance_eq_one_iff {P Γ R Q : Type*} [Fintype R] [Nonempty R]
    (T : LocalTest P Γ R Q) (π : P → Γ) :
    T.acceptanceProb π = 1 ↔ ∀ r, T.passes π r := by
  classical
  rw [acceptance_eq_card, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := R)))]
  have hcard : ((Finset.univ.filter (T.passes π)).card : ℝ) = Fintype.card R ↔
      (Finset.univ.filter (T.passes π)).card = (Finset.univ : Finset R).card := by
    simp
  rw [hcard, Finset.card_filter_eq_iff]
  simp

open scoped Classical in
private theorem rejecting_card_le {P Γ R Q : Type*} [Fintype R] [Fintype Q]
    [Nonempty Q] (T : LocalTest P Γ R Q) (σ : Labelling P Γ R Q) :
    (Finset.univ.filter fun r => ¬ T.passes σ.1 r).card ≤
      (Finset.univ.filter fun e : R × Q => ¬ edgeSatisfied T σ e).card := by
  classical
  have hex : ∀ r, ¬ T.passes σ.1 r → ∃ i, ¬ edgeSatisfied T σ (r, i) := by
    intro r hr
    by_contra h
    have hall : ∀ i, edgeSatisfied T σ (r, i) := by simpa using h
    have heq : σ.2 r = fun i => σ.1 (T.query (r, i)) :=
      funext fun i => (hall i).2
    exact hr (by simpa [LocalTest.passes, ← heq] using (hall (Classical.ofNonempty)).1)
  let f : R → R × Q := fun r =>
    (r, if h : ¬ T.passes σ.1 r then Classical.choose (hex r h) else Classical.ofNonempty)
  apply Finset.card_le_card_of_injOn f
  · intro r hr
    have hr' : ¬ T.passes σ.1 r := (Finset.mem_filter.mp hr).2
    simpa [f, hr'] using Classical.choose_spec (hex r hr')
  · intro _ _ _ _ h
    exact congrArg Prod.fst h

private theorem labelling_bound {P Γ R Q : Type*} [Fintype R] [Nonempty R]
    [Fintype Q] [Nonempty Q] (T : LocalTest P Γ R Q) (σ : Labelling P Γ R Q) :
    (1 - T.acceptanceProb σ.1) / (Fintype.card Q : ℝ) ≤ violationFraction T σ := by
  classical
  have hcount := rejecting_card_le T σ
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset R)) (T.passes σ.1)
  have hpartition' : ((Finset.univ.filter (T.passes σ.1)).card : ℝ) +
      (Finset.univ.filter fun r => ¬ T.passes σ.1 r).card = Fintype.card R := by
    exact_mod_cast hpartition
  have hcount' : ((Finset.univ.filter fun r => ¬ T.passes σ.1 r).card : ℝ) ≤
      (Finset.univ.filter fun e : R × Q => ¬ edgeSatisfied T σ e).card := by
    exact_mod_cast hcount
  rw [acceptance_eq_card, violationFraction, Fintype.card_prod, Nat.cast_mul]
  have hr : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hq : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  rw [← div_self hr.ne', ← sub_div, div_div]
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos hr hq).le

/-- **Local tests as constraint graphs.** Let `T` have finite proof positions `P`, a finite
nonempty alphabet `Γ`, and finite nonempty seed and query spaces `R` and `Q`. Its constraint
graph has vertices `P ⊕ R`: positions carry labels in `Γ`, and seeds carry claimed tuples in
`Q → Γ`. Its edges are indexed by `R × Q`, with `edgeEndpoints T (r, i)` joining seed `r` to
position `T.query (r, i)`. Repeated queries remain distinct edges. The edge is satisfied exactly
when `T.decision r` accepts the claimed tuple and its `i`-th entry equals the position label.

The graph is satisfiable if and only if some proof has uniform acceptance probability one.
Every labelling `σ` violates at least `(1 - T.acceptanceProb σ.1) / |Q|` of the edges, where
`σ.1` is the proof on the position vertices and the fraction counts all `|R| * |Q|` edges.
Consequently, `unsat T ≥ (1 - maxAcceptance T) / |Q|`. Here `unsat T` is the infimum of the
violation fractions and `maxAcceptance T` the supremum of the proof acceptance probabilities;
finiteness and the nonempty alphabet make these an attained minimum and maximum.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009.

Source: I. Dinur, “The PCP Theorem by Gap Amplification”, *Journal of the ACM* 54(3), 2007. -/
public theorem local_test_constraint_graph_wanted
    {P Γ R Q : Type*} [Fintype P] [Fintype Γ] [Nonempty Γ]
    [Fintype R] [Nonempty R] [Fintype Q] [Nonempty Q] (T : LocalTest P Γ R Q) :
    ((∃ σ : Labelling P Γ R Q, ∀ e : R × Q, edgeSatisfied T σ e) ↔
      ∃ π : P → Γ, T.acceptanceProb π = 1) ∧
    (∀ σ : Labelling P Γ R Q,
      (1 - T.acceptanceProb σ.1) / (Fintype.card Q : ℝ) ≤ violationFraction T σ) ∧
    (1 - maxAcceptance T) / (Fintype.card Q : ℝ) ≤ unsat T ∧
    IsGreatest (Set.range T.acceptanceProb) (maxAcceptance T) ∧
    IsLeast (Set.range (violationFraction T)) (unsat T)
    := by
  classical
  have hmax : IsGreatest (Set.range T.acceptanceProb) (maxAcceptance T) :=
    (Set.range_nonempty T.acceptanceProb).isGreatest_csSup (Set.finite_range _)
  have hmin : IsLeast (Set.range (violationFraction T)) (unsat T) :=
    (Set.range_nonempty (violationFraction T)).isLeast_csInf (Set.finite_range _)
  refine ⟨?_, labelling_bound T, ?_, hmax, hmin⟩
  · constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ.1, (acceptance_eq_one_iff T σ.1).2 ?_⟩
      intro r
      have heq : σ.2 r = fun i => σ.1 (T.query (r, i)) :=
        funext fun i => (hσ (r, i)).2
      simpa [LocalTest.passes, ← heq] using (hσ (r, Classical.ofNonempty)).1
    · rintro ⟨π, hπ⟩
      refine ⟨⟨π, fun r i => π (T.query (r, i))⟩, ?_⟩
      intro e
      exact ⟨(acceptance_eq_one_iff T π).1 hπ e.1, rfl⟩
  · obtain ⟨σ, hσ⟩ := hmin.1
    rw [← hσ]
    exact (div_le_div_of_nonneg_right
      (sub_le_sub_left (hmax.2 (Set.mem_range_self σ.1)) 1) (Nat.cast_nonneg _)).trans
      (labelling_bound T σ)

end LocalTestConstraintGraphWanted
