/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The spread lemma

An independent random subset contains a member of a bounded-size family with probability
at least `9 / 10` when the family supports a spread probability mass function and the
inclusion probability exceeds a suitable logarithmic threshold.

We use Theorem 1.2 of Elchanan Mossel, Jonathan Niles-Weed, Nike Sun, and Ilias Zadik,
*A second moment proof of the spread lemma* (arXiv:2209.11347v2). The private finite-sum
proof is copied from the formalization accompanying that paper.

* `PMF.IsSpread` bounds the probability that a sampled set contains each fixed subset.
* `Finset.spread_containment` gives the containment probability for `ProbabilityTheory.setBernoulli`.
-/

open scoped BigOperators
open Finset
open MeasureTheory ProbabilityTheory unitInterval

public section

namespace PMF

/-- A probability mass function on finite subsets is `R`-spread if the probability
of containing any fixed `S` is at most `(1 / R) ^ S.card`. The spread lemma uses this
condition for `R > 1`. At `R = 0` the formula uses Lean's convention `1 / 0 = 0`. -/
@[expose]
def IsSpread {X : Type*} (π : PMF (Finset X)) (R : ℝ) : Prop :=
  ∀ S : Finset X, (π.toOuterMeasure {A | S ⊆ A}).toReal ≤ (1 / R) ^ S.card

/-- An `R`-spread distribution bounds the probability of containing a fixed subset. -/
theorem IsSpread.toReal_toOuterMeasure_le {X : Type*} {π : PMF (Finset X)} {R : ℝ}
    (h : π.IsSpread R) (S : Finset X) :
    (π.toOuterMeasure {A | S ⊆ A}).toReal ≤ (1 / R) ^ S.card :=
  h S

/-- A PMF on the subsets of a finite universe is spread exactly when all its finite
containment sums satisfy the spread bound. -/
theorem isSpread_iff_sum {X : Type*} [Fintype X] [DecidableEq X]
    (π : PMF (Finset X)) (R : ℝ) :
    π.IsSpread R ↔ ∀ S : Finset X, (∑ A, if S ⊆ A then (π A).toReal else 0) ≤ (1 / R) ^ S.card := by
  have h (S : Finset X) :
      (π.toOuterMeasure {A | S ⊆ A}).toReal = ∑ A, if S ⊆ A then (π A).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro A _
      simp [Set.indicator_apply, apply_ite ENNReal.toReal]
    · intro A _
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs
      · exact π.apply_ne_top A
      · exact ENNReal.zero_ne_top
  simp only [IsSpread, h]

end PMF

namespace SpreadProof

/-- The mass of `V` under the independent `p`-biased subset law on a finite universe. -/
private noncomputable def bernoulliWeight {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (V : Finset X) : ℝ :=
  p ^ V.card * (1 - p) ^ (Finset.univ \ V).card

/--
A nonnegative, normalized distribution on finite subsets satisfying the paper's full
`R`-spread condition.
-/
private def IsSpreadProbability {X : Type*} [Fintype X] [DecidableEq X]
    (π : Finset X → ℝ) (R : ℝ) : Prop :=
  (∀ A, 0 ≤ π A) ∧ (∑ A, π A = 1) ∧
    ∀ S : Finset X, (∑ A, if S ⊆ A then π A else 0) ≤ (1 / R) ^ S.card

private noncomputable def wt {X : Type*} [DecidableEq X] (p : ℝ) (U V : Finset X) : ℝ :=
  p ^ V.card * (1 - p) ^ (U \ V).card

private noncomputable def avg {X : Type*} [DecidableEq X] (p : ℝ) (U : Finset X) (f : Finset X → ℝ) : ℝ :=
  ∑ V ∈ U.powerset, wt p U V * f V

private lemma wt_nonneg {X : Type*} [DecidableEq X] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (U V : Finset X) :
    0 ≤ wt p U V := by
  unfold wt
  positivity

private lemma avg_mono {X : Type*} [DecidableEq X] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (U : Finset X)
    {f g : Finset X → ℝ} (h : ∀ V, V ⊆ U → f V ≤ g V) :
    avg p U f ≤ avg p U g := by
  exact sum_le_sum fun V hV => mul_le_mul_of_nonneg_left (h V (mem_powerset.mp hV))
    (wt_nonneg hp hp' U V)

private lemma avg_congr {X : Type*} [DecidableEq X] (p : ℝ) (U : Finset X) {f g : Finset X → ℝ}
    (h : ∀ V, V ⊆ U → f V = g V) : avg p U f = avg p U g := by
  exact sum_congr rfl fun V hV => congrArg (wt p U V * ·) (h V (mem_powerset.mp hV))

private lemma avg_add {X : Type*} [DecidableEq X] (p : ℝ) (U : Finset X) (f g : Finset X → ℝ) :
    avg p U (fun V => f V + g V) = avg p U f + avg p U g := by
  simp [avg, mul_add, sum_add_distrib]

private lemma avg_mul {X : Type*} [DecidableEq X] (p c : ℝ) (U : Finset X) (f : Finset X → ℝ) :
    avg p U (fun V => c * f V) = c * avg p U f := by
  simp [avg, mul_left_comm, mul_sum]

private lemma avg_empty {X : Type*} [DecidableEq X] (p : ℝ) (f : Finset X → ℝ) : avg p ∅ f = f ∅ := by
  simp [avg, wt]

private lemma wt_insert_left {X : Type*} [DecidableEq X] (p : ℝ) {U V : Finset X} {x : X} (hx : x ∉ U)
    (hV : V ⊆ U) : wt p (insert x U) V = (1 - p) * wt p U V := by
  have hxV : x ∉ V := fun h => hx (hV h)
  rw [wt, insert_sdiff_of_notMem _ hxV, card_insert_of_notMem]
  · simp only [wt, pow_succ]
    ring
  · simp [hx]

private lemma wt_insert_both {X : Type*} [DecidableEq X] (p : ℝ) {U V : Finset X} {x : X} (hx : x ∉ U)
    (hV : V ⊆ U) : wt p (insert x U) (insert x V) = p * wt p U V := by
  have hxV : x ∉ V := fun h => hx (hV h)
  have hs : insert x U \ insert x V = U \ V := by
    ext y
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact False.elim (hn (Or.inl h))
      · exact ⟨h, fun hh => hn (Or.inr hh)⟩
    · rintro ⟨h, hn⟩
      exact ⟨Or.inr h, fun hh => hh.elim (fun e => hx (e ▸ h)) hn⟩
  simp only [wt, card_insert_of_notMem hxV, hs, pow_succ]
  ring

private lemma avg_insert {X : Type*} [DecidableEq X] (p : ℝ) {U : Finset X} {x : X} (hx : x ∉ U)
    (f : Finset X → ℝ) :
    avg p (insert x U) f = (1 - p) * avg p U f +
      p * avg p U (fun V => f (insert x V)) := by
  unfold avg
  rw [sum_powerset_insert hx, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro V hV
    rw [wt_insert_left p hx (mem_powerset.mp hV)]
    ring
  · apply sum_congr rfl
    intro V hV
    rw [wt_insert_both p hx (mem_powerset.mp hV)]
    ring

private lemma avg_one {X : Type*} [DecidableEq X] (p : ℝ) (U : Finset X) : avg p U (fun _ => 1) = 1 := by
  induction U using Finset.induction with
  | empty => simp [avg_empty]
  | @insert x U hx ih => rw [avg_insert p hx, ih]; ring

private lemma avg_const {X : Type*} [DecidableEq X] (p c : ℝ) (U : Finset X) : avg p U (fun _ => c) = c := by
  simpa using (avg_mul p c U (fun _ => 1)).trans (by rw [avg_one, mul_one])

private lemma avg_union {X : Type*} [DecidableEq X] (p q : ℝ) (U : Finset X) (f : Finset X → ℝ) :
    avg p U (fun V => avg q U (fun W => f (V ∪ W))) =
      avg (p + q - p * q) U f := by
  induction U using Finset.induction generalizing f with
  | empty => simp [avg_empty]
  | @insert x U hx ih =>
    rw [avg_insert p hx]
    simp_rw [avg_insert q hx]
    simp_rw [union_insert, insert_union, insert_idem]
    simp_rw [avg_add, avg_mul]
    rw [ih f, ih (fun V => f (insert x V))]
    rw [avg_insert (p + q - p * q) hx]
    ring

private lemma avg_plant {X : Type*} [DecidableEq X] (p : ℝ) (hp : p ≠ 0) (U A : Finset X) (hA : A ⊆ U)
    (f : Finset X → ℝ) :
    avg p U (fun V => f (A ∪ V)) =
      avg p U (fun Y => if A ⊆ Y then f Y / p ^ A.card else 0) := by
  induction U using Finset.induction generalizing A f with
  | empty =>
    have : A = ∅ := subset_empty.mp hA
    subst A
    simp [avg_empty]
  | @insert x U hx ih =>
    by_cases hxA : x ∈ A
    · have hAU : A.erase x ⊆ U := by
        intro y hy
        have h := hA (mem_of_mem_erase hy)
        rcases mem_insert.mp h with e | h
        · exact False.elim ((mem_erase.mp hy).1 e)
        · exact h
      have hax : x ∉ A.erase x := notMem_erase x A
      have he : insert x (A.erase x) = A := insert_erase hxA
      rw [← he, avg_insert p hx, avg_insert p hx]
      simp only [insert_union, union_insert, insert_idem]
      have hz : avg p U (fun Y =>
          if insert x (A.erase x) ⊆ Y then f Y / p ^ (insert x (A.erase x)).card else 0) = 0 := by
        calc
          _ = avg p U (fun _ => 0) := avg_congr _ _ fun Y hY => by
            rw [ite_eq_right]
            exact fun h => hx (hY (h (mem_insert_self _ _)))
          _ = 0 := avg_const _ _ _
      rw [hz, mul_zero, zero_add]
      have ht : avg p U (fun Y =>
          if insert x (A.erase x) ⊆ insert x Y then
            f (insert x Y) / p ^ (insert x (A.erase x)).card else 0) =
          (1 / p) * avg p U (fun Y =>
            if A.erase x ⊆ Y then f (insert x Y) / p ^ (A.erase x).card else 0) := by
        rw [← avg_mul]
        apply avg_congr
        intro Y hY
        have hy : x ∉ Y := fun h => hx (hY h)
        simp only [insert_subset_insert_iff hax, card_insert_of_notMem hax, pow_succ]
        split_ifs
        · field_simp [hp]
        · ring
      rw [ht, ← ih _ hAU (fun Y => f (insert x Y))]
      field_simp
      ring
    · have hAU : A ⊆ U := by
        intro y hy
        rcases mem_insert.mp (hA hy) with e | h
        · exact False.elim (hxA (e ▸ hy))
        · exact h
      rw [avg_insert p hx, avg_insert p hx]
      simp only [union_insert]
      rw [ih _ hAU f, ih _ hAU (fun Y => f (insert x Y))]
      congr 1
      congr 1
      apply avg_congr
      intro Y hY
      simp only [subset_insert_iff_of_notMem hxA]

private lemma avg_subset {X : Type*} [DecidableEq X] (p : ℝ) (hp : p ≠ 0) (U S : Finset X) (hS : S ⊆ U) :
    avg p U (fun V => if S ⊆ V then (1 : ℝ) else 0) = p ^ S.card := by
  have h := avg_plant p hp U S hS (fun _ => 1)
  rw [avg_const] at h
  have he : avg p U (fun Y => if S ⊆ Y then 1 / p ^ S.card else 0) =
      (1 / p ^ S.card) * avg p U (fun Y => if S ⊆ Y then 1 else 0) := by
    rw [← avg_mul]
    apply avg_congr
    intro Y hY
    split_ifs <;> ring
  rw [he] at h
  field_simp at h
  nlinarith

private lemma avg_mono_parameter {X : Type*} [DecidableEq X] {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hpq : p ≤ q) (hq : q ≤ 1) (U : Finset X) (f : Finset X → ℝ)
    (hf : ∀ V W, V ⊆ W → W ⊆ U → f V ≤ f W) : avg p U f ≤ avg q U f := by
  by_cases h : p = 1
  · have : q = p := le_antisymm (by simpa [h] using hq) hpq
    subst q
    rfl
  have hpos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp' h)
  let r := (q - p) / (1 - p)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hpq) hpos.le
  have hr' : r ≤ 1 := by
    apply (div_le_one hpos).mpr
    linarith
  have he : p + r - p * r = q := by
    dsimp [r]
    field_simp
    ring
  rw [← he, ← avg_union]
  apply avg_mono hp hp'
  intro V hV
  calc
    f V = avg r U (fun _ => f V) := (avg_const _ _ _).symm
    _ ≤ avg r U (fun W => f (V ∪ W)) := avg_mono hr hr' _ fun W hW =>
      hf V (V ∪ W) subset_union_left (union_subset hV hW)

private lemma avg_univ {X : Type*} [DecidableEq X] [Fintype X] (p : ℝ) (f : Finset X → ℝ) :
    avg p univ f = ∑ V, bernoulliWeight p V * f V := by
  simp [avg, wt, bernoulliWeight, powerset_univ]

private noncomputable def expect {X : Type*} [Fintype X] (π : Finset X → ℝ) (f : Finset X → ℝ) : ℝ :=
  ∑ A, π A * f A

private lemma expect_nonneg {X : Type*} [Fintype X] {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A)
    {f : Finset X → ℝ} (hf : ∀ A, 0 ≤ f A) : 0 ≤ expect π f := by
  exact sum_nonneg fun A _ => mul_nonneg (hπ A) (hf A)

private lemma expect_mono {X : Type*} [Fintype X] {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A)
    {f g : Finset X → ℝ} (h : ∀ A, 0 < π A → f A ≤ g A) :
    expect π f ≤ expect π g := by
  apply sum_le_sum
  intro A hA
  rcases (hπ A).eq_or_lt with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h A hp) (hπ A)

private lemma expect_congr {X : Type*} [Fintype X] {π : Finset X → ℝ} {f g : Finset X → ℝ}
    (h : ∀ A, π A ≠ 0 → f A = g A) : expect π f = expect π g := by
  apply sum_congr rfl
  intro A hA
  by_cases hp : π A = 0
  · simp [hp]
  · rw [h A hp]

private lemma expect_add {X : Type*} [Fintype X] (π : Finset X → ℝ) (f g : Finset X → ℝ) :
    expect π (fun A => f A + g A) = expect π f + expect π g := by
  simp [expect, mul_add, sum_add_distrib]

private lemma expect_sub {X : Type*} [Fintype X] (π : Finset X → ℝ) (f g : Finset X → ℝ) :
    expect π (fun A => f A - g A) = expect π f - expect π g := by
  simp [expect, mul_sub, sum_sub_distrib]

private lemma expect_mul {X : Type*} [Fintype X] (π : Finset X → ℝ) (c : ℝ) (f : Finset X → ℝ) :
    expect π (fun A => c * f A) = c * expect π f := by
  simp [expect, mul_left_comm, mul_sum]

private lemma expect_const {X : Type*} [Fintype X] {π : Finset X → ℝ} (hπ : ∑ A, π A = 1) (c : ℝ) :
    expect π (fun _ => c) = c := by
  simp [expect, ← sum_mul, hπ]

private lemma expect_avg {X : Type*} [DecidableEq X] [Fintype X] (π : Finset X → ℝ) (p : ℝ)
    (f : Finset X → Finset X → ℝ) :
    expect π (fun A => avg p univ (f A)) =
      avg p univ (fun V => expect π (fun A => f A V)) := by
  simp only [expect, avg, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro V hV
  apply sum_congr rfl
  intro A hA
  ring

private noncomputable def fragChoice {X : Type*} [DecidableEq X] [Fintype X]
    (π : Finset X → ℝ) (A V : Finset X) : Finset X :=
  if h : ∃ B : Finset X, 0 < π B ∧ B ⊆ A ∪ V then
    Classical.choose (Finset.exists_min_image
      (univ.filter fun B : Finset X => 0 < π B ∧ B ⊆ A ∪ V)
      (fun B => (B \ V).card) (by simpa only [Finset.Nonempty, mem_filter,
        mem_univ, true_and] using h))
  else A

private lemma fragChoice_spec {X : Type*} [DecidableEq X] [Fintype X] (π : Finset X → ℝ) (A V : Finset X)
    (h : ∃ B : Finset X, 0 < π B ∧ B ⊆ A ∪ V) :
    0 < π (fragChoice π A V) ∧ fragChoice π A V ⊆ A ∪ V ∧
      ∀ B, 0 < π B → B ⊆ A ∪ V →
        (fragChoice π A V \ V).card ≤ (B \ V).card := by
  unfold fragChoice
  rw [dite_eq_left h]
  have hs := Classical.choose_spec (Finset.exists_min_image
      (univ.filter fun B : Finset X => 0 < π B ∧ B ⊆ A ∪ V)
      (fun B => (B \ V).card) (by simpa only [Finset.Nonempty, mem_filter,
        mem_univ, true_and] using h))
  simpa only [mem_filter, mem_univ, true_and, and_imp, and_assoc] using hs

private noncomputable def fragment {X : Type*} [DecidableEq X] [Fintype X]
    (π : Finset X → ℝ) (A V : Finset X) : Finset X :=
  fragChoice π A V \ V

private lemma fragment_subset {X : Type*} [DecidableEq X] [Fintype X]
    (π : Finset X → ℝ) (A V : Finset X) : fragment π A V ⊆ A := by
  unfold fragment
  by_cases h : ∃ B : Finset X, 0 < π B ∧ B ⊆ A ∪ V
  · intro x hx
    have hc := (fragChoice_spec π A V h).2.1 (mem_sdiff.mp hx).1
    exact (mem_union.mp hc).resolve_right (mem_sdiff.mp hx).2
  · simp only [fragChoice, dite_eq_right h]
    exact sdiff_subset

private lemma fragment_witness {X : Type*} [DecidableEq X] [Fintype X]
    (π : Finset X → ℝ) (A V : Finset X) (hA : 0 < π A) :
    ∃ B, 0 < π B ∧ fragment π A V = B \ V := by
  exact ⟨fragChoice π A V, (fragChoice_spec π A V ⟨A, hA, subset_union_left⟩).1, rfl⟩

private lemma fragment_min {X : Type*} [DecidableEq X] [Fintype X] (π : Finset X → ℝ) (A V B : Finset X)
    (hB : 0 < π B) (hB' : B ⊆ A ∪ V) :
    (fragment π A V).card ≤ (B \ V).card :=
  (fragChoice_spec π A V ⟨B, hB, hB'⟩).2.2 B hB hB'

private noncomputable def residual {X : Type*} [DecidableEq X] [Fintype X] (π : Finset X → ℝ) (V C : Finset X) : ℝ :=
  ∑ A, if fragment π A V = C then π A else 0

private lemma residual_nonneg {X : Type*} [DecidableEq X] [Fintype X]
    {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A) (V C : Finset X) :
    0 ≤ residual π V C := by
  exact sum_nonneg fun A _ => by
    split_ifs
    · exact hπ A
    · rfl

private lemma residual_expect {X : Type*} [DecidableEq X] [Fintype X]
    (π : Finset X → ℝ) (V : Finset X) (f : Finset X → ℝ) :
    expect (residual π V) f = expect π (fun A => f (fragment π A V)) := by
  unfold expect residual
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  simp [ite_mul]

private lemma residual_sum {X : Type*} [DecidableEq X] [Fintype X] (π : Finset X → ℝ) (V : Finset X) :
    ∑ C, residual π V C = ∑ A, π A := by
  simpa [expect] using residual_expect π V (fun _ => 1)

private lemma residual_pos {X : Type*} [DecidableEq X] [Fintype X]
    {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A) (V C : Finset X) :
    0 < residual π V C ↔ ∃ A, 0 < π A ∧ fragment π A V = C := by
  unfold residual
  rw [sum_pos_iff_of_nonneg (fun A _ => by
    split_ifs
    · exact hπ A
    · rfl)]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨A, hA⟩
    split_ifs at hA with h
    · exact ⟨A, hA, h⟩
    · exact False.elim (lt_irrefl _ hA)
  · rintro ⟨A, hA, h⟩
    exact ⟨A, by simpa [h]⟩

private lemma residual_spread {X : Type*} [DecidableEq X] [Fintype X] {π : Finset X → ℝ} {R : ℝ}
    (hπ : IsSpreadProbability π R) (V : Finset X) :
    IsSpreadProbability (residual π V) R := by
  refine ⟨residual_nonneg hπ.1 V, by rw [residual_sum, hπ.2.1], ?_⟩
  intro S
  calc
    (∑ C, if S ⊆ C then residual π V C else 0) =
        expect (residual π V) (fun C => if S ⊆ C then 1 else 0) := by
      simp [expect, mul_ite]
    _ = expect π (fun A => if S ⊆ fragment π A V then 1 else 0) := residual_expect _ _ _
    _ ≤ expect π (fun A => if S ⊆ A then 1 else 0) := by
      apply expect_mono hπ.1
      intro A hA
      split_ifs with hs ha
      · rfl
      · exact False.elim (ha (hs.trans (fragment_subset π A V)))
      · norm_num
      · rfl
    _ = ∑ A, if S ⊆ A then π A else 0 := by simp [expect, mul_ite]
    _ ≤ (1 / R) ^ S.card := hπ.2.2 S

private noncomputable def z {X : Type*} [DecidableEq X] [Fintype X] (π : Finset X → ℝ) (p : ℝ) (Y : Finset X) : ℝ :=
  expect π (fun B => if B ⊆ Y then 1 / p ^ B.card else 0)

private noncomputable def zbad {X : Type*} [DecidableEq X] [Fintype X]
    (π : Finset X → ℝ) (p : ℝ) (A Y : Finset X) : ℝ :=
  expect π (fun B => if A.card < 2 * (A ∩ B).card ∧ B ⊆ Y then 1 / p ^ B.card else 0)

private lemma z_nonneg {X : Type*} [DecidableEq X] [Fintype X] {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A) {p : ℝ}
    (hp : 0 ≤ p) (Y : Finset X) : 0 ≤ z π p Y := by
  apply expect_nonneg hπ
  intro B
  split_ifs <;> positivity

private lemma zbad_nonneg {X : Type*} [DecidableEq X] [Fintype X] {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A) {p : ℝ}
    (hp : 0 ≤ p) (A Y : Finset X) : 0 ≤ zbad π p A Y := by
  apply expect_nonneg hπ
  intro B
  split_ifs <;> positivity

private lemma planted_identity {X : Type*} [DecidableEq X] [Fintype X] (π : Finset X → ℝ) {p : ℝ} (hp : p ≠ 0)
    (f : Finset X → ℝ) :
    expect π (fun A => avg p univ (fun V => f (A ∪ V))) =
      avg p univ (fun Y => z π p Y * f Y) := by
  simp_rw [avg_plant p hp univ _ (subset_univ _)]
  rw [expect_avg]
  apply avg_congr
  intro Y hY
  unfold z expect
  rw [sum_mul]
  apply sum_congr rfl
  intro B hB
  dsimp only
  split_ifs <;> ring

private lemma small_z {X : Type*} [DecidableEq X] [Fintype X] {π : Finset X → ℝ}
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    expect π (fun A => avg p univ (fun V => if z π p (A ∪ V) ≤ 1 / 32 then 1 else 0)) ≤
      1 / 32 := by
  rw [planted_identity π hp.ne' (fun Y => if z π p Y ≤ 1 / 32 then 1 else 0)]
  calc
    _ ≤ avg p univ (fun _ => (1 / 32 : ℝ)) := by
      apply avg_mono hp.le hp'
      intro Y hY
      split_ifs with h
      · simpa using h
      · norm_num
    _ = 1 / 32 := avg_const _ _ _

private lemma bad_implies_zbad {X : Type*} [DecidableEq X] [Fintype X] {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A)
    (p : ℝ) (A V : Finset X) (hbad : A.card < 2 * (fragment π A V).card) :
    zbad π p A (A ∪ V) = z π p (A ∪ V) := by
  apply expect_congr
  intro B hB
  have hBp : 0 < π B := lt_of_le_of_ne (hπ B) (Ne.symm hB)
  by_cases hs : B ⊆ A ∪ V
  · have hsub : B \ V ⊆ A ∩ B := by
      intro x hx
      have hh := mem_sdiff.mp hx
      exact mem_inter.mpr ⟨(mem_union.mp (hs hh.1)).resolve_right hh.2, hh.1⟩
    have hcard := (fragment_min π A V B hBp hs).trans (card_le_card hsub)
    have hn : A.card < 2 * (A ∩ B).card := lt_of_lt_of_le hbad (Nat.mul_le_mul_left 2 hcard)
    simp [hs, hn]
  · simp [hs]

private lemma subset_union_iff {X : Type*} [DecidableEq X] (A B V : Finset X) : B ⊆ A ∪ V ↔ B \ A ⊆ V := by
  constructor
  · intro h x hx
    exact (mem_union.mp (h (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  · intro h x hx
    by_cases ha : x ∈ A
    · exact mem_union.mpr (Or.inl ha)
    · exact mem_union.mpr (Or.inr (h (mem_sdiff.mpr ⟨hx, ha⟩)))

private lemma intersection_exponents {X : Type*} [DecidableEq X] {p : ℝ} (hp : p ≠ 0) (A B : Finset X) :
    p ^ (B \ A).card / p ^ B.card = 1 / p ^ (A ∩ B).card := by
  have h : (B \ A).card + (A ∩ B).card = B.card := by
    simpa [inter_comm] using card_sdiff_add_card_inter B A
  rw [← h, pow_add]
  field_simp [hp]

private lemma avg_zbad {X : Type*} [DecidableEq X] [Fintype X]
    (π : Finset X → ℝ) {p : ℝ} (hp : p ≠ 0) (A : Finset X) :
    avg p univ (fun V => zbad π p A (A ∪ V)) =
      expect π (fun B => if A.card < 2 * (A ∩ B).card then 1 / p ^ (A ∩ B).card else 0) := by
  unfold zbad
  rw [← expect_avg]
  apply expect_congr
  intro B hB
  by_cases h : A.card < 2 * (A ∩ B).card
  · simp only [h, true_and, subset_union_iff]
    have he : (fun V => if B \ A ⊆ V then 1 / p ^ B.card else 0) =
        (fun V => (1 / p ^ B.card) * if B \ A ⊆ V then 1 else 0) := by
      funext V
      split_ifs <;> ring
    rw [he, avg_mul, avg_subset p hp univ (B \ A) (subset_univ _)]
    simpa [div_eq_mul_inv, mul_comm] using intersection_exponents hp A B
  · simp only [h, false_and, ite_false, avg_const]

private lemma tail_expansion {X : Type*} [DecidableEq X] [Fintype X]
    {π : Finset X → ℝ} (hπ : ∀ B, 0 ≤ π B) {p : ℝ}
    (hp : 0 < p) (A : Finset X) :
    expect π (fun B => if A.card < 2 * (A ∩ B).card then 1 / p ^ (A ∩ B).card else 0) ≤
      ∑ S ∈ A.powerset, if A.card < 2 * S.card then
        (1 / p ^ S.card) * (∑ B, if S ⊆ B then π B else 0) else 0 := by
  have he (B : Finset X) :
      (if A.card < 2 * (A ∩ B).card then 1 / p ^ (A ∩ B).card else 0) ≤
        ∑ S ∈ A.powerset, if A.card < 2 * S.card ∧ S ⊆ B then 1 / p ^ S.card else 0 := by
    by_cases h : A.card < 2 * (A ∩ B).card
    · rw [ite_eq_left h]
      calc
        _ = (if A.card < 2 * (A ∩ B).card ∧ A ∩ B ⊆ B then
            1 / p ^ (A ∩ B).card else 0) := by simp [h]
        _ ≤ ∑ S ∈ A.powerset, if A.card < 2 * S.card ∧ S ⊆ B then
            1 / p ^ S.card else 0 :=
          single_le_sum (f := fun S : Finset X =>
            if A.card < 2 * S.card ∧ S ⊆ B then 1 / p ^ S.card else 0)
            (fun S hS => by split_ifs <;> positivity)
            (mem_powerset.mpr inter_subset_left)
    · rw [ite_eq_right h]
      exact sum_nonneg fun S hS => by split_ifs <;> positivity
  calc
    _ ≤ expect π (fun B => ∑ S ∈ A.powerset,
        if A.card < 2 * S.card ∧ S ⊆ B then 1 / p ^ S.card else 0) :=
      expect_mono hπ fun B _ => he B
    _ = ∑ S ∈ A.powerset, if A.card < 2 * S.card then
        (1 / p ^ S.card) * (∑ B, if S ⊆ B then π B else 0) else 0 := by
      unfold expect
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro S hS
      by_cases h : A.card < 2 * S.card
      · simp only [h, true_and, ite_true]
        apply sum_congr rfl
        intro B hB
        split_ifs <;> ring
      · simp [h]

private lemma tail_term {p R : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hlarge : 1048576 ≤ p * R) {n l : ℕ} (hl : n < 2 * l) :
    (1 / p ^ l) * (1 / R) ^ l ≤ (1 / 1024 : ℝ) ^ (n + 1) := by
  have hbase : 1 / (p * R) ≤ (1 / 1024 : ℝ) ^ 2 := by
    rw [div_le_iff₀ (mul_pos hp hR)]
    nlinarith
  calc
    (1 / p ^ l) * (1 / R) ^ l = (1 / (p * R)) ^ l := by
      simp [mul_pow, mul_comm]
    _ ≤ ((1 / 1024 : ℝ) ^ 2) ^ l :=
      pow_le_pow_left₀ (by positivity) hbase l
    _ = (1 / 1024 : ℝ) ^ (2 * l) := (pow_mul _ _ _).symm
    _ ≤ (1 / 1024 : ℝ) ^ (n + 1) := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma tail_bound {X : Type*} [DecidableEq X] [Fintype X]
    {π : Finset X → ℝ} {p R : ℝ} (hπ : IsSpreadProbability π R)
    (hp : 0 < p) (hR : 0 < R) (hlarge : 1048576 ≤ p * R) (A : Finset X) :
    expect π (fun B => if A.card < 2 * (A ∩ B).card then 1 / p ^ (A ∩ B).card else 0) ≤
      1 / 1024 := by
  calc
    _ ≤ ∑ S ∈ A.powerset, if A.card < 2 * S.card then
        (1 / p ^ S.card) * (∑ B, if S ⊆ B then π B else 0) else 0 :=
      tail_expansion hπ.1 hp A
    _ ≤ ∑ S ∈ A.powerset, (1 / 1024 : ℝ) ^ (A.card + 1) := by
      apply sum_le_sum
      intro S hS
      split_ifs with h
      · exact (mul_le_mul_of_nonneg_left (hπ.2.2 S) (by positivity)).trans
          (tail_term hp hR hlarge h)
      · positivity
    _ = (1 / 1024 : ℝ) * (2 * (1 / 1024 : ℝ)) ^ A.card := by
      simp only [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        pow_succ, mul_pow]
      ring
    _ ≤ (1 / 1024 : ℝ) * 1 := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ = 1 / 1024 := mul_one _

private lemma bad_pointwise {X : Type*} [DecidableEq X] [Fintype X] {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A)
    {p : ℝ} (hp : 0 ≤ p) (A V : Finset X) :
    (if A.card < 2 * (fragment π A V).card then (1 : ℝ) else 0) ≤
      (if z π p (A ∪ V) ≤ 1 / 32 then 1 else 0) + 32 * zbad π p A (A ∪ V) := by
  have hz := zbad_nonneg hπ hp A (A ∪ V)
  by_cases hbad : A.card < 2 * (fragment π A V).card
  · rw [ite_eq_left hbad, bad_implies_zbad hπ p A V hbad]
    split_ifs with h
    · have := z_nonneg hπ hp (A ∪ V)
      linarith
    · have := lt_of_not_ge h
      linarith
  · rw [ite_eq_right hbad]
    split_ifs <;> linarith

private lemma bad_probability {X : Type*} [DecidableEq X] [Fintype X]
    {π : Finset X → ℝ} {p R : ℝ} (hπ : IsSpreadProbability π R)
    (hp : 0 < p) (hp' : p ≤ 1) (hR : 0 < R) (hlarge : 1048576 ≤ p * R) :
    avg p univ (fun V => expect π (fun A =>
      if A.card < 2 * (fragment π A V).card then (1 : ℝ) else 0)) ≤ 1 / 16 := by
  rw [← expect_avg]
  calc
    _ ≤ expect π (fun A => avg p univ (fun V =>
        (if z π p (A ∪ V) ≤ 1 / 32 then 1 else 0) + 32 * zbad π p A (A ∪ V))) := by
      apply expect_mono hπ.1
      intro A hA
      exact avg_mono hp.le hp' _ fun V hV => bad_pointwise hπ.1 hp.le A V
    _ = expect π (fun A => avg p univ (fun V =>
        if z π p (A ∪ V) ≤ 1 / 32 then 1 else 0)) +
          32 * expect π (fun A => avg p univ (fun V => zbad π p A (A ∪ V))) := by
      simp only [avg_add, avg_mul, expect_add, expect_mul]
    _ ≤ 1 / 32 + 32 * (1 / 1024) := by
      apply add_le_add (small_z hp hp')
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ expect π (fun _ => (1 / 1024 : ℝ)) := by
          apply expect_mono hπ.1
          intro A hA
          rw [avg_zbad π hp.ne' A]
          exact tail_bound hπ hp hR hlarge A
        _ = 1 / 1024 := expect_const hπ.2.1 _
    _ = 1 / 16 := by norm_num

private def rank (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log 2 n + 1

private lemma rank_zero : rank 0 = 0 := by simp [rank]

private lemma rank_mono {a b : ℕ} (h : a ≤ b) : rank a ≤ rank b := by
  by_cases ha : a = 0
  · simp [ha, rank_zero]
  · have hb : b ≠ 0 := by omega
    simpa [rank, ha, hb] using Nat.add_le_add_right (Nat.log_mono_right h) 1

private lemma rank_halve {a b : ℕ} (ha : a ≠ 0) (h : 2 * b ≤ a) : rank b + 1 ≤ rank a := by
  by_cases hb : b = 0
  · simp [hb, rank, ha]
  · have hh := Nat.log_mono_right (b := 2) h
    have he : Nat.log 2 (2 * b) = Nat.log 2 b + 1 := by
      rw [Nat.mul_comm, Nat.log_mul_base (by norm_num) hb]
    rw [he] at hh
    simpa only [rank, ite_eq_right ha, ite_eq_right hb] using Nat.add_le_add_right hh 1

private lemma rank_step (a b : ℕ) (h : b ≤ a) :
    (rank b : ℝ) ≤ (rank a : ℝ) - (if a = 0 then 0 else 1) +
      (if a < 2 * b then 1 else 0) := by
  by_cases ha : a = 0
  · have hb : b = 0 := by omega
    simp [ha, hb, rank_zero]
  · rw [ite_eq_right ha]
    by_cases hb : a < 2 * b
    · rw [ite_eq_left hb]
      have hmono : (rank b : ℝ) ≤ (rank a : ℝ) := by exact_mod_cast rank_mono h
      linarith
    · rw [ite_eq_right hb]
      have hr : (rank b : ℝ) + 1 ≤ (rank a : ℝ) := by
        exact_mod_cast rank_halve ha (Nat.le_of_not_gt hb)
      linarith

private noncomputable def potential {X : Type*} [Fintype X] (π : Finset X → ℝ) : ℝ := expect π (fun A => rank A.card)

private noncomputable def nonemptyMass {X : Type*} [Fintype X] (π : Finset X → ℝ) : ℝ :=
  expect π (fun A => if A.card = 0 then 0 else 1)

private lemma potential_nonneg {X : Type*} [Fintype X] {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A) : 0 ≤ potential π :=
  expect_nonneg hπ fun _ => Nat.cast_nonneg _

private lemma potential_le {X : Type*} [Fintype X] {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A) (htotal : ∑ A, π A = 1)
    (k : ℕ) (hk : ∀ A, 0 < π A → A.card ≤ k) : potential π ≤ (rank k : ℝ) := by
  calc
    _ ≤ expect π (fun _ => (rank k : ℝ)) :=
      expect_mono hπ fun A hA => by exact_mod_cast rank_mono (hk A hA)
    _ = (rank k : ℝ) := expect_const htotal _

private lemma potential_drift {X : Type*} [DecidableEq X] [Fintype X]
    {π : Finset X → ℝ} {p R : ℝ} (hπ : IsSpreadProbability π R)
    (hp : 0 < p) (hp' : p ≤ 1) (hR : 0 < R) (hlarge : 1048576 ≤ p * R) :
    avg p univ (fun V => potential (residual π V)) ≤
      potential π - nonemptyMass π + 1 / 16 := by
  calc
    _ = avg p univ (fun V => expect π (fun A => rank (fragment π A V).card)) := by
      simp only [potential, residual_expect]
    _ ≤ avg p univ (fun V => expect π (fun A =>
        (rank A.card : ℝ) - (if A.card = 0 then 0 else 1) +
          (if A.card < 2 * (fragment π A V).card then 1 else 0))) := by
      apply avg_mono hp.le hp'
      intro V hV
      exact expect_mono hπ.1 fun A hA =>
        rank_step _ _ (card_le_card (fragment_subset π A V))
    _ = potential π - nonemptyMass π + avg p univ (fun V => expect π (fun A =>
        if A.card < 2 * (fragment π A V).card then 1 else 0)) := by
      simp only [expect_add, expect_sub, avg_add, avg_const, potential, nonemptyMass]
    _ ≤ potential π - nonemptyMass π + 1 / 16 :=
      add_le_add_right (bad_probability hπ hp hp' hR hlarge) _

private noncomputable def miss {X : Type*} [DecidableEq X] [Fintype X] (π : Finset X → ℝ) (V : Finset X) : ℝ :=
  if ∃ A, 0 < π A ∧ A ⊆ V then 0 else 1

private lemma miss_le_one {X : Type*} [DecidableEq X] [Fintype X] (π : Finset X → ℝ) (V : Finset X) : miss π V ≤ 1 := by
  unfold miss
  split_ifs <;> norm_num

private lemma miss_mono {X : Type*} [DecidableEq X] [Fintype X] (π : Finset X → ℝ) {V W : Finset X} (h : V ⊆ W) :
    miss π W ≤ miss π V := by
  unfold miss
  by_cases hh : ∃ A, 0 < π A ∧ A ⊆ V
  · have hh' : ∃ A, 0 < π A ∧ A ⊆ W := by
      obtain ⟨A, hA, ha⟩ := hh
      exact ⟨A, hA, ha.trans h⟩
    simp [hh, hh']
  · simp only [hh, ite_false]
    split_ifs <;> norm_num

private lemma miss_le_nonemptyMass {X : Type*} [DecidableEq X] [Fintype X] {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A)
    (htotal : ∑ A, π A = 1) (V : Finset X) : miss π V ≤ nonemptyMass π := by
  calc
    _ = expect π (fun _ => miss π V) := (expect_const htotal _).symm
    _ ≤ nonemptyMass π := by
      apply expect_mono hπ
      intro A hA
      by_cases ha : A.card = 0
      · have he : A = ∅ := card_eq_zero.mp ha
        have hh : ∃ B, 0 < π B ∧ B ⊆ V := ⟨A, hA, by simp [he]⟩
        simp [ha, miss, hh]
      · simp only [ha, ite_false]
        exact miss_le_one π V

private lemma miss_residual {X : Type*} [DecidableEq X] [Fintype X]
    {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A) (V W : Finset X) :
    miss π (V ∪ W) ≤ miss (residual π V) W := by
  unfold miss
  by_cases h : ∃ C, 0 < residual π V C ∧ C ⊆ W
  · have hh : ∃ A, 0 < π A ∧ A ⊆ V ∪ W := by
      obtain ⟨C, hC, hCW⟩ := h
      obtain ⟨A, hA, he⟩ := (residual_pos hπ V C).mp hC
      obtain ⟨B, hB, hBC⟩ := fragment_witness π A V hA
      refine ⟨B, hB, (subset_union_iff V B W).mpr ?_⟩
      rw [← hBC, he]
      exact hCW
    simp [h, hh]
  · simp only [h, ite_false]
    split_ifs <;> norm_num

private noncomputable def failure {X : Type*} [DecidableEq X] [Fintype X] (π : Finset X → ℝ) (p : ℝ) : ℝ :=
  avg p univ (miss π)

private lemma failure_le_nonemptyMass {X : Type*} [DecidableEq X] [Fintype X]
    {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A)
    (htotal : ∑ A, π A = 1) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    failure π p ≤ nonemptyMass π := by
  calc
    _ ≤ avg p univ (fun _ => nonemptyMass π) :=
      avg_mono hp hp' _ fun V _ => miss_le_nonemptyMass hπ htotal V
    _ = _ := avg_const _ _ _

private lemma failure_union {X : Type*} [DecidableEq X] [Fintype X]
    {π : Finset X → ℝ} (hπ : ∀ A, 0 ≤ π A) {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    failure π (p + q - p * q) ≤ avg p univ (fun V => failure (residual π V) q) := by
  unfold failure
  rw [← avg_union]
  apply avg_mono hp hp'
  intro V hV
  exact avg_mono hq hq' _ fun W _ => miss_residual hπ V W

private def unionParameter (p : ℝ) (m : ℕ) : ℝ := 1 - (1 - p) ^ m

private lemma unionParameter_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) :
    0 ≤ unionParameter p m := by
  exact sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))

private lemma unionParameter_le_one {p : ℝ} (hp' : p ≤ 1) (m : ℕ) :
    unionParameter p m ≤ 1 := by
  have hpow : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith) m
  unfold unionParameter
  linarith

private lemma unionParameter_succ (p : ℝ) (m : ℕ) :
    unionParameter p (m + 1) = p + unionParameter p m - p * unionParameter p m := by
  unfold unionParameter
  rw [pow_succ]
  ring

private lemma unionParameter_le_mul {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) :
    unionParameter p m ≤ m * p := by
  induction m with
  | zero => simp [unionParameter]
  | succ m ih =>
    rw [unionParameter_succ, Nat.cast_add, Nat.cast_one]
    have h := mul_nonneg hp (unionParameter_nonneg hp hp' m)
    nlinarith

private lemma failure_iterate {X : Type*} [DecidableEq X] [Fintype X]
    {p R : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hR : 0 < R)
    (hlarge : 1048576 ≤ p * R) (m : ℕ) (π : Finset X → ℝ)
    (hπ : IsSpreadProbability π R) :
    (m : ℝ) * failure π (unionParameter p m) ≤ potential π + m / 16 := by
  induction m generalizing π with
  | zero => simpa using potential_nonneg hπ.1
  | succ m ih =>
    have hu := failure_union hπ.1 hp.le hp' (unionParameter_nonneg hp.le hp' m)
      (unionParameter_le_one hp' m)
    rw [← unionParameter_succ] at hu
    have hi : (m : ℝ) * failure π (unionParameter p (m + 1)) ≤
        avg p univ (fun V => potential (residual π V)) + m / 16 := by
      calc
        _ ≤ (m : ℝ) * avg p univ (fun V => failure (residual π V) (unionParameter p m)) :=
          mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)
        _ = avg p univ (fun V => (m : ℝ) * failure (residual π V) (unionParameter p m)) :=
          (avg_mul _ _ _ _).symm
        _ ≤ avg p univ (fun V => potential (residual π V) + m / 16) :=
          avg_mono hp.le hp' _ fun V _ => ih _ (residual_spread hπ V)
        _ = _ := by rw [avg_add, avg_const]
    have hd := potential_drift hπ hp hp' hR hlarge
    have hn := failure_le_nonemptyMass hπ.1 hπ.2.1
      (unionParameter_nonneg hp.le hp' (m + 1)) (unionParameter_le_one hp' (m + 1))
    push_cast
    nlinarith

private lemma log_lower {k : ℕ} (hk : 2 ≤ k) : (1 / 2 : ℝ) ≤ Real.log k := by
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at h ⊢
    exact h
  exact htwo.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk))

private lemma rank_le_log {k : ℕ} (hk : 2 ≤ k) : (rank k : ℝ) ≤ 4 * Real.log k := by
  have hk0 : k ≠ 0 := by omega
  have hpow : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hk0
  have hlog : (Nat.log 2 k : ℝ) * Real.log 2 ≤ Real.log k := by
    simpa [Real.log_pow] using Real.log_le_log (pow_pos (by norm_num) _) hpow
  have htwo := log_lower (k := 2) (by norm_num)
  have hklog := log_lower hk
  have hn := Nat.cast_nonneg (α := ℝ) (Nat.log 2 k)
  simp only [rank, ite_eq_right hk0, Nat.cast_add, Nat.cast_one]
  nlinarith

private lemma rank_pos {k : ℕ} (hk : 2 ≤ k) : 0 < rank k := by
  have hk0 : k ≠ 0 := by omega
  simp [rank, hk0]

private lemma failure_main {X : Type*} [DecidableEq X] [Fintype X] {π : Finset X → ℝ} {k : ℕ} {R p : ℝ}
    (hk : 2 ≤ k) (hR : 1 < R) (hπ : IsSpreadProbability π R)
    (hsize : ∀ A, 0 < π A → A.card ≤ k) (hp' : p ≤ 1)
    (hlower : 134217728 * Real.log k / R ≤ p) : failure π p ≤ 1 / 10 := by
  have hR0 : 0 < R := by linarith
  let q : ℝ := 1048576 / R
  have hq : 0 < q := div_pos (by norm_num) hR0
  have hqR : q * R = 1048576 := by dsimp [q]; field_simp
  have hqle : q ≤ p := by
    have hklog := log_lower hk
    have hh := (div_le_iff₀ hR0).mp hlower
    apply (div_le_iff₀ hR0).mpr
    nlinarith
  have hq' : q ≤ 1 := hqle.trans hp'
  let m : ℕ := 32 * rank k
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast Nat.mul_pos (by norm_num : 0 < 32) (rank_pos hk)
  have hparam : unionParameter q m ≤ p := by
    calc
      _ ≤ (m : ℝ) * q := unionParameter_le_mul hq.le hq' m
      _ ≤ 134217728 * Real.log k / R := by
        dsimp [m, q]
        push_cast
        simp only [← mul_div_assoc]
        rw [div_le_div_iff_of_pos_right hR0]
        have hh := rank_le_log hk
        nlinarith
      _ ≤ p := hlower
  have hi := failure_iterate hq hq' hR0 (le_of_eq hqR.symm) m π hπ
  have hpot := potential_le hπ.1 hπ.2.1 k hsize
  have hm : (m : ℝ) = 32 * (rank k : ℝ) := by simp [m]
  have hfail : failure π (unionParameter q m) ≤ (3 / 32 : ℝ) := by
    apply (mul_le_mul_iff_right₀ hmpos).mp
    nlinarith
  have hmono : failure π p ≤ failure π (unionParameter q m) := by
    have hh := avg_mono_parameter (unionParameter_nonneg hq.le hq' m)
      (unionParameter_le_one hq' m) hparam hp' (univ : Finset X) (fun V => -miss π V)
      (fun V W hVW _ => neg_le_neg (miss_mono π hVW))
    have he (a : ℝ) : avg a univ (fun V => -miss π V) = -failure π a := by
      simpa [failure] using avg_mul a (-1) univ (miss π)
    rw [he, he] at hh
    linarith
  exact hmono.trans (hfail.trans (by norm_num))


private theorem spread_containment_weights (X : Type*) [Fintype X] [DecidableEq X]
    (𝒜 : Finset (Finset X)) (k : ℕ) (R : ℝ) (hk : 2 ≤ k) (hR : 1 < R)
    (hsize : ∀ A ∈ 𝒜, A.card ≤ k)
    (hπ : ∃ π : Finset X → ℝ, IsSpreadProbability π R ∧ ∀ A, 0 < π A → A ∈ 𝒜)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hlower : 134217728 * Real.log k / R ≤ p) :
    (9 / 10 : ℝ) ≤ ∑ V : Finset X, if ∃ A ∈ 𝒜, A ⊆ V then bernoulliWeight p V else 0 := by
  classical
  obtain ⟨π, hπ, hsupport⟩ := hπ
  have hf := SpreadProof.failure_main hk hR hπ
    (fun A hA => hsize A (hsupport A hA)) hp' hlower
  have hcomparison :
      1 - SpreadProof.failure π p ≤
        SpreadProof.avg p univ (fun V => if ∃ A ∈ 𝒜, A ⊆ V then (1 : ℝ) else 0) := by
    have he : SpreadProof.avg p univ (fun V => 1 - SpreadProof.miss π V) =
        1 - SpreadProof.failure π p := by
      simp only [sub_eq_add_neg]
      rw [SpreadProof.avg_add, SpreadProof.avg_const]
      congr 1
      simpa [SpreadProof.failure] using SpreadProof.avg_mul p (-1) univ (SpreadProof.miss π)
    rw [← he]
    apply SpreadProof.avg_mono hp hp'
    intro V hV
    unfold SpreadProof.miss
    by_cases h : ∃ A, 0 < π A ∧ A ⊆ V
    · have hh : ∃ A ∈ 𝒜, A ⊆ V := by
        obtain ⟨A, hA, hAV⟩ := h
        exact ⟨A, hsupport A hA, hAV⟩
      simp [h, hh]
    · simp only [h, ite_false, sub_self]
      split_ifs <;> norm_num
  have he : SpreadProof.avg p univ
        (fun V => if ∃ A ∈ 𝒜, A ⊆ V then (1 : ℝ) else 0) =
      ∑ V : Finset X, if ∃ A ∈ 𝒜, A ⊆ V then bernoulliWeight p V else 0 := by
    rw [SpreadProof.avg_univ]
    simp [mul_ite]
  rw [he] at hcomparison
  linarith

private lemma real_family_contains {X : Type*} [Fintype X] [DecidableEq X]
    (p : I) (𝒜 : Finset (Finset X)) :
    setBer((Set.univ : Set X), p).real {s | ∃ A ∈ 𝒜, (A : Set X) ⊆ s} =
      ∑ V : Finset X, if ∃ A ∈ 𝒜, A ⊆ V then bernoulliWeight (p : ℝ) V else 0 := by
  classical
  let good := univ.filter (fun V : Finset X ↦ ∃ A ∈ 𝒜, A ⊆ V)
  have he : {s : Set X | ∃ A ∈ 𝒜, (A : Set X) ⊆ s} =
      ⋃ V ∈ good, ({(V : Set X)} : Set (Set X)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, good, mem_filter_univ]
    constructor
    · rintro ⟨A, hA, hsub⟩
      refine ⟨(Set.toFinite s).toFinset, ⟨A, hA, ?_⟩, by simp⟩
      simpa [← Finset.coe_subset] using hsub
    · rintro ⟨V, ⟨A, hA, hAV⟩, rfl⟩
      exact ⟨A, hA, Finset.coe_subset.mpr hAV⟩
  rw [he, measureReal_biUnion_finset, sum_filter]
  · have hweight (V : Finset X) : setBer((Set.univ : Set X), p).real {(V : Set X)} =
        bernoulliWeight (p : ℝ) V := by
      rw [setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ, bernoulliWeight,
        Set.ncard_coe_finset, ← Finset.coe_univ, ← Finset.coe_sdiff, Set.ncard_coe_finset]
    simp only [hweight]
  · exact fun _ _ _ _ hVW ↦ Set.disjoint_singleton.mpr (Finset.coe_injective.ne hVW)
  · exact fun _ _ ↦ measurableSet_singleton _

end SpreadProof

namespace Finset

/-- The spread lemma with the constant `134217728` from the finite-sum proof.
For `k ≥ 2`, `R > 1`, every member of the family having cardinality at most `k`, and an
`R`-spread law supported on the family, an independent `p`-biased subset contains a member
of the family with probability at least `9 / 10` whenever `p ≥ 134217728 * log k / R`.
This form gives an explicit threshold for applications to `setBernoulli`. -/
theorem spread_containment_of_le {X : Type*} [Finite X]
    (𝒜 : Finset (Finset X)) (k : ℕ) (R : ℝ) (hk : 2 ≤ k) (hR : 1 < R)
    (hsize : ∀ A ∈ 𝒜, A.card ≤ k)
    (hπ : ∃ π : PMF (Finset X), π.IsSpread R ∧ π.support ⊆ (𝒜 : Set (Finset X)))
    (p : I) (hlower : 134217728 * Real.log k / R ≤ (p : ℝ)) :
    (9 / 10 : ℝ) ≤ setBer((Set.univ : Set X), p).real {s | ∃ A ∈ 𝒜, (A : Set X) ⊆ s} := by
  classical
  let _ := Fintype.ofFinite X
  obtain ⟨π, hπ, hsupport⟩ := hπ
  have htotal : ∑ A, (π A).toReal = 1 := by
    have hsum := π.tsum_coe
    rw [tsum_fintype] at hsum
    rw [← ENNReal.toReal_sum (fun A _ ↦ π.apply_ne_top A), hsum]
    exact ENNReal.toReal_one
  have hweights : SpreadProof.IsSpreadProbability (fun A ↦ (π A).toReal) R :=
    ⟨fun _ ↦ ENNReal.toReal_nonneg, htotal, (PMF.isSpread_iff_sum π R).mp hπ⟩
  rw [SpreadProof.real_family_contains]
  refine SpreadProof.spread_containment_weights X 𝒜 k R hk hR hsize
    ⟨_, hweights, fun A hA ↦ hsupport ((π.mem_support_iff A).mpr ?_)⟩
    p p.2.1 p.2.2 hlower
  exact fun h ↦ by simp [h] at hA

/-- If a family of sets of size at most `k` supports an `R`-spread probability mass
function, with `2 ≤ k` and `1 < R`, an independent `p`-biased subset contains a member
with probability at least `9 / 10` whenever `p ≥ C * log k / R` for a universal constant `C`. -/
theorem spread_containment :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type*) [Finite X]
        (𝒜 : Finset (Finset X)) (k : ℕ) (R : ℝ),
        2 ≤ k → 1 < R →
        (∀ A ∈ 𝒜, A.card ≤ k) →
        (∃ π : PMF (Finset X), π.IsSpread R ∧ π.support ⊆ (𝒜 : Set (Finset X))) →
        ∀ p : I, C * Real.log k / R ≤ (p : ℝ) →
          (9 / 10 : ℝ) ≤ setBer((Set.univ : Set X), p).real {s | ∃ A ∈ 𝒜, (A : Set X) ⊆ s} := by
  exact ⟨134217728, by norm_num, fun X _ ↦ spread_containment_of_le (X := X)⟩

end Finset
