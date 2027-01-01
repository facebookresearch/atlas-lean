/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.Comparisons
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.MasksBase
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.MasksSection
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.SmallTrace
import Mathlib.Algebra.Group.End

/-!
# Changing coordinates in reflection charts

The smaller traces seen by both searches can be returned to the labels used
in the original incidence deductions. We may reflect the test point itself,
or precompose the labelling by an automorphism of the chart.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence

open Bounds

variable {G : Type} [Group G] {D : Set G} {p : Nat → G} {t : G}
  {n m : Nat} {r : Nat → Nat → Nat}

/- A trace written as a predicate on labels, with irrelevant values outside the chart. -/
@[expose] public def Trace (p : Nat → G) (t : G) (n : Nat) (P : Nat → Prop) :=
  ∀ i < n, P i ↔ Commute (p i) t

/- A profile and its encoding give the original bitwise condition. -/
public lemma Trace.profile {P : Nat → Prop} (h : Trace p t n P) (e : Exact P n m) :
    Profile p n m t := fun i hi => (h i hi).symm.trans (e i hi)

/- A trace is closed under taking third points. -/
public lemma Trace.closed {P : Nat → Prop} (h : Trace p t n P) (a : Realized D p n r)
    (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) (x : P i) (y : P j) : P (r i j) := by
  have c := (h i hi).mp x
  obtain ⟨lt, _, eq⟩ := a.2 i hi j hj
  rw [h _ lt, ← eq]
  exact (c.mul_left ((h j hj).mp y)).mul_left c.inv_left

/- Reflecting a test point permutes the labels of its commuting trace. -/
public lemma Trace.reflect {P : Nat → Prop} (h : Trace p t n P) (a : Realized D p n r)
    (s : Reduced G D) (i : Nat) (hi : i < n) :
    Trace p (p i * t * (p i)⁻¹) n (P ∘ r i) := by
  intro j hj
  obtain ⟨lt, _, eq⟩ := a.2 i hi j hj
  change P (r i j) ↔ _
  rw [h _ lt, ← eq]
  have transport (x y : G) : Commute (MulAut.conj (p i) x) (MulAut.conj (p i) y) ↔
      Commute x y := by
    simp only [Commute, SemiconjBy, ← map_mul, EmbeddingLike.apply_eq_iff_eq]
  have tw : MulAut.conj (p i) (MulAut.conj (p i) t) = t := by
    rw [← MulAut.mul_apply, ← map_mul, ← pow_two, s.sq _ (a.1 i), map_one]; rfl
  have v := transport (p j) (MulAut.conj (p i) t)
  rw [tw] at v
  exact v

/- Test for a map from a chart of size `m` into one of size `n`. -/
private def respects (n m : Nat) (r u : Nat → Nat → Nat) (e : Nat → Nat) :=
  checkAll m 6 fun i => e i < n && checkAll m 6 fun j =>
    decide (u i j < m ∧ (u i j = j ↔ r (e i) (e j) = e j) ∧ e (u i j) = r (e i) (e j))

/- A chart can be restricted or reindexed by any certified map. -/
private lemma Realized.along (a : Realized D p n r) {u : Nat → Nat → Nat} {e : Nat → Nat}
    (h : respects n m r u e = true) : Realized D (p ∘ e) m u := by
  have q (i : Nat) (hi : i < m) := (Bool.and_eq_true _ _).mp (checkAll_sound h i hi)
  refine ⟨fun _ => a.1 _, ?_⟩
  intro i hi j hj
  obtain ⟨lt, comm, eq⟩ := of_decide_eq_true (checkAll_sound (q i hi).2 j hj)
  obtain ⟨_, c, d⟩ := a.2 _ (of_decide_eq_true (q i hi).1) _ (of_decide_eq_true (q j hj).1)
  exact ⟨lt, c.trans comm.symm, d.trans (congrArg p eq.symm)⟩

private lemma rotate_test : respects 36 36 baseChart.op baseChart.op rotate = true := by
  decide +kernel

private lemma large_test : respects 360 36 doubleChart.op baseChart.op id = true := by
  decide +kernel

private lemma middle_test : respects 165 36 sectionChart.op baseChart.op id = true := by
  decide +kernel

/- The first thirty-six labels of the large chart give the base chart. -/
public lemma Realized.inDouble (a : Realized D p 360 doubleChart.op) :
    Realized D p 36 baseChart.op := a.along large_test

/- The first thirty-six labels of the section extension give the base chart. -/
public lemma Realized.inSection (a : Realized D p 165 sectionChart.op) :
    Realized D p 36 baseChart.op := a.along middle_test

/- Profiles occurring in a base chart, in any labelling. -/
@[expose] public def Occurs (D : Set G) (m : Nat) : Prop :=
  ∃ p : Nat → G, Realized D p 36 baseChart.op ∧ ∃ t ∈ D, Profile p 36 m t

/- All actual traces under arbitrary changes of base chart. -/
@[expose] public def traces (D : Set G) (P : Nat → Prop) :=
  ∃ p : Nat → G, Realized D p 36 baseChart.op ∧ ∃ t ∈ D, Trace p t 36 P

/- The family of actual traces is invariant under all the base moves. -/
public lemma invariant (s : Reduced G D) : Family 36 baseChart.op baseMove (traces D) where
  move P h i := by
    obtain ⟨q, a, x, hx, e⟩ := h
    by_cases hi : i < 36
    · refine ⟨q, a, _, s.stable (q i) x hx, ?_⟩
      intro j hj
      simpa only [Function.comp_apply, baseMove, ite_eq_left hi] using e.reflect a s i hi j hj
    refine ⟨q ∘ rotate, a.along rotate_test, x, hx, ?_⟩
    intro j hj
    have lt := of_decide_eq_true ((Bool.and_eq_true _ _).mp (checkAll_sound rotate_test j hj)).1
    simpa only [Function.comp_apply, baseMove, ite_eq_right hi] using e _ lt
  third _ h := by
    obtain ⟨q, a, x, _, e⟩ := h
    exact e.closed a

private def fits (a b w : Nat) := checkAll 36 6 fun i =>
  let j := act baseMove w i
  j < 36 && a.testBit j == b.testBit i

private lemma transport (s : Reduced G D) {a b : Nat} (h : Occurs D a)
    (w : Nat) (ok : fits a b w = true) : Occurs D b := by
  obtain ⟨q, e, x, hx, pr⟩ := h
  have z : traces D (fun i => a.testBit i = true) := ⟨q, e, x, hx, fun i hi => (pr i hi).symm⟩
  obtain ⟨p, r, t, ht, tr⟩ := Bounds.moved (invariant s) z w
  refine ⟨p, r, t, ht, tr.profile ?_⟩
  intro i hi
  have y := eq_of_beq ((Bool.and_eq_true _ _).mp (checkAll_sound ok i hi)).2
  exact iff_of_eq (congrArg (· = true) y)

private def orientation : Nat → Nat
  | 1 => 25313315
  | 2 => 25166115
  | 7 => 6597078302822
  | 8 => 12885050500
  | 64 => 25314435
  | 266 => 79169434305670
  | 513 => 12960416900
  | 1028 => 75515011
  | 1538 => 38663094373
  | 2050 => 8537220
  | 3591 => 98
  | 4160 => 25314435
  | 32768 | 32776 => 147491
  | 82593 => 154920830084
  | 262176 => 16675
  | 557056 => 302580867
  | 1048592 => 75515012
  | 1179648 => 1
  | 4194368 => 75546659
  | 8388736 => 148610
  | 33554464 => 148611
  | 536870976 => 76087332
  | 536875008 => 49187
  | 541065216 => 16386
  | 2147484672 => 16483
  | 4294969344 => 590978
  | 4297097482 => 302580868
  | _ => 0

/- The singleton obstruction follows from the two-point obstruction. -/
public lemma notSingle (s : Reduced G D) : ¬ Occurs D 268435456 := by
  rintro ⟨p, h, t, ht, m⟩
  have u : Occurs D 34359738369 := ⟨p, h, singleTrace s h ht m⟩
  obtain ⟨q, e, x, hx, v⟩ := transport s (b := 268443648) u 38663143460 (by decide +kernel)
  exact pairTrace s e hx v

/- A line trace forces the prescribed trace with two entries per fibre. -/
public lemma doubleOfLine (s : Reduced G D) (h : Occurs D 272646144) : Occurs D 34635832 := by
  obtain ⟨p, a, t, ht, m⟩ := h
  exact transport s (a := 16106127873) ⟨p, a, lineTrace s a ht m⟩ 147554 (by decide +kernel)

private def few (m : Nat) := fits m 268435456 (orientation m) || fits m 268443648 (orientation m)

private lemma impossible (s : Reduced G D) (hm : few m = true) (h : Occurs D m) : False := by
  rw [few, Bool.or_eq_true] at hm
  rcases hm with e | e
  · exact notSingle s (transport s h _ e)
  obtain ⟨p, a, t, ht, pr⟩ := transport s h _ e
  exact pairTrace s a ht pr

private lemma short_test : (doubleShort ++ testShort).all few = true := by decide +kernel

/- The short traces used in the 360-point tests are impossible. -/
public lemma notShort (s : Reduced G D) (hm : m ∈ doubleShort ∨ m ∈ testShort) :
    ¬ Occurs D m :=
  impossible s (List.all_eq_true.mp short_test m (List.mem_append.mpr hm))

private lemma section_test : sectionShort.all (fun m => few m || fits m 272646144 (orientation m) ||
    fits m 34635832 (orientation m)) = true := by decide +kernel

/- After excluding the large chart, the section search has no short terminal trace. -/
public lemma notSectionShort (s : Reduced G D) (no : ¬ Occurs D 34635832)
    (hm : m ∈ sectionShort) : ¬ Occurs D m := by
  intro h
  have q := List.all_eq_true.mp section_test _ hm
  simp only [Bool.or_eq_true] at q
  rcases q with (q | q) | q
  · exact impossible s q h
  · exact no (doubleOfLine s (transport s h _ q))
  exact no (transport s h _ q)

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence
