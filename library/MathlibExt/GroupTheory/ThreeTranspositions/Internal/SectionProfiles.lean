/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.SectionCatalogue
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.ExcludeDouble
import Mathlib.Algebra.Group.End

/-!
# Ruling out open profiles on a section extension

First use the generators to lift a list of representative profiles to a list
of all profiles. Then rule out the open rows using a distinguishing point.
The empty profile remains possible in `upper`; `noEmpty` in `SectionEmpty`
excludes it by the centralizer obstruction.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Section

open Bounds

variable {G : Type} [Group G] {D : Set G} {p : Nat → G} {x y : G}

private abbrev R (x y : G) := x * y * x⁻¹
private abbrev op := sectionChart.op
private abbrev occursAt (p : Nat → G) (lo : Nat) (t : G) :=
  ∃ j < 508, lo ≤ j ∧ Profile p 165 (mask j) t

private lemma tw (s : Reduced G D) (hx : x ∈ D) (y : G) : R x (R x y) = y := by
  change MulAut.conj x (MulAut.conj x y) = y
  rw [← MulAut.mul_apply, ← map_mul, ← pow_two, s.sq _ hx, map_one]; rfl

private lemma dist (x y z : G) : R x (R y z) = R (R x y) (R x z) := by
  simp [R, mul_assoc]

private lemma shift (g x y : G) : Commute (R g x) (R g y) ↔ Commute x y := by
  change Commute (MulAut.conj g x) (MulAut.conj g y) ↔ _
  simp only [Commute, SemiconjBy, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

private lemma mark (x y : G) : R x y = y ↔ Commute x y := by
  rw [R, mul_inv_eq_iff_eq_mul]; rfl

private lemma generate {P : Nat → Prop} (closed : ∀ i < 165, ∀ j < 165,
    P i → P j → P (op i j)) (start : ∀ g < 5, P (sectionChart.index g)) : ∀ i < 165, P i := by
  have h : Family 165 op (fun _ x => x) (fun Q => Q = P) := by
    constructor
    · rintro _ rfl _; rfl
    rintro _ rfl; exact closed
  have m : Knows P (basis sectionChart.index 4311793797) := by
    change Knows P (gather sectionChart.index 5 134743556)
    simp only [gather, add]
    exact ⟨⟨⟨⟨⟨by simp [Knows], start 0 (by decide)⟩, start 1 (by decide)⟩,
      start 2 (by decide)⟩, start 3 (by decide)⟩, start 4 (by decide)⟩
  intro i hi
  apply smaller generated (expanded h rfl m _) i
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hi

private lemma invar (s : Reduced G D) (h : Realized D p 165 op) {lo : Nat} (l : lo = 0 ∨ lo = 165) :
    ∀ i < 165, ∀ t ∈ D, occursAt p lo t → occursAt p lo (R (p i) t) := by
  apply generate
  · intro i hi j hj a b t ht q
    have e : p (op i j) = R (p i) (p j) := (h.2 i hi j hj).2.2.symm
    rw [e, ← show R (p i) (R (p i) t) = t from tw s (h.1 i) t, ← dist]
    exact a _ (s.stable _ _ (s.stable _ _ ht)) (b _ (s.stable _ _ ht) (a t ht q))
  rintro g hg t _ ⟨i, hi, lower, pr⟩
  have a := checkAll_sound (transitions g hg) i hi
  have b := checkAll_sound generators g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at a b
  refine ⟨destination g i, a.1.1, ?_, ?_⟩
  · rcases l with rfl | rfl
    · exact Nat.zero_le _
    exact a.1.2 lower
  apply ((ownTrace p t 165).reflect h s _ b.1).profile
  intro j hj
  have e := eq_of_beq (checkAll_sound b.2 j hj)
  rw [eq_of_beq (checkAll_sound a.2 j hj), ← e]
  exact pr _ (h.2 _ b.1 j hj).1

private lemma catalogue (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 op)
    {lo : Nat} (l : lo = 0 ∨ lo = 165)
    (bad : ∀ t ∈ D, Profile p 165 68719476735 t → lo = 0) (hx : x ∈ D) : occursAt p lo x := by
  by_contra no
  let f (x : G) := ¬ occursAt p lo x
  have a : Family 165 op sectionMove (subjects D p 165 f) := by
    apply h.family s
    intro t ht n i hi c
    apply n
    have e := invar s h l i hi _ (s.stable _ _ ht) c
    rwa [tw s (h.1 i)] at e
  have small (P : Nat → Prop) (p₁ : subjects D p 165 f P) (m : Nat) (hm : m ∈ sectionShort)
      (e : Exact P 36 m) : False := by
    obtain ⟨t, ht, _, b⟩ := p₁
    exact notSectionShort s (noDouble s inf) hm
      ⟨p, h.inSection, t, ht, fun i hi => (b _ (by omega)).symm.trans (e i hi)⟩
  obtain ⟨_, ⟨t, ht, nt, b⟩, m, hm, e⟩ := sectionCases a ⟨_, x, hx, no, ownTrace _ _ _⟩ small
  have pr := b.profile e
  change ¬ occursAt p lo t at nt
  apply nt
  rcases samples m hm with rfl | rfl | rfl | rfl | rfl
  · refine ⟨164, by decide, by rw [bad t ht pr]; decide, ?_⟩
    rwa [openRow]
  · exact ⟨329, by decide, by omega, pr⟩
  · exact ⟨330, by decide, by omega, pr⟩
  · exact ⟨506, by decide, by omega, pr⟩
  exact ⟨507, by decide, by omega, pr⟩

private lemma anyMask (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 op)
    (hx : x ∈ D) : occursAt p 0 x := catalogue s inf h (.inl rfl) (fun _ _ _ => rfl) hx

private lemma noOpen (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 op)
    (hx : x ∈ D) (a : Profile p 165 68719476735 x) : False := by
  have ca : Commute (p 164) (p 0) := (h.2 164 (by decide) 0 (by decide)).2.1.mpr
    (by decide +kernel)
  have ax : ¬ Commute (p 164) x := by rw [a _ (by decide)]; decide
  have cx (i : Nat) (hi : i < 36) : Commute (p i) x := by
    rw [a _ (by omega), show 68719476735 = 2 ^ 36 - 1 by decide,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hi
  obtain ⟨y, hy, cy, xy, ny⟩ :=
    s.separatingWitness (h.1 164) hx ax (h.1 0) ca (cx _ (by decide)).symm
  have n : ¬ Commute (p 164) (R x y) := by
    rw [show R x y = R y x from s.cross _ hx _ hy (fun c => xy c.symm)]
    have eq := shift y (p 164) x
    rw [(mark _ _).mpr cy] at eq
    exact mt eq.mp ax
  obtain ⟨i, hi, _, u⟩ := anyMask s inf h hy
  obtain ⟨j, hj, _, v⟩ := anyMask s inf h (s.stable x y hy)
  have test := of_decide_eq_true (checkAll_sound (checkAll_sound strictRowTest i hi) j hj)
  apply test ((u 164 (by decide)).mp cy.symm)
    (by simpa using mt (u 0 (by decide)).mpr (fun m => ny m.symm))
    (by simpa using mt (v 164 (by decide)).mpr n)
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [clip, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 36
  · have eq := shift x (p k) y
    rw [(mark _ _).mpr (cx _ hk).symm] at eq
    rw [decide_eq_true hk, Bool.and_true, Bool.and_true, Bool.eq_iff_iff,
      ← u k (by omega), ← v k (by omega)]
    exact eq.symm
  simp [hk]

/- Every realized profile on the section extension is either a closed row,
a 45-point profile, the full profile, or the empty profile. -/
public lemma upper (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 sectionChart.op)
    (hx : x ∈ D) : ∃ j < 508, 165 ≤ j ∧ Profile p 165 (mask j) x :=
  catalogue s inf h (.inr rfl) (fun _ e a => (noOpen s inf h e a).elim) hx

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Section
