/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# A three-sumset cardinality inequality

This file proves the Gyarmati-Matolcsi-Ruzsa inequality for three finite subsets of a prime field.

## Main statements

* `MetaMathlibExt.gyarmatiMatolcsiRuzsa_three_sumset_zmod`
-/

@[expose] public section

open scoped Pointwise

namespace MetaMathlibExt

private abbrev LexTriple (G : Type*) := G ×ₗ (G ×ₗ G)

private def toLexTriple {G : Type*} (x : G × (G × G)) : LexTriple G :=
  toLex (x.1, toLex x.2)

private def ofLexTriple {G : Type*} (x : LexTriple G) : G × (G × G) :=
  ((ofLex x).1, ((ofLex (ofLex x).2).1, (ofLex (ofLex x).2).2))

@[simp] private theorem ofLexTriple_toLexTriple {G : Type*} (x : G × (G × G)) :
    ofLexTriple (toLexTriple x) = x := rfl

@[simp] private theorem toLexTriple_ofLexTriple {G : Type*} (x : LexTriple G) :
    toLexTriple (ofLexTriple x) = x := by cases x; rfl

private def reps {G : Type*} [DecidableEq G] [Add G]
    (A B C : Finset G) (s : G) : Finset (LexTriple G) :=
  ((A.product (B.product C)).filter fun x => x.1 + x.2.1 + x.2.2 = s).image toLexTriple

private theorem mem_reps_iff {G : Type*} [DecidableEq G] [Add G]
    {A B C : Finset G} {s : G} {r : LexTriple G} :
    r ∈ reps A B C s ↔
      (ofLexTriple r).1 ∈ A ∧ (ofLexTriple r).2.1 ∈ B ∧
        (ofLexTriple r).2.2 ∈ C ∧
          (ofLexTriple r).1 + (ofLexTriple r).2.1 + (ofLexTriple r).2.2 = s := by
  constructor
  · intro hr
    rcases Finset.mem_image.1 hr with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.1 hx with ⟨hx, hsum⟩
    rcases Finset.mem_product.1 hx with ⟨ha, hbc⟩
    rcases Finset.mem_product.1 hbc with ⟨hb, hc⟩
    exact ⟨ha, hb, hc, hsum⟩
  · intro hr
    refine Finset.mem_image.2 ⟨ofLexTriple r, ?_, toLexTriple_ofLexTriple r⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨hr.1, Finset.mem_product.2 ⟨hr.2.1, hr.2.2.1⟩⟩, hr.2.2.2⟩

private theorem reps_nonempty {G : Type*} [DecidableEq G] [AddSemigroup G]
    {A B C : Finset G} {s : G} (hs : s ∈ A + B + C) : (reps A B C s).Nonempty := by
  rcases Finset.mem_add.1 hs with ⟨ab, hab, c, hc, habc⟩
  rcases Finset.mem_add.1 hab with ⟨a, ha, b, hb, hab⟩
  refine ⟨toLexTriple (a, (b, c)), mem_reps_iff.2 ⟨ha, hb, hc, ?_⟩⟩
  simp only [ofLexTriple_toLexTriple]
  rw [hab, habc]

private noncomputable def canonicalRep {G : Type*} [DecidableEq G] [AddSemigroup G]
    [LinearOrder G] [Inhabited G] (A B C : Finset G) (s : G) : LexTriple G :=
  if hs : s ∈ A + B + C then (reps A B C s).min' (reps_nonempty hs)
  else toLexTriple (default, (default, default))

private theorem canonicalRep_mem {G : Type*} [DecidableEq G] [AddSemigroup G]
    [LinearOrder G] [Inhabited G] {A B C : Finset G} {s : G} (hs : s ∈ A + B + C) :
    canonicalRep A B C s ∈ reps A B C s := by
  simp only [canonicalRep, dite_eq_left hs]
  exact Finset.min'_mem _ _

private theorem canonicalRep_le {G : Type*} [DecidableEq G] [AddSemigroup G]
    [LinearOrder G] [Inhabited G] {A B C : Finset G} {s : G} (hs : s ∈ A + B + C)
    {r : LexTriple G} (hr : r ∈ reps A B C s) : canonicalRep A B C s ≤ r := by
  simp only [canonicalRep, dite_eq_left hs]
  exact Finset.min'_le _ _ hr

private theorem card_sq_le_card_projections
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset (α × (β × γ))) :
    S.card ^ 2 ≤
      (S.image fun x => (x.1, x.2.1)).card *
        (S.image fun x => x.2).card *
          (S.image fun x => (x.1, x.2.2)).card := by
  let X := S.image fun x => x.1
  let P12 := S.image fun x => (x.1, x.2.1)
  let P23 := S.image fun x => x.2
  let P13 := S.image fun x => (x.1, x.2.2)
  let R (a : α) := S.filter fun x => x.1 = a
  let F12 (a : α) := P12.filter fun x => x.1 = a
  let F13 (a : α) := P13.filter fun x => x.1 = a
  have hR (a : α) : (R a).card ≤ (F12 a).card * (F13 a).card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn
      (fun x : α × (β × γ) => ((x.1, x.2.1), (x.1, x.2.2)))
    · intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.1 hx).1
      have hxa : x.1 = a := (Finset.mem_filter.1 hx).2
      rw [Finset.mem_coe, Finset.mem_product]
      constructor
      · exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x, hxS, rfl⟩, hxa⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x, hxS, rfl⟩, hxa⟩
    · intro x hx y hy hxy
      exact Prod.ext (congrArg (fun z => z.1.1) hxy)
        (Prod.ext (congrArg (fun z => z.1.2) hxy) (congrArg (fun z => z.2.2) hxy))
  have hD (a : α) : (R a).card ≤ P23.card := by
    apply Finset.card_le_card_of_injOn (fun x => x.2)
    · intro x hx
      simp only [Finset.mem_coe]
      exact Finset.mem_image.2 ⟨x, (Finset.mem_filter.1 hx).1, rfl⟩
    · intro x hx y hy hxy
      apply Prod.ext
      · exact (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm
      · exact hxy
  have hlocal (a : α) (_ha : a ∈ X) :
      (R a).card ^ 2 ≤ (F12 a).card * (P23.card * (F13 a).card) := by
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
      Nat.mul_le_mul (hR a) (hD a)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul X
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) hlocal
  have hS : S.card = ∑ a ∈ X, (R a).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    exact Finset.mem_image.2 ⟨x, hx, rfl⟩
  have h12 : P12.card = ∑ a ∈ X, (F12 a).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
    exact Finset.mem_image.2 ⟨y, hy, rfl⟩
  have h13 : P13.card = ∑ a ∈ X, (F13 a).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
    exact Finset.mem_image.2 ⟨y, hy, rfl⟩
  rw [← hS, ← h12, ← Finset.mul_sum, ← h13] at hcs
  simpa [P12, P23, P13, mul_assoc] using hcs

private theorem three_sumset_card_sq_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    [DecidableEq G] [Inhabited G] (A B C : Finset G) :
    ((A + B + C).card : ℕ) ^ 2 ≤ (A + B).card * (B + C).card * (C + A).card := by
  let T := A + B + C
  let f (s : G) := ofLexTriple (canonicalRep A B C s)
  let S := T.image f
  have hf (s : G) (hs : s ∈ T) :
      (f s).1 ∈ A ∧ (f s).2.1 ∈ B ∧ (f s).2.2 ∈ C ∧
        (f s).1 + (f s).2.1 + (f s).2.2 = s := by
    exact mem_reps_iff.1 (canonicalRep_mem (by simpa [T] using hs))
  have hcard : S.card = T.card := by
    apply (Finset.card_image_iff.mpr ?_)
    intro s hs t ht hst
    have hs' := (hf s hs).2.2.2
    have ht' := (hf t ht).2.2.2
    rw [hst] at hs'
    exact hs'.symm.trans ht'
  -- A competing triple bounds the first coordinate, then the second if the first is fixed.
  have hmin (s : G) (hs : s ∈ T) {a b c : G} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
      (hsum : a + b + c = s) : (f s).1 ≤ a ∧ ((f s).1 = a → (f s).2.1 ≤ b) := by
    have h := canonicalRep_le hs (r := toLexTriple (a, b, c))
      (mem_reps_iff.2 ⟨ha, hb, hc, hsum⟩)
    have hlex := Prod.Lex.le_iff'.1 h
    exact ⟨hlex.1, fun heq => (Prod.Lex.le_iff'.1 (hlex.2 heq)).1⟩
  -- For equal pair sums, comparing the first coordinates in both directions suffices:
  -- cancellation then gives equality of the second coordinates.
  have card_projection_le (p : G × G × G → G × G) (D : Finset G)
      (hmem : ∀ s ∈ T, (p (f s)).1 + (p (f s)).2 ∈ D)
      (hfirst : ∀ s ∈ T, ∀ t ∈ T, (p (f s)).1 + (p (f s)).2 = (p (f t)).1 + (p (f t)).2 →
        (p (f s)).1 ≤ (p (f t)).1) : (S.image p).card ≤ D.card := by
    unfold S
    rw [Finset.image_image]
    apply Finset.card_le_card_of_injOn (fun x => x.1 + x.2)
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      exact hmem s hs
    · intro x hx y hy hxy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
      change (p (f s)).1 + (p (f s)).2 = (p (f t)).1 + (p (f t)).2 at hxy
      have heq := le_antisymm (hfirst s hs t ht hxy) (hfirst t ht s hs hxy.symm)
      rw [heq] at hxy
      exact Prod.ext heq (add_left_cancel hxy)
  have h12 : (S.image fun x => (x.1, x.2.1)).card ≤ (A + B).card := by
    refine card_projection_le _ _ (fun s hs => Finset.add_mem_add (hf s hs).1 (hf s hs).2.1) ?_
    intro s hs t ht h
    change (f s).1 + (f s).2.1 = (f t).1 + (f t).2.1 at h
    refine (hmin s hs (hf t ht).1 (hf t ht).2.1 (hf s hs).2.2.1 ?_).1
    rw [← h, (hf s hs).2.2.2]
  have h23 : (S.image fun x => x.2).card ≤ (B + C).card := by
    refine card_projection_le _ _ (fun s hs => Finset.add_mem_add (hf s hs).2.1 (hf s hs).2.2.1) ?_
    intro s hs t ht h
    change (f s).2.1 + (f s).2.2 = (f t).2.1 + (f t).2.2 at h
    refine (hmin s hs (hf s hs).1 (hf t ht).2.1 (hf t ht).2.2.1 ?_).2 rfl
    rw [add_assoc, ← h, ← add_assoc, (hf s hs).2.2.2]
  have h13 : (S.image fun x => (x.1, x.2.2)).card ≤ (C + A).card := by
    rw [add_comm C A]
    refine card_projection_le _ _ (fun s hs => Finset.add_mem_add (hf s hs).1 (hf s hs).2.2.1) ?_
    intro s hs t ht h
    change (f s).1 + (f s).2.2 = (f t).1 + (f t).2.2 at h
    refine (hmin s hs (hf t ht).1 (hf s hs).2.1 (hf t ht).2.2.1 ?_).1
    rw [add_right_comm, ← h, add_right_comm, (hf s hs).2.2.2]
  have hproj := card_sq_le_card_projections S
  calc
    T.card ^ 2 = S.card ^ 2 := by rw [hcard]
    _ ≤ (S.image fun x => (x.1, x.2.1)).card *
        (S.image fun x => x.2).card * (S.image fun x => (x.1, x.2.2)).card := hproj
    _ ≤ (A + B).card * (B + C).card * (C + A).card :=
      Nat.mul_le_mul (Nat.mul_le_mul h12 h23) h13
    _ = (A + B).card * (B + C).card * (C + A).card := rfl

private theorem gyarmatiMatolcsiRuzsa_three_sumset_zmod_aux (p : ℕ) (hp : Nat.Prime p)
    (_hodd : Odd p) (A B C : Finset (ZMod p)) :
    ((A + B + C).card : ℕ) ^ 2 ≤ (A + B).card * (B + C).card * (C + A).card := by
  let ABC := A + B + C
  let AB := A + B
  let BC := B + C
  let CA := C + A
  change ABC.card ^ 2 ≤ AB.card * BC.card * CA.card
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let oldDecEq : DecidableEq (ZMod p) := inferInstance
  let ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ZMod p)
  let _ : LinearOrder (ZMod p) := LinearOrder.lift' e e.injective
  let _ : DecidableEq (ZMod p) := oldDecEq
  exact three_sumset_card_sq_le A B C

theorem gyarmatiMatolcsiRuzsa_three_sumset_zmod (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p)
    (A B C : Finset (ZMod p)) :
    ((A + B + C).card : ℕ) ^ 2 ≤ (A + B).card * (B + C).card * (C + A).card :=
  gyarmatiMatolcsiRuzsa_three_sumset_zmod_aux p hp hodd A B C

end MetaMathlibExt
