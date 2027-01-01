/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.KuroshSystem
import Mathlib.GroupTheory.Complement

/-!
# Kurosh system checks

In every Kurosh system the representatives of the right cosets form a right transversal, which
contains the representatives of the double cosets, and `1` represents the double coset `HG_α`.

The whole group has the system in which every representative is `1`. The trivial subgroup has the
system in which each element represents its own right coset, and the representative of `gG_α` is
`g` without its last syllable if that syllable lies in `G_α`, and `g` otherwise.
-/

open Monoid.CoprodI Monoid.CoprodI.Word

open scoped Pointwise

namespace MathlibExtTest.GroupTheory.KuroshSystem

variable {ι : Type*} {G : ι → Type*} [∀ α, Group (G α)]

open Classical in
private lemma equiv_one : equiv (1 : Monoid.CoprodI G) = empty :=
  equiv.eq_symm_apply.1 rfl

section Consequences

variable {H : Subgroup (Monoid.CoprodI G)} (K : KuroshSystem H) (α : ι)

-- `T_α` is a right transversal of `H`.
example : Subgroup.IsComplement (H : Set (Monoid.CoprodI G)) (Set.range (K.cosetRep α)) :=
  Subgroup.isComplement_range_right (K.mk_cosetRep α)

-- `D_α` contains exactly one element of each double coset.
example (d : DoubleCoset.Quotient (H : Set (Monoid.CoprodI G)) (of : G α →* _).range) :
    ∃! g, g ∈ Set.range (K.doubleCosetRep α) ∧ DoubleCoset.mk H (of : G α →* _).range g = d :=
  ⟨K.doubleCosetRep α d, ⟨⟨d, rfl⟩, K.mk_doubleCosetRep α d⟩, by
    rintro _ ⟨⟨e, rfl⟩, rfl⟩
    rw [K.mk_doubleCosetRep]⟩

-- `D_α ⊆ T_α`.
example : Set.range (K.doubleCosetRep α) ⊆ Set.range (K.cosetRep α) := by
  rintro _ ⟨d, rfl⟩
  exact ⟨_, K.cosetRep_eq_self α _ (by rw [K.mk_doubleCosetRep])⟩

-- An element of `G_α` other than `1` does not represent its double coset.
open Classical in
example (a : G α) : K.doubleCosetRep α (DoubleCoset.mk H _ (of a)) = 1 := by
  have h := K.length_doubleCosetRep_le α (of a) 1
    (DoubleCoset.mem_doubleCoset.2 ⟨1, H.one_mem, of a⁻¹, ⟨a⁻¹, rfl⟩, by simp⟩)
  rw [equiv_one, empty_toList, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at h
  exact equiv.injective ((Word.ext h).trans equiv_one.symm)

end Consequences

-- With no factors there is nothing to choose.
example [IsEmpty ι] (H : Subgroup (Monoid.CoprodI G)) : Nonempty (KuroshSystem H) :=
  ⟨by constructor <;> exact fun α => isEmptyElim α⟩

-- The whole group is its only right coset and its only double coset.
open Classical in
example : ∃ K : KuroshSystem (⊤ : Subgroup (Monoid.CoprodI G)),
    ∀ α c d, K.cosetRep α c = 1 ∧ K.doubleCosetRep α d = 1 :=
  ⟨{ cosetRep _ _ := 1
     doubleCosetRep _ _ := 1
     mk_cosetRep _ c := by
       induction c using Quotient.inductionOn
       exact Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.mem_top _))
     cosetRep_one _ := rfl
     mk_doubleCosetRep _ d := by
       induction d using Quotient.inductionOn with
       | h g => exact DoubleCoset.eq.2 ⟨g, Subgroup.mem_top _, 1, one_mem _, by simp⟩
     cosetRep_eq_self _ _ hg := hg
     doubleCosetRep_eq_one_or _ _ := .inl rfl
     cosetRep_mem _ _ _ _ hg := by
       rw [← hg]
       exact ⟨1, one_mem _, one_smul _ _⟩
     cosetRep_eq_self_of_ends _ _ _ hg _ := hg
     length_doubleCosetRep_le _ _ x _ := by
       rw [equiv_one]
       exact Nat.zero_le _ }, fun _ _ _ => ⟨rfl, rfl⟩⟩

section TrivialSubgroup

-- The reduced word of the inverse.
private def invWord (w : Word G) : Word G where
  toList := (w.toList.map fun l => ⟨l.1, l.2⁻¹⟩).reverse
  ne_one l hl := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
    exact inv_ne_one.2 (w.ne_one m hm)
  chain_ne := by
    rw [List.isChain_reverse, List.isChain_map]
    exact w.chain_ne.imp fun _ _ h => h.symm

private lemma prod_invWord (w : Word G) : (invWord w).prod = w.prod⁻¹ := by
  simp [prod, invWord, List.prod_inv_reverse, Function.comp_def]

private lemma getLast?_invWord (w : Word G) :
    (invWord w).toList.getLast?.map Sigma.fst = w.fstIdx := by
  simp [invWord, fstIdx, Function.comp_def]

private lemma length_invWord (w : Word G) : (invWord w).toList.length = w.toList.length := by
  simp [invWord]

open Classical in
private lemma equiv_inv (g : Monoid.CoprodI G) : equiv g⁻¹ = invWord (equiv g) :=
  equiv.eq_symm_apply.1 ((prod_invWord _).trans (congrArg _ (equiv.symm_apply_apply g))).symm

open Classical in
-- The element `g` without its last syllable if that syllable lies in `G_α`, and `g` otherwise.
private noncomputable def strip (α : ι) (g : Monoid.CoprodI G) : Monoid.CoprodI G :=
  (equivPair α (equiv g⁻¹)).tail.prod⁻¹

private lemma strip_mul_of (α : ι) (g : Monoid.CoprodI G) (a : G α) :
    strip α (g * of a) = strip α g := by
  classical
  have h : equiv (g * of a)⁻¹ = of a⁻¹ • equiv g⁻¹ := by
    rw [mul_inv_rev, ← map_inv]
    exact mul_smul (of a⁻¹) g⁻¹ (empty : Word G)
  rw [strip, h, equivPair_smul_same, strip]

private lemma exists_eq_strip_mul (α : ι) (g : Monoid.CoprodI G) :
    ∃ a : G α, g = strip α g * of a := by
  classical
  refine ⟨(equivPair α (equiv g⁻¹)).head⁻¹, ?_⟩
  rw [strip, map_inv (of : G α →* _), ← mul_inv_rev, ← prod_smul,
    equivPair_head_smul_equivPair_tail]
  exact (inv_eq_iff_eq_inv.2 (equiv.symm_apply_apply g⁻¹)).symm

open Classical in
private lemma equiv_strip (α : ι) (g : Monoid.CoprodI G) :
    equiv (strip α g) = invWord (equivPair α (equiv g⁻¹)).tail := by
  rw [strip, equiv_inv]
  exact congrArg _ (equiv.apply_symm_apply _)

open Classical in
private lemma getLast?_strip (α : ι) (g : Monoid.CoprodI G) :
    (equiv (strip α g)).toList.getLast?.map Sigma.fst ≠ some α := by
  rw [equiv_strip, getLast?_invWord]
  exact (equivPair α (equiv g⁻¹)).fstIdx_ne

open Classical in
private lemma strip_eq_self {α : ι} {g : Monoid.CoprodI G}
    (h : (equiv g).toList.getLast?.map Sigma.fst ≠ some α) : strip α g = g := by
  have e := getLast?_invWord (equiv g⁻¹)
  rw [← equiv_inv, inv_inv] at e
  rw [strip, equivPair_eq_of_fstIdx_ne (e ▸ h)]
  exact inv_eq_iff_eq_inv.2 (equiv.symm_apply_apply g⁻¹)

open Classical in
private lemma length_strip_le (α : ι) (g : Monoid.CoprodI G) :
    (equiv (strip α g)).toList.length ≤ (equiv g).toList.length := by
  have h (w : Word G) : (equivPair α w).tail.toList.length ≤ w.toList.length := by
    conv_rhs => rw [← (equivPair α).symm_apply_apply w, equivPair_symm, rcons]
    split_ifs
    · rfl
    · exact Nat.le_succ _
  rw [equiv_strip, length_invWord, ← length_invWord (equiv g), ← equiv_inv]
  exact h _

open Classical in
private noncomputable def trivialSystem : KuroshSystem (⊥ : Subgroup (Monoid.CoprodI G)) where
  cosetRep _ := Quotient.lift id fun a b h => by
    have := QuotientGroup.rightRel_apply.1 h
    rw [Subgroup.mem_bot, mul_inv_eq_one] at this
    exact this.symm
  doubleCosetRep α := Quotient.lift (strip α) fun a b h => by
    obtain ⟨_, rfl, _, ⟨c, rfl⟩, rfl⟩ := DoubleCoset.rel_iff.1 h
    rw [one_mul, strip_mul_of]
  mk_cosetRep _ c := by
    induction c using Quotient.inductionOn
    rfl
  cosetRep_one _ := rfl
  mk_doubleCosetRep α d := by
    induction d using Quotient.inductionOn with
    | h g =>
      obtain ⟨a, ha⟩ := exists_eq_strip_mul α g
      exact DoubleCoset.eq.2 ⟨1, rfl, of a, ⟨a, rfl⟩, by rw [one_mul]; exact ha⟩
  cosetRep_eq_self _ _ _ := rfl
  doubleCosetRep_eq_one_or α g := by
    have h := getLast?_strip α g
    cases hl : (equiv (strip α g)).toList.getLast? with
    | none =>
      exact .inl (equiv.injective
        ((Word.ext (List.getLast?_eq_none_iff.1 hl)).trans equiv_one.symm))
    | some l =>
      rw [hl] at h
      exact .inr ⟨l.1, fun e => h (congrArg some e), congrArg _ hl⟩
  cosetRep_mem α g x hx _ := by
    obtain ⟨_, rfl, _, ⟨a, rfl⟩, e⟩ :=
      DoubleCoset.mem_doubleCoset.1 (hx ⟨1, one_mem _, one_mul x⟩)
    rw [one_mul] at e
    exact ⟨of a, ⟨a, rfl⟩, e.symm⟩
  cosetRep_eq_self_of_ends _ _ _ _ _ := rfl
  length_doubleCosetRep_le α g x hx := by
    obtain ⟨_, rfl, _, ⟨a, rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
    rw [one_mul]
    exact (strip_mul_of α g a ▸ length_strip_le α (g * of a) :)

-- For `a ≠ 1` in `G_α`, `b` in `G_β` and `α ≠ β`, the double coset `abG_β` is represented by `a`,
-- which ends in the syllable `α`.
example {α β : ι} (hαβ : α ≠ β) {a : G α} (ha : a ≠ 1) (b : G β) :
    trivialSystem.doubleCosetRep β (DoubleCoset.mk ⊥ _ (of a * of b)) = of a := by
  classical
  have e : equiv (of a) = cons a (empty : Word G) (by simp [fstIdx]) ha :=
    equiv.eq_symm_apply.1 (by
      change of a = prod _
      rw [prod_cons, prod_empty, mul_one])
  refine (strip_mul_of β (of a) b).trans (strip_eq_self ?_)
  rw [e]
  simpa using hαβ

end TrivialSubgroup

end MathlibExtTest.GroupTheory.KuroshSystem
