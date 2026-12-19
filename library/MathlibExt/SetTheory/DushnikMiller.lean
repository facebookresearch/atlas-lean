/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionRelation

import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Dushnik–Miller theorem

Every infinite cardinal satisfies the two-colour partition relation with targets
itself and `ℵ₀`. The proof constructs a countable clique or uses cardinal induction,
with a greedy construction at regular cardinals and bounded blocks at singular cardinals.

## References

* J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder,
  July 22, 2024 edition, Chapter 12, Theorem 12.58 (Dushnik, Miller).
-/

open Cardinal Set

namespace MetaMathlibExt

private theorem small_union.{u} {X I : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hI : #I < κ.ord.cof) (s : I → Set X)
    (hs : ∀ i, #(s i) < κ) : #(⋃ i, s i) < κ := by
  apply (mk_iUnion_le s).trans_lt
  exact mul_lt_of_lt hκ (hI.trans_le (Ordinal.cof_ord_le κ))
    (iSup_lt_of_lt_cof_ord hI hs)

private theorem large_sparse.{u} {X : Type u} (R : X → X → Prop)
    (hirr : ∀ x, ¬ R x x) {κ : Cardinal.{u}}
    (A : Set X) (hA : #A = κ)
    (hchain : ¬ ∃ f : ℕ → X, Function.Injective f ∧ ∀ i j, i < j → R (f i) (f j)) :
    ∃ B ⊆ A, #B = κ ∧ ∀ x ∈ B, #({y ∈ B | R x y}) < κ := by
  classical
  by_contra h
  have pick (S : {S : Set X // S ⊆ A ∧ #S = κ}) :
      ∃ x ∈ S.val, #({y ∈ S.val | R x y}) = κ := by
    have hn : ¬ ∀ x ∈ S.val, #({y ∈ S.val | R x y}) < κ :=
      fun hs ↦ h ⟨S.val, S.property.1, S.property.2, hs⟩
    obtain ⟨x, hx⟩ := not_forall.mp hn
    have hmem : x ∈ S.val := by
      by_contra hx'
      exact hx (fun hm ↦ (hx' hm).elim)
    refine ⟨x, hmem, le_antisymm ?_ (not_lt.mp (fun ht ↦ hx (fun _ ↦ ht)))⟩
    have hsub : {y ∈ S.val | R x y} ⊆ S.val := fun _ hy ↦ hy.1
    exact (mk_le_mk_of_subset hsub).trans_eq S.property.2
  let v (S : {S : Set X // S ⊆ A ∧ #S = κ}) : X := (pick S).choose
  have hv (S : {S : Set X // S ⊆ A ∧ #S = κ}) :
      v S ∈ S.val ∧ #({y ∈ S.val | R (v S) y}) = κ := (pick S).choose_spec
  let step (S : {S : Set X // S ⊆ A ∧ #S = κ}) :
      {S : Set X // S ⊆ A ∧ #S = κ} :=
    ⟨{y ∈ S.val | R (v S) y}, fun _ hy ↦ S.property.1 hy.1, (hv S).2⟩
  let seq : ℕ → {S : Set X // S ⊆ A ∧ #S = κ} :=
    fun n ↦ (step^[n]) ⟨A, subset_rfl, hA⟩
  have seq_succ (n : ℕ) : seq (n + 1) = step (seq n) :=
    Function.iterate_succ_apply' _ _ _
  have hanti : Antitone fun n ↦ (seq n).val := by
    apply antitone_nat_of_succ_le
    intro n
    rw [seq_succ]
    exact fun _ hy ↦ hy.1
  have hrel (i j : ℕ) (hij : i < j) : R (v (seq i)) (v (seq j)) := by
    have hm := hanti (Nat.succ_le_of_lt hij) (hv (seq j)).1
    change v (seq j) ∈ (seq (i + 1)).val at hm
    rw [seq_succ] at hm
    exact hm.2
  apply hchain
  refine ⟨fun n ↦ v (seq n), ?_, hrel⟩
  intro i j he
  change v (seq i) = v (seq j) at he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hirr _ (he ▸ hrel i j hij)
  · exact hirr _ (he ▸ hrel j i hji)

private theorem regular_independent.{u} {X : Type u} (R : X → X → Prop)
    (hsymm : ∀ x y, R x y → R y x) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (A : Set X) (hA : #A = κ) (hdeg : ∀ x ∈ A, #({y ∈ A | R x y}) < κ) :
    ∃ H ⊆ A, #H = κ ∧ H.Pairwise fun x y ↦ ¬ R x y := by
  classical
  let J := κ.ord.ToType
  have hJ : #J = κ := by simp [J]
  have hpred (i : J) : #(Iio i) < κ.ord.cof := by
    have hi := mk_Iio_lt i (by simp [J])
    simpa only [hJ, hκ.cof_ord] using hi
  have available (i : J) (p : ∀ j : J, j < i → A) :
      ∃ x ∈ A, ∀ j (hj : j < i), x ≠ (p j hj).val ∧ ¬ R (p j hj).val x := by
    let bad (j : Iio i) : Set X :=
      {(p j.val j.property).val} ∪ {y ∈ A | R (p j.val j.property).val y}
    have hb : #(⋃ j, bad j) < #A := by
      rw [hA]
      apply small_union hκ.aleph0_le (hpred i)
      intro j
      apply (mk_union_le _ _).trans_lt
      exact add_lt_of_lt hκ.aleph0_le (by simpa using hκ.nat_lt 1)
        (hdeg _ (p j.val j.property).property)
    obtain ⟨x, hx, hn⟩ := sdiff_nonempty_of_mk_lt_mk hb
    refine ⟨x, hx, fun j hj ↦ ?_⟩
    have hn' : x ∉ bad ⟨j, hj⟩ := fun hm ↦ hn (mem_iUnion.mpr ⟨⟨j, hj⟩, hm⟩)
    exact ⟨fun he ↦ hn' (Or.inl (mem_singleton_iff.mpr he)),
      fun hr ↦ hn' (Or.inr ⟨hx, hr⟩)⟩
  let step (i : J) (p : ∀ j : J, j < i → A) : A :=
    ⟨(available i p).choose, (available i p).choose_spec.1⟩
  let f : J → A := wellFounded_lt.fix step
  have hf (i j : J) (hji : j < i) :
      (f i).val ≠ (f j).val ∧ ¬ R (f j).val (f i).val := by
    change (wellFounded_lt.fix step i).val ≠ (f j).val ∧
      ¬ R (f j).val (wellFounded_lt.fix step i).val
    rw [WellFounded.fix_eq]
    exact (available i (fun j _ ↦ f j)).choose_spec.2 j hji
  have hinj : Function.Injective fun i ↦ (f i).val := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact (hf j i hij).1 he.symm
    · exact (hf i j hji).1 he
  refine ⟨range (fun i ↦ (f i).val), ?_, ?_, ?_⟩
  · rintro x ⟨i, rfl⟩
    exact (f i).property
  · simpa only [Cardinal.lift_id, hJ] using mk_range_eq_of_injective hinj
  · rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ hne hr
    have hij : i ≠ j := fun he ↦ hne (congrArg (fun i ↦ (f i).val) he)
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact (hf j i hij).2 hr
    · exact (hf i j hji).2 (hsymm _ _ hr)

private theorem cofinal_cardinals.{u} (κ : Cardinal.{u}) :
    ∃ b : κ.ord.cof.ord.ToType → Cardinal.{u}, (∀ i, b i < κ) ∧
      ∀ ν < κ, ∃ i, ν ≤ b i := by
  classical
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := κ.ord) rfl
  refine ⟨fun i ↦ (f i.toOrd).val.card, fun i ↦ ?_, fun ν hν ↦ ?_⟩
  · simpa only [Set.mem_Iio, Cardinal.lt_ord] using (f i.toOrd).property
  · obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hf.isCofinal_range
      ⟨ν.ord, by simpa only [Set.mem_Iio, Cardinal.ord_lt_ord] using hν⟩
    refine ⟨Ordinal.ToType.mk j, ?_⟩
    simpa [Ordinal.ToType.toOrd] using Ordinal.card_le_card hj

private theorem bounded_independent.{u} {X J : Type u} (R : X → X → Prop)
    {κ η : Cardinal.{u}} (hη : η.IsRegular) (hJ : #J < η)
    (b : J → Cardinal.{u}) (hb : ∀ i, b i < κ) (hcof : ∀ ν < κ, ∃ i, ν ≤ b i)
    (A S : Set X) (hS : S ⊆ A) (hcard : #S = κ)
    (hdeg : ∀ x ∈ A, #({y ∈ A | R x y}) < κ) (hηκ : η < κ)
    (ih : ∀ T ⊆ A, #T = η → ∃ H ⊆ T, #H = η ∧ H.Pairwise fun x y ↦ ¬ R x y) :
    ∃ H ⊆ S, #H = η ∧ H.Pairwise (fun x y ↦ ¬ R x y) ∧
      ∃ μ < κ, ∀ x ∈ H, #({y ∈ A | R x y}) ≤ μ := by
  classical
  let D (i : J) : Set X := {x ∈ S | #({y ∈ A | R x y}) ≤ b i}
  have hcover : (⋃ i, D i) = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hx⟩
      exact hx.1
    · intro hx
      obtain ⟨i, hi⟩ := hcof _ (hdeg x (hS hx))
      exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hlarge : ∃ i, η ≤ #(D i) := by
    by_contra hn
    have hsmall : ∀ i, #(D i) < η := fun i ↦ not_le.mp (fun hi ↦ hn ⟨i, hi⟩)
    have hh := (card_iUnion_lt_iff_forall_of_isRegular hη hJ).mpr hsmall
    rw [hcover, hcard] at hh
    exact (hηκ.trans hh).false
  obtain ⟨i, hi⟩ := hlarge
  obtain ⟨T, hT, hTc⟩ := le_mk_iff_exists_subset.mp hi
  obtain ⟨H, hH, hHc, hHp⟩ := ih T (fun x hx ↦ hS (hT hx).1) hTc
  exact ⟨H, fun x hx ↦ (hT (hH hx)).1, hHc, hHp,
    b i, hb i, fun x hx ↦ (hT (hH hx)).2⟩

private theorem singular_independent.{u} {X : Type u} (R : X → X → Prop)
    (hsymm : ∀ x y, R x y → R y x) {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (A : Set X) (hA : #A = κ) (hdeg : ∀ x ∈ A, #({y ∈ A | R x y}) < κ)
    (ih : ∀ η < κ, ℵ₀ ≤ η → ∀ T ⊆ A, #T = η →
      ∃ H ⊆ T, #H = η ∧ H.Pairwise fun x y ↦ ¬ R x y) :
    ∃ H ⊆ A, #H = κ ∧ H.Pairwise fun x y ↦ ¬ R x y := by
  classical
  let J := κ.ord.cof.ord.ToType
  have hJ : #J = κ.ord.cof := by simp [J]
  have hcf : ℵ₀ ≤ κ.ord.cof :=
    Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr
      (Cardinal.isSuccLimit_ord hκ.aleph0_le))
  obtain ⟨b, hb, hcof⟩ := cofinal_cardinals κ
  let η (i : J) := Order.succ (max κ.ord.cof (b i))
  have hηκ (i : J) : η i < κ :=
    hκ.isSuccLimit.succ_lt (max_lt hκ.cof_ord_lt (hb i))
  have hηreg (i : J) : (η i).IsRegular :=
    isRegular_succ (hcf.trans (le_max_left _ _))
  have hJη (i : J) : #J < η i := by
    rw [hJ]
    exact (le_max_left _ _).trans_lt (Order.lt_succ _)
  have hpred (i : J) : #(Iio i) < κ.ord.cof := by
    have hi := mk_Iio_lt i (by simp [J])
    simpa only [hJ] using hi
  let Block := {B : Set X // B ⊆ A ∧ #B < κ ∧
    B.Pairwise (fun x y ↦ ¬ R x y) ∧ ∃ μ < κ, ∀ x ∈ B, #({y ∈ A | R x y}) ≤ μ}
  let bad (B : Block) : Set X := B.val ∪ ⋃ x : B.val, {y ∈ A | R x.val y}
  have hbad (B : Block) : #(bad B) < κ := by
    obtain ⟨μ, hμ, hd⟩ := B.property.2.2.2
    apply (mk_union_le _ _).trans_lt
    apply add_lt_of_lt hκ.aleph0_le B.property.2.1
    apply (mk_iUnion_le _).trans_lt
    apply (mul_le_mul' le_rfl (ciSup_le' fun x : B.val ↦ hd x.val x.property)).trans_lt
    exact mul_lt_of_lt hκ.aleph0_le B.property.2.1 hμ
  have available (i : J) (p : ∀ j : J, j < i → Block) :
      ∃ H : Set X, H ⊆ A ∧ #H = η i ∧ H.Pairwise (fun x y ↦ ¬ R x y) ∧
        (∃ μ < κ, ∀ x ∈ H, #({y ∈ A | R x y}) ≤ μ) ∧
        ∀ j (hj : j < i), ∀ x ∈ H, x ∉ bad (p j hj) := by
    let U : Set X := ⋃ j : Iio i, bad (p j.val j.property)
    have hU : #U < #A := by
      rw [hA]
      exact small_union hκ.aleph0_le (hpred i) _ (fun j ↦ hbad _)
    have hAi : A.Infinite := aleph0_le_mk_set.mp (hA.symm ▸ hκ.aleph0_le)
    have hAc : #(A \ U : Set X) = κ := (mk_sdiff_eq_left hAi hU).trans hA
    obtain ⟨H, hH, hHc, hHp, hHd⟩ := bounded_independent R (hηreg i) (hJη i)
      b hb hcof A (A \ U) sdiff_subset hAc hdeg (hηκ i)
      (fun T hT hTc ↦ ih (η i) (hηκ i) (hηreg i).aleph0_le T hT hTc)
    refine ⟨H, fun x hx ↦ (hH hx).1, hHc, hHp, hHd, fun j hj x hx hm ↦ ?_⟩
    exact (hH hx).2 (mem_iUnion.mpr ⟨⟨j, hj⟩, hm⟩)
  let step (i : J) (p : ∀ j : J, j < i → Block) : Block :=
    ⟨(available i p).choose, (available i p).choose_spec.1,
      by rw [(available i p).choose_spec.2.1]; exact hηκ i,
      (available i p).choose_spec.2.2.1, (available i p).choose_spec.2.2.2.1⟩
  let f : J → Block := wellFounded_lt.fix step
  have hf (i : J) : #(f i).val = η i ∧
      ∀ j (hj : j < i), ∀ x ∈ (f i).val, x ∉ bad (f j) := by
    change #(wellFounded_lt.fix step i).val = η i ∧
      ∀ j (hj : j < i), ∀ x ∈ (wellFounded_lt.fix step i).val, x ∉ bad (f j)
    rw [WellFounded.fix_eq]
    exact ⟨(available i (fun j _ ↦ f j)).choose_spec.2.1,
      (available i (fun j _ ↦ f j)).choose_spec.2.2.2.2⟩
  let H : Set X := ⋃ i, (f i).val
  have hHA : H ⊆ A := iUnion_subset fun i ↦ (f i).property.1
  refine ⟨H, hHA, le_antisymm ((mk_le_mk_of_subset hHA).trans_eq hA) ?_, ?_⟩
  · by_contra hn
    have hlt : #H < κ := not_le.mp hn
    obtain ⟨i, hi⟩ := hcof (Order.succ #H) (hκ.isSuccLimit.succ_lt hlt)
    have hbig : #H < η i := (Order.lt_succ _).trans_le
      (hi.trans ((le_max_right _ _).trans (Order.le_succ _)))
    have hsmall : η i ≤ #H := by
      rw [← (hf i).1]
      exact mk_le_mk_of_subset (subset_iUnion (fun j ↦ (f j).val) i)
    exact hbig.not_ge hsmall
  · intro x hx y hy hne hr
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hf j).2 i hij y hj (Or.inr (mem_iUnion.mpr ⟨⟨x, hi⟩, (f j).property.1 hj, hr⟩))
    · subst j
      exact (f i).property.2.2.1 hi hj hne hr
    · exact (hf i).2 j hji x hi (Or.inr (mem_iUnion.mpr
        ⟨⟨y, hj⟩, (f i).property.1 hi, hsymm _ _ hr⟩))

private theorem no_chain_independent.{u} {X : Type u} (R : X → X → Prop)
    (hsymm : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hchain : ¬ ∃ f : ℕ → X, Function.Injective f ∧ ∀ i j, i < j → R (f i) (f j))
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (A : Set X) (hA : #A = κ) :
    ∃ H ⊆ A, #H = κ ∧ H.Pairwise fun x y ↦ ¬ R x y := by
  classical
  induction κ using WellFoundedLT.induction generalizing A with | ind κ ih =>
  obtain ⟨B, hBA, hB, hdeg⟩ := large_sparse R hirr A hA hchain
  have hH : ∃ H ⊆ B, #H = κ ∧ H.Pairwise fun x y ↦ ¬ R x y := by
    rcases isRegular_or_isSingular hκ with hreg | hsing
    · exact regular_independent R hsymm hreg B hB hdeg
    · apply singular_independent R hsymm hsing B hB hdeg
      intro η hη hηinf T _ hTc
      exact ih η hη hηinf T hTc
  obtain ⟨H, hHB, hHc, hHp⟩ := hH
  exact ⟨H, hHB.trans hBA, hHc, hHp⟩

/-- **Dushnik–Miller theorem.** Every infinite cardinal `κ` satisfies `κ → (κ, ℵ₀)²`:
every two-colouring of its two-element subsets has either a homogeneous subset of
cardinality `κ` in colour `0`, or one of cardinality `ℵ₀` in colour `1`. Colours are
identified with their ordinal indices using `Ordinal.ToType.toOrd`.

Source: J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder,
July 22, 2024 edition, Chapter 12, Theorem 12.58 (Dushnik, Miller). -/
public theorem dushnik_miller.{u} (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    PartitionRelation κ 2 2
      (fun a ↦ if (Ordinal.ToType.toOrd a).val = 0 then κ else ℵ₀)
 := by
  classical
  let C := (2 : Cardinal.{u}).ord.ToType
  let a₀ : C := Ordinal.ToType.mk ⟨0, by simp⟩
  let a₁ : C := Ordinal.ToType.mk ⟨1, by simp⟩
  have hzero : (Ordinal.ToType.toOrd a₀).val = 0 := by simp [a₀, Ordinal.ToType.toOrd]
  have hone : (Ordinal.ToType.toOrd a₁).val = 1 := by simp [a₁, Ordinal.ToType.toOrd]
  have hcol (a : C) : a = a₀ ∨ a = a₁ := by
    have ha : (Ordinal.ToType.toOrd a).val < 2 := by simpa using a.toOrd.property
    have ha' : (Ordinal.ToType.toOrd a).val = 0 ∨ (Ordinal.ToType.toOrd a).val = 1 := by
      have hle : (Ordinal.ToType.toOrd a).val ≤ 1 := by simpa using ha
      rcases lt_or_eq_of_le hle with hlt | he
      · exact Or.inl (by simpa using hlt)
      · exact Or.inr he
    rcases ha' with ha' | ha'
    · exact Or.inl (Ordinal.ToType.mk.symm.injective (Subtype.ext (ha'.trans hzero.symm)))
    · exact Or.inr (Ordinal.ToType.mk.symm.injective (Subtype.ext (ha'.trans hone.symm)))
  refine ⟨by simp, fun a ↦ ?_, fun c ↦ ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨one_le_two, natCast_le_aleph0.trans hκ, le_rfl⟩
    · exact ⟨one_le_two, natCast_le_aleph0, hκ⟩
  · let X := κ.ord.ToType
    let pair (x y : X) (hxy : x ≠ y) : {s : Set X // #s = 2} :=
      ⟨{x, y}, by simp [hxy, one_add_one_eq_two]⟩
    let R (x y : X) : Prop := ∃ hxy : x ≠ y, c (pair x y hxy) = a₁
    have hsymm (x y : X) : R x y → R y x := by
      rintro ⟨hxy, hc⟩
      refine ⟨hxy.symm, ?_⟩
      apply Eq.trans _ hc
      apply congrArg c
      apply Subtype.ext
      exact Set.pair_comm y x
    have hirr (x : X) : ¬ R x x := by
      rintro ⟨hx, _⟩
      exact hx rfl
    have finish (a : C) (H : Set X) (hH : #H =
        if a.toOrd.val = 0 then κ else ℵ₀)
        (hp : H.Pairwise fun x y ↦ ∀ hxy : x ≠ y, c (pair x y hxy) = a) :
        ∃ (a : C) (H : Set X), #H =
          (if a.toOrd.val = 0 then κ else ℵ₀) ∧
          ∀ s : {s : Set X // #s = 2}, s.val ⊆ H → c s = a := by
      refine ⟨a, H, hH, fun s hs ↦ ?_⟩
      have hn : s.val.ncard = 2 := by
        simpa only [Cardinal.toNat_mk, Nat.card_coe_set_eq, Cardinal.toNat_ofNat] using
          congrArg Cardinal.toNat s.property
      obtain ⟨x, y, hxy, he⟩ := Set.ncard_eq_two.mp hn
      have hx : x ∈ s.val := he ▸ mem_insert x {y}
      have hy : y ∈ s.val := he ▸ mem_insert_of_mem x (mem_singleton y)
      have he' : s = pair x y hxy := Subtype.ext he
      simpa only [he'] using hp (hs hx) (hs hy) hxy hxy
    by_cases hchain : ∃ f : ℕ → X, Function.Injective f ∧ ∀ i j, i < j → R (f i) (f j)
    · obtain ⟨f, hfi, hfr⟩ := hchain
      have hH : #(range f) = (ℵ₀ : Cardinal.{u}) := by
        simpa using mk_range_eq_of_injective hfi
      apply finish a₁ (range f) (by simpa only [hone, ite_false, one_ne_zero] using hH)
      rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ hne hxy
      have hij : i ≠ j := fun he ↦ hne (congrArg f he)
      have hr : R (f i) (f j) := by
        rcases lt_or_gt_of_ne hij with hij | hji
        · exact hfr i j hij
        · exact hsymm _ _ (hfr j i hji)
      exact hr.choose_spec
    · obtain ⟨H, _, hH, hp⟩ := no_chain_independent R hsymm hirr hchain κ hκ
        univ (by simp [X])
      apply finish a₀ H (by simpa only [hzero, ite_true] using hH)
      intro x hx y hy hne hxy
      rcases hcol (c (pair x y hxy)) with hc | hc
      · exact hc
      · exact (hp hx hy hne ⟨hxy, hc⟩).elim

end MetaMathlibExt
