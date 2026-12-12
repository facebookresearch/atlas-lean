/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Common reports under symbol-specific substitution quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate substitutions and common reports, pp. 132–134. Vadhan studies substitution
distance and common received words. The source-symbol capacities are given; the characterization
of common reports by the full family of rectangle bounds is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SymbolQuotaConfusionRectangles
open Finset
variable {I A : Type*} [Fintype I] [DecidableEq A]

/-- **Misread positions charged to one original symbol.** Count only errors made on
positions whose source symbol is the specified letter, irrespective of the replacement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate substitutions and common reports, pp. 132–134. Vadhan counts altered word
coordinates. The original-symbol charge is defined here. -/
def bill (x z : I → A) (a : A) := (univ.filter (fun i ↦ x i=a ∧ z i≠x i)).card

private theorem assign {K B : Type*} [Fintype K] [DecidableEq B]
    (M : K → Finset B) (q : B → ℕ) :
    (∃ f : K → B,(∀ i,f i ∈ M i) ∧ ∀ b,(univ.filter (fun i ↦ f i=b)).card≤q b) ↔
      ∀ S : Finset B,(univ.filter (fun i ↦ M i ⊆ S)).card≤∑ b ∈ S,q b := by
  classical
  let slots := fun S : Finset B ↦ S.sigma (fun b ↦ (univ : Finset (Fin (q b))))
  have card S : (slots S).card=∑ b ∈ S,q b := by simp [slots,card_sigma]
  constructor
  · rintro ⟨f,valid,bounds⟩ S
    have sub : univ.filter (fun i ↦ M i ⊆ S) ⊆ univ.filter (fun i ↦ f i∈S) := by
      intro i h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2 (valid i)⟩
    have count := sum_card_fiberwise_eq_card_filter (univ : Finset K) S f
    exact (card_le_card sub).trans (count ▸ sum_le_sum (fun b _ ↦ bounds b))
  · intro rect
    have hall (T : Finset K) : T.card≤(T.biUnion (fun i ↦ slots (M i))).card := by
      let N := T.biUnion M; have sides : T.biUnion (fun i ↦ slots (M i))=slots N := by
        ext j; simp [slots,N]
      rw [sides,card]; apply (card_le_card (t := univ.filter (fun i ↦ M i ⊆ N)) ?_).trans (rect N)
      intro i hi; exact mem_filter.mpr ⟨mem_univ _,fun a ha ↦ mem_biUnion.mpr ⟨i,hi,ha⟩⟩
    obtain ⟨g,inj,valid⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp hall
    refine ⟨fun i ↦ (g i).1,fun i ↦ (mem_sigma.mp (valid i)).1,?_⟩; intro b
    let V := univ.filter (fun i ↦ (g i).1=b); let box := slots {b}
    have le : V.card≤box.card := card_le_card_of_injOn g
      (fun i hi ↦ mem_sigma.mpr ⟨by simpa using (mem_filter.mp hi).2,mem_univ _⟩) inj.injOn
    simpa [box,card] using le

/-- **Two symbol-budget balls intersect exactly at the rectangle bounds.** Given two
finite words on a finite alphabet, let each candidate have its own nonnegative integer quota
for errors at each original letter. In any pair of menus of left and right letters, count
mismatches landing in their rectangle. A common report exists exactly when every such count
is covered by the sum of the left-menu and right-menu quotas. This includes zero capacities
and repeated mismatches of the same two symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate substitutions and common reports, pp. 132–134. Vadhan asks whether a report lies
inside substitution balls. The per-symbol quotas are given; the rectangle criterion is proved
here. -/
theorem common (x y : I → A) (l r : A → ℕ) :
    (∃ z, (∀ a,bill x z a≤l a) ∧ ∀ a,bill y z a≤r a) ↔ ∀ L R : Finset A,
      (univ.filter (fun i ↦ x i≠y i ∧ x i∈L ∧ y i∈R)).card≤(∑ a ∈ L,l a)+∑ a ∈ R,r a := by
  classical
  let D := univ.filter (fun i ↦ x i≠y i)
  let M := fun i : D ↦ ({Sum.inl (x i.val),Sum.inr (y i.val)} : Finset (A ⊕ A))
  let q := Sum.elim l r
  have ct (f : I → Prop) [DecidablePred f] : (univ.filter (fun i : D ↦ f i.val)).card=
      (univ.filter (fun i ↦ x i≠y i ∧ f i)).card := by
    rw [card_filter]; rw [show (∑ i : D,if f i.val then 1 else 0)=
      ∑ i ∈ D,if f i then 1 else 0 from sum_attach D (fun i ↦ if f i then 1 else (0:ℕ))]
    rw [← sum_filter]; simp [D,filter_filter]
  have rect : (∀ S : Finset (A ⊕ A),(univ.filter (fun i : D ↦ M i ⊆ S)).card≤∑ b ∈ S,q b) ↔
      ∀ L R : Finset A,(univ.filter (fun i ↦ x i≠y i ∧ x i∈L ∧ y i∈R)).card≤
        (∑ a ∈ L,l a)+∑ a ∈ R,r a := by
    let combine := fun L R : Finset A ↦ L.disjSum R
    have calcR L R : (univ.filter (fun i : D ↦ M i ⊆ combine L R)).card=
        (univ.filter (fun i ↦ x i≠y i ∧ x i∈L ∧ y i∈R)).card := by
      rw [← ct]; congr 1; ext i; simp [M,combine,insert_subset_iff]
    have budgets L R : (∑ b ∈ combine L R,q b)=(∑ a ∈ L,l a)+∑ a ∈ R,r a := by
      simp [combine,q,sum_disjSum]
    constructor
    · intro h L R; rw [← calcR,← budgets]; exact h _
    · intro h S; rw [← toLeft_disjSum_toRight (u := S)]
      exact (calcR _ _).trans_le ((h _ _).trans_eq (budgets _ _).symm)
  rw [← rect,← assign M q]; constructor
  · rintro ⟨z,bx,byy⟩
    let f := fun i : D ↦ if z i.val=x i.val then Sum.inr (y i.val) else Sum.inl (x i.val)
    refine ⟨f,fun i ↦ by dsimp [f,M]; split_ifs <;> simp,?_⟩
    intro b; cases b with
    | inl a =>
      apply le_trans _ (bx a); apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro i hi; have hit := (mem_filter.mp hi).2; dsimp [f] at hit
      split_ifs at hit; simp_all [bill]
    | inr a =>
      apply le_trans _ (byy a)
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro i hi; have hit := (mem_filter.mp hi).2; have ne := (mem_filter.mp i.property).2
      dsimp [f] at hit
      split_ifs at hit; simp_all [bill]
  · rintro ⟨f,ok,cap⟩
    let z := fun i ↦ if h : i∈D then if (f ⟨i,h⟩).isLeft then y i else x i else x i
    have left i (h : z i≠x i) : ∃ t : D,t.val=i ∧ f t=Sum.inl (x i) := by
      by_cases hi : i∈D
      · refine ⟨⟨i,hi⟩,rfl,?_⟩
        have v : f ⟨i,hi⟩=Sum.inl (x i) ∨ f ⟨i,hi⟩=Sum.inr (y i) := by
          simpa [M] using ok ⟨i,hi⟩
        rcases v with e|e; · exact e
        simp [z,hi,e] at h
      · simp [z,hi] at h
    have right i (h : z i≠y i) : ∃ t : D,t.val=i ∧ f t=Sum.inr (y i) := by
      by_cases hi : i∈D
      · refine ⟨⟨i,hi⟩,rfl,?_⟩
        have v : f ⟨i,hi⟩=Sum.inl (x i) ∨ f ⟨i,hi⟩=Sum.inr (y i) := by
          simpa [M] using ok ⟨i,hi⟩
        rcases v with e|e; · simp [z,hi,e] at h
        exact e
      · have eq : x i=y i := by simpa [D] using hi
        simp [z,hi,eq] at h
    have bound (w : I → A) (tag : A → A ⊕ A) (a : A)
        (lift : ∀ i,z i≠w i → ∃ t : D,t.val=i ∧ f t=tag (w i)) : bill w z a≤q (tag a) := by
      let E := univ.filter (fun i ↦ w i=a ∧ z i≠w i)
      let T := univ.filter (fun i : D ↦ f i=tag a)
      have ex (i : E) := lift i.val (mem_filter.mp i.property).2.2
      let g : E → T := fun i ↦ ⟨(ex i).choose,mem_filter.mpr ⟨mem_univ _,
        (ex i).choose_spec.2.trans (congrArg tag (mem_filter.mp i.property).2.1)⟩⟩
      have inj : Function.Injective g := by
        intro i j eq; apply Subtype.ext
        exact (ex i).choose_spec.1.symm.trans
          ((congrArg (fun t : T ↦ t.val.val) eq).trans (ex j).choose_spec.1)
      exact (card_le_card_of_injective inj).trans (cap _)
    exact ⟨z,fun a ↦ bound x Sum.inl a left,fun a ↦ bound y Sum.inr a right⟩

end MathlibExt.InformationTheory.SymbolQuotaConfusionRectangles
