/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

/-!
# Resident-key overlap between two bucket assignments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage and overwrite collisions, pp. 66–67. Vadhan describes bucket-indexed
dictionary storage. Independent choices of residents in two fixed directories and the full
interval of overlap counts are studied here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DualDirectoryResidentOverlap
open Finset
variable {I B C : Type*} [Fintype I] [Fintype B] [Fintype C] [DecidableEq I]

/-- **Common resident count.** Given arbitrary maps from the two bucket sets to the key set,
count the distinct keys in both images. No address or fibre condition is imposed here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage and overwrite collisions, pp. 66–67. Vadhan models dictionary storage
by a finite address table. This statistic compares which keys remain resident after two different
bucket assignments. -/
def overlap (l : B → I) (r : C → I) := ((univ.image l) ∩ (univ.image r)).card

omit [Fintype I] [DecidableEq I] in
private theorem extendRep {A : Type*} (f : I → A) (sf : Function.Surjective f) (S : Finset I)
    (inj : Set.InjOn f S) :
    ∃ l : A → I,Function.RightInverse l f ∧ ∀ i ∈ S,l (f i)=i := by
  classical
  let l := fun a ↦ if hi : ∃ i ∈ S,f i=a then hi.choose else (sf a).choose
  refine ⟨l,fun a ↦ ?_,?_⟩
  · dsimp only [l]; split_ifs with p; · exact p.choose_spec.2
    exact (sf a).choose_spec
  · intro i hi; have ex : ∃ j ∈ S,f j=f i := ⟨i,hi,rfl⟩; dsimp only [l]; rw [dite_eq_left ex]
    exact inj ex.choose_spec.1 hi ex.choose_spec.2
omit [Fintype I] in
private theorem injIm {A : Type*} [Fintype A] (f : I → A) (l : A → I)
    (ok : Function.RightInverse l f) :
    Set.InjOn f (↑(univ.image l) : Set I) := by
  intro i hi j hj e; obtain ⟨s,_,rfl⟩ := mem_image.mp hi; obtain ⟨t,_,rfl⟩ := mem_image.mp hj
  rw [ok,ok] at e; rw [e]
omit [Fintype I] in
private theorem countIm {A D : Type*} [Fintype A] [Fintype D] (u : A → I) (v : D → I)
    (inj : Function.Injective u) :
    overlap u v=(univ.filter (fun a ↦ u a ∈ univ.image v)).card := by
  symm; apply card_bij (fun a _ ↦ u a)
  · intro a h; exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),(mem_filter.mp h).2⟩
  · intro _ _ _ _ eq; exact inj eq
  · intro i hi; obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_inter.mp hi).1
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hi).2⟩,rfl⟩

omit [Fintype I] in
private theorem between {A D : Type*} [Fintype A] [Fintype D] (f : I → A) (l r : A → I) (v : D → I)
    (okl : Function.RightInverse l f) (okr : Function.RightInverse r f) k
    (low : overlap l v ≤ k) (high : k ≤ overlap r v) :
    ∃ u : A → I,Function.RightInverse u f ∧ overlap u v=k := by
  classical
  let good := fun x : A → I ↦ univ.filter (fun i ↦ x i ∈ univ.image v)
  have lsize := countIm l v okl.injective; have rsize := countIm r v okr.injective
  let More := good r \ good l
  have cap : k-(good l).card≤More.card := by
    change overlap l v=(good l).card at lsize; change overlap r v=(good r).card at rsize
    have b := le_card_sdiff (good l) (good r); dsimp [More]; omega
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq cap; let u := fun i ↦ if i ∈ T then r i else l i
  have valid : Function.RightInverse u f := fun i ↦ by
    dsimp [u]; split_ifs <;> first | apply okr | apply okl
  have eq : good u=good l ∪ T := by
    ext i; by_cases t : i ∈ T
    · have yes := (mem_sdiff.mp (sub t)).1; simpa [good,u,t] using (mem_filter.mp yes).2
    · simp [good,u,t]
  have dis : Disjoint (good l) T := by
    rw [disjoint_left]; intro i hi ti; exact (mem_sdiff.mp (sub ti)).2 hi
  refine ⟨u,valid,?_⟩; rw [countIm u v valid.injective]; change (good u).card=k
  rw [eq,card_union_of_disjoint dis,sz]; change overlap l v=(good l).card at lsize; omega

/-- **Maximum overlap, zero criterion and absence of gaps.** For a finite key set and two finite
directories, suppose every listed bucket has at least one key. At least $k$ common residents can be
achieved exactly when a $k$-set of keys has no repeated address in either directory. Zero overlap is
possible exactly when every collection of buckets from the two tagged directories has at least as
many candidate resident keys as buckets. Moreover every integer between two attained counts is
attained. Resident choices are free within each fiber; the statement does not assume one common
priority ordering of keys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage and overwrite collisions, pp. 66–67. Vadhan discusses dictionary
buckets and collisions. We prove the maximum overlap, the criterion for zero and the absence
of gaps.
-/
theorem counts [DecidableEq B] [DecidableEq C] (h : I → B) (g : I → C)
    (sur : Function.Surjective h) (sur' : Function.Surjective g) :
    let fits := fun (l : B → I) (r : C → I) ↦ Function.RightInverse l h ∧ Function.RightInverse r g
    let reach := fun k ↦ ∃ l r,fits l r ∧ overlap l r=k
    let menu := fun z : B ⊕ C ↦
      z.elim (fun b ↦ univ.filter (fun i ↦ h i=b)) (fun c ↦ univ.filter (fun i ↦ g i=c))
    (∀ k,(∃ m,k≤m ∧ reach m) ↔ ∃ S : Finset I,S.card=k ∧ Set.InjOn h S ∧ Set.InjOn g S) ∧
      (reach 0 ↔ ∀ X : Finset (B ⊕ C),X.card≤(X.biUnion menu).card) ∧
      ∀ a b k,reach a → reach b → a≤k → k≤b → reach k := by
  classical
  intro fits reach menu
  refine ⟨?_,?_,?_⟩
  · intro k; constructor
    · rintro ⟨m,km,l,r,⟨lh,rg⟩,rfl⟩; obtain ⟨S,sub,sz⟩ := exists_subset_card_eq km
      exact ⟨S,sz,(injIm h l lh).mono (sub.trans inter_subset_left),
        (injIm g r rg).mono (sub.trans inter_subset_right)⟩
    · rintro ⟨S,sz,ih,ig⟩; obtain ⟨l,lh,lS⟩ := extendRep h sur S ih
      obtain ⟨r,rg,rS⟩ := extendRep g sur' S ig
      refine ⟨overlap l r,sz ▸ card_le_card ?_,l,r,⟨lh,rg⟩,rfl⟩; intro i hi
      exact mem_inter.mpr ⟨mem_image.mpr ⟨h i,mem_univ _,lS i hi⟩,
        mem_image.mpr ⟨g i,mem_univ _,rS i hi⟩⟩
  · rw [Finset.all_card_le_biUnion_card_iff_existsInjective']; constructor
    · rintro ⟨l,r,⟨lh,rg⟩,z⟩; let v := Sum.elim l r; refine ⟨v,?_,?_⟩
      · have dis (a : B) (b : C) : l a≠r b := by
          intro e; have mem : l a ∈ (univ.image l) ∩ (univ.image r) := mem_inter.mpr
            ⟨mem_image_of_mem _ (mem_univ _),mem_image.mpr ⟨b,mem_univ _,e.symm⟩⟩
          rw [card_eq_zero.mp z] at mem; exact notMem_empty _ mem
        intro i j eq; cases i with
        | inl a => cases j with
          | inl b => exact congrArg Sum.inl (lh.injective eq)
          | inr b => exact False.elim (dis a b eq)
        | inr a => cases j with
          | inl b => exact False.elim (dis b a eq.symm)
          | inr b => exact congrArg Sum.inr (rg.injective eq)
      · intro s; cases s with
        | inl b => exact mem_filter.mpr ⟨mem_univ _,lh b⟩
        | inr c => exact mem_filter.mpr ⟨mem_univ _,rg c⟩
    · rintro ⟨v,inj,mem⟩; let l := fun b ↦ v (.inl b); let r := fun c ↦ v (.inr c)
      refine ⟨l,r,⟨fun b ↦ (mem_filter.mp (mem (.inl b))).2,
        fun c ↦ (mem_filter.mp (mem (.inr c))).2⟩,
        card_eq_zero.mpr ?_⟩
      apply eq_empty_iff_forall_notMem.mpr; intro i hi
      obtain ⟨s,_,eq⟩ := mem_image.mp (mem_inter.mp hi).1
      obtain ⟨t,_,et⟩ := mem_image.mp (mem_inter.mp hi).2
      have impossible := inj (eq.trans et.symm); cases impossible
  · intro a b k ⟨l,r,⟨lh,rg⟩,al⟩ ⟨L,R,⟨LH,RG⟩,bh⟩ low high
    by_cases cut : k≤overlap L r
    · obtain ⟨u,ok,sz⟩ := between h l L r lh LH k (al ▸ low) cut; exact ⟨u,r,⟨ok,rg⟩,sz⟩
    · have comm (u : B → I) (v : C → I) : overlap u v=overlap v u := by simp [overlap,inter_comm]
      obtain ⟨u,ok,sz⟩ := between g r R L rg RG k (by rw [← comm]; omega)
        (by rw [← comm,bh]; exact high)
      exact ⟨L,u,⟨LH,ok⟩,(comm _ _).trans sz⟩

end MathlibExt.Combinatorics.DualDirectoryResidentOverlap
