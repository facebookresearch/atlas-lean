/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # One-tick transitions whose square retracts onto roots -/

@[expose] public section
namespace RootFiber
open Finset

/-- **A nonroot row chooses the partnered root or a named nonroot in its sector.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
successor tables. The sector representation is local. Defined here. -/
abbrev Table {R : Type*} (A : R → Type*) (partner : R → R) :=
  (r : R) → A r → Option (A (partner r))

/-- **Count unary square roots with specified shallow populations in each sector.**
A sector has one distinguished root and a finite set of other states. A root moves
to the root of its specified partner sector; a nonroot moves into that same sector,
either directly to its root or to a nonroot. Two ticks must send every state back
to its own root. Only the number, not the names, of direct movers is supplied for
each sector. A proposed root map that does not square to the identity is infeasible.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The two-step table census is local. Proved here. -/
theorem census {R : Type*} [Fintype R] [DecidableEq R] (A : R → Type*) [∀ r, Fintype (A r)]
    (partner : R → R) (k : R → Nat) :
    let shallow := fun (f : Table A partner) (r : R) => univ.filter (fun i => f r i=none)
    let ok := fun f : Table A partner => (∀ r,partner (partner r)=r) ∧
      (∀ r,(shallow f r).card=k r) ∧ ∀ r i j,f r i=some j → f (partner r) j=none
    Nat.card {f : Table A partner // ok f}=if ∀ r,partner (partner r)=r then
      ∏ r,(Fintype.card (A r)).choose (k r)*(k (partner r))^(Fintype.card (A r)-k r) else 0 := by
  classical
  intro shallow ok
  by_cases invol : ∀ r,partner (partner r)=r
  · simp only [invol]
    let S := Fintype.piFinset (fun r => (univ : Finset (A r)).powersetCard (k r))
    let menu := fun (s : (r : R) → Finset (A r)) r (i : A r) =>
      if i ∈ s r then ({none} : Finset (Option (A (partner r)))) else (s (partner r)).image some
    let W := fun s => Fintype.piFinset (fun r => Fintype.piFinset (menu s r))
    have rules s (f : Table A partner) : f ∈ W s ↔ ∀ r i,
        (f r i=none ↔ i ∈ s r) ∧ (∀ j,f r i=some j → j ∈ s (partner r)) := by
      change (f ∈ Fintype.piFinset (fun r => Fintype.piFinset (menu s r))) ↔ _
      rw [Fintype.mem_piFinset]; apply forall_congr'; intro r
      rw [Fintype.mem_piFinset]; apply forall_congr'; intro i
      by_cases m : i ∈ s r <;> cases e : f r i <;> simp [menu,m]
    have recover s (f : Table A partner) (mem : f ∈ W s) : shallow f=s := by
      funext r; ext i; simp only [shallow,mem_filter,mem_univ,true_and]
      exact ((rules ..).1 mem r i).1
    have split (f : Table A partner) : f ∈ S.biUnion W ↔ ok f := by
      constructor
      · intro m; obtain ⟨s,sm,fm⟩ := mem_biUnion.mp m
        have e := recover _ _ fm; refine ⟨invol,?_,?_⟩
        · intro r; rw [e]; exact (mem_powersetCard.mp (Fintype.mem_piFinset.mp sm r)).2
        · intro r i j fj; exact ((rules ..).1 fm _ j).1.mpr (((rules ..).1 fm r i).2 j fj)
      · rintro ⟨_,sz,step⟩; apply mem_biUnion.mpr; refine ⟨shallow f,?_,(rules ..).2 ?_⟩
        · exact Fintype.mem_piFinset.mpr (fun r => mem_powersetCard.mpr ⟨subset_univ _,sz r⟩)
        · intro r i; simp only [shallow,mem_filter,mem_univ,true_and]; exact step r i
    have dis : (↑S : Set ((r : R) → Finset (A r))).PairwiseDisjoint W := by
      intro s _ t _ ne; apply disjoint_left.mpr; intro f fs ft
      exact ne ((recover _ _ fs).symm.trans (recover _ _ ft))
    have number s (mem : s ∈ S) : (W s).card=∏ r,(k (partner r))^(Fintype.card (A r)-k r) := by
      have sz r := (mem_powersetCard.mp (Fintype.mem_piFinset.mp mem r)).2
      rw [Fintype.card_piFinset]; apply prod_congr rfl; intro r _
      rw [Fintype.card_piFinset]; simp only [menu,apply_ite Finset.card,card_singleton,
        card_image_of_injective _ (Option.some_injective _),sz,prod_ite,prod_const_one,
        one_mul,prod_const]
      congr 1; have e := card_filter_add_card_filter_not (s:=univ) (fun i : A r => i ∈ s r)
      simp only [filter_mem_eq_inter,univ_inter,card_univ,sz] at e; omega
    have equiv : {f : Table A partner // ok f} ≃ ↥(S.biUnion W) :=
      Equiv.subtypeEquivRight (fun f => (split f).symm)
    rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe,card_biUnion dis,
      sum_const_nat number,prod_mul_distrib]; simp [S,Fintype.card_piFinset,card_powersetCard]
  · have : IsEmpty {f : Table A partner // ok f} := ⟨fun x => invol x.2.1⟩
    simp [invol]

/-- **Without a prescribed pairing, empty shallow sectors can force roots to be exchanged.**
With finitely many sectors, each of finite size, suppose each shallow population fits its sector.
A sector with at least one nonroot and no shallow nonroot must borrow a partner with a
nonempty set of nonroots, all shallow. Such donors
cannot be shared. Enough donors suffice, and the minimum number of roots moved by
any admissible pairing is twice the number of borrowing sectors. Here an admissible
pairing means one admitting the two-tick transition tables counted above.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic transitions. The obstruction and minimum moved-root count are local. Proved
here. -/
theorem pairing {R : Type*} [Fintype R] [DecidableEq R] (A : R → Type*) [∀ r, Fintype (A r)]
    (k : R → Nat) (cap : ∀ r, k r ≤ Fintype.card (A r)) :
    let n := fun r => Fintype.card (A r)
    let N := univ.filter (fun r => k r=0 ∧ 0 < n r)
    let D := univ.filter (fun r => 0 < k r ∧ n r=k r)
    let admits := fun p : R → R => (∀ r,p (p r)=r) ∧ ∃ f : Table A p,
      (∀ r,(univ.filter (fun i => f r i=none)).card=k r) ∧
        ∀ r i j,f r i=some j → f (p r) j=none
    let moved := fun p : R → R => univ.filter (fun r => p r≠r)
    ((∃ p,admits p) ↔ N.card≤D.card) ∧ (N.card≤D.card →
      IsLeast {m | ∃ p,admits p ∧ (moved p).card=m} (2*N.card)) := by
  classical
  intro n N D admits moved
  have nc i : i ∈ N ↔ k i=0 ∧ 0 < n i := by simp [N]
  have dc i : i ∈ D ↔ 0 < k i ∧ n i=k i := by simp [D]
  have separate : Disjoint N D := by apply disjoint_left.mpr; intro i ni di
                                     have := (nc i).1 ni; have := (dc i).1 di; omega
  have criterion p : admits p ↔ Function.Involutive p ∧ ∀ i,k i < n i → 0 < k (p i) := by
    by_cases inv : ∀ r,p (p r)=r
    · let T := {f : Table A p // (∀ r,p (p r)=r) ∧
          (∀ r,(univ.filter (fun i => f r i=none)).card=k r) ∧
          ∀ r i j,f r i=some j → f (p r) j=none}
      have ce : Nat.card T=∏ r,(n r).choose (k r)*k (p r)^(n r-k r) := by
        simpa [inv,T,n] using census A p k
      have cond : admits p ↔ 0<Nat.card T := by
        constructor
        · rintro ⟨_,f,m⟩; exact Nat.card_pos_iff.mpr ⟨⟨⟨f,inv,m⟩⟩,inferInstance⟩
        · intro h; obtain ⟨⟨f,_,m⟩⟩ := (Nat.card_pos_iff.mp h).1; exact ⟨inv,f,m⟩
      rw [cond,ce,Nat.pos_iff_ne_zero,prod_ne_zero_iff]; constructor
      · intro yes; refine ⟨inv,?_⟩; intro i small; have h := yes i (mem_univ _)
        by_contra! zero; rw [show k (p i)=0 by omega,zero_pow (by omega),mul_zero] at h
        contradiction
      · rintro ⟨_,yes⟩ i _; apply Nat.ne_of_gt; apply Nat.mul_pos (Nat.choose_pos (cap i))
        apply Nat.pow_pos_iff.mpr; by_cases h : k i < n i
        · exact Or.inl (yes i h)
        · right; omega
    · exact ⟨fun h => (inv h.1).elim,fun h => (inv h.1).elim⟩
  have limits p (ok : admits p) : N.card≤D.card ∧ 2*N.card≤(moved p).card := by
    obtain ⟨inv,avail⟩ := (criterion p).1 ok
    have maps i (ni : i ∈ N) : p i ∈ D := by
      obtain ⟨zero,amp⟩ := (nc i).1 ni; have supply := avail i (by omega); apply (dc _).2
      refine ⟨supply,?_⟩; have b : k (p i)≤n (p i) := cap _
      by_contra! ne; have h := avail (p i) (by omega)
      rw [inv,zero] at h; omega
    have sub : N.image p ⊆ D := by intro j m; obtain ⟨i,ni,rfl⟩ := mem_image.mp m; exact maps _ ni
    have apart := separate.mono_right sub
    have sz := card_image_of_injective N inv.injective
    have shift i (m : i ∈ N) : p i≠i := fun eq => disjoint_left.mp separate m (eq ▸ maps _ m)
    have all' : N ∪ N.image p ⊆ moved p := by
      intro j jm; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; rcases mem_union.mp jm with ni|pi
      · exact shift j ni
      · obtain ⟨i,ni,rfl⟩ := mem_image.mp pi; rw [inv]; exact (shift i ni).symm
    have z := card_le_card all'; rw [card_union_of_disjoint apart,sz] at z
    exact ⟨by have := card_le_card sub; omega,by omega⟩
  have build (le : N.card≤D.card) : ∃ p,admits p ∧ (moved p).card=2*N.card := by
    obtain ⟨S,sub,size⟩ := exists_subset_card_eq le
    obtain ⟨e⟩ : Nonempty (↥N ≃ ↥S) := Fintype.card_eq.mp (by simpa using size.symm)
    let p := fun i =>
      if h : i ∈ N then (e ⟨i,h⟩).val else if h : i ∈ S then (e.symm ⟨i,h⟩).val else i
    have dis := separate.mono_right sub
    have nmap (i : ↥N) : p i=(e i).val := by simp [p,i.2]
    have smap (i : ↥S) : p i=(e.symm i).val := by
      have no : i.val ∉ N := fun h => disjoint_left.mp dis h i.2; simp [p,no,i.2]
    have fix i (ni : i ∉ N) (si : i ∉ S) : p i=i := by simp [p,ni,si]
    have inv : Function.Involutive p := by
      intro i; by_cases ni : i ∈ N
      · rw [nmap ⟨i,ni⟩,smap,e.symm_apply_apply]
      · by_cases si : i ∈ S
        · rw [smap ⟨i,si⟩,nmap,e.apply_symm_apply]
        · simp [fix i ni si]
    have ok : admits p := (criterion _).2 ⟨inv,by
      intro i small; by_cases ni : i ∈ N
      · rw [nmap ⟨i,ni⟩]; exact ((dc _).1 (sub (e ⟨i,ni⟩).2)).1
      · have si : i ∉ S := fun h => small.ne (((dc _).1 (sub h)).2.symm)
        rw [fix i ni si]; by_contra! z; exact ni ((nc _).2 ⟨by omega,by omega⟩)⟩
    have lim : moved p ⊆ N ∪ S := by
      intro i m; by_contra no; simp only [mem_union,not_or] at no
      exact (mem_filter.mp m).2 (fix i no.1 no.2)
    have z := card_le_card lim; rw [card_union_of_disjoint dis,size] at z
    have lower := (limits _ ok).2; exact ⟨p,ok,by omega⟩
  exact ⟨⟨fun ⟨p,ok⟩ => (limits _ ok).1,fun le => (build le).elim (fun p h => ⟨p,h.1⟩)⟩,
    fun le => ⟨build le,fun m ⟨p,ok,h⟩ => h ▸ (limits _ ok).2⟩⟩

end RootFiber
