/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Multiplicities under two successive deletions to fixed lengths -/

@[expose] public section
namespace DeckThin
universe u
open Finset

/-- **A position selection spells its letters in increasing original order.**
Positions lie in a finite linear order. Distinct position sets may have the same spelling.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
subsequences by deletion. Defined here. -/
def spell {I A : Type*} [LinearOrder I] (word : I → A) (S : Finset I) := (S.sort).map word

/-- **A deck multiplicity counts selections of a given size spelling a prescribed word.**
The available positions are the set $S$ with its inherited order; a second deletion
from this selected word retains that order. Empty selections are counted once.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
order-preserving subsequences. Defined here. -/
def mult {I A : Type*} [LinearOrder I] [DecidableEq A] (word : I → A) (S : Finset I)
    (j : Nat) (u : List A) := ((S.powersetCard j).filter (fun J => spell word J=u)).card

/-- **Every original short position set has the same number of intermediate supersets.**
For $j≤k≤n$, an intermediate selection containing a fixed $j$-set has $k-j$ extra
positions outside it. Summing the short deck across the entire intermediate deck counts
each short spelling with its original multiplicity times the same binomial coefficient.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
subsequences. Proved here. -/
theorem composition {I A : Type*} [LinearOrder I] [DecidableEq A] (word : I → A) (S : Finset I)
    (j k : Nat) (small : j ≤ k) (u : List A) :
    (∀ J ∈ S.powersetCard j, ((S.powersetCard k).filter (fun K => J ⊆ K)).card=
      (S.card-j).choose (k-j)) ∧
    (∑ K ∈ S.powersetCard k,mult word K j u)=(S.card-j).choose (k-j)*mult word S j u := by
  have extend (J : Finset I) (h : J ∈ S.powersetCard j) :
      ((S.powersetCard k).filter (fun K => J ⊆ K)).card=(S.card-j).choose (k-j) := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    rw [←sz,←card_sdiff_of_subset sub,←card_powersetCard]
    apply card_bij (fun K _ => K\J)
    · intro K m; obtain ⟨a,b⟩ := mem_filter.mp m; obtain ⟨sK,cK⟩ := mem_powersetCard.mp a
      exact mem_powersetCard.mpr ⟨(fun i hi =>
        mem_sdiff.mpr ⟨sK (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩),
        by rw [card_sdiff_of_subset b,cK]⟩
    · intro K m L p eq; have a := (mem_filter.mp m).2; have b := (mem_filter.mp p).2
      have x : K=(K\J) ∪ J := (sdiff_union_of_subset a).symm
      exact x.trans ((congrArg (· ∪ J) eq).trans (sdiff_union_of_subset b))
    · intro X m; obtain ⟨xs,cx⟩ := mem_powersetCard.mp m
      have dis : Disjoint X J := disjoint_left.mpr (fun i hi hJ => (mem_sdiff.mp (xs hi)).2 hJ)
      refine ⟨X ∪ J,mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨union_subset (xs.trans sdiff_subset) sub,?_⟩,
        subset_union_right⟩,?_⟩
      · rw [card_union_of_disjoint dis,cx]; omega
      · ext i; simp; grind [Finset.disjoint_left]
  refine ⟨extend,?_⟩
  let D := (S.powersetCard j).filter (fun J => spell word J=u)
  have localCount (K : Finset I) (m : K ∈ S.powersetCard k) : mult word K j u=
      ∑ J ∈ D, if J ⊆ K then 1 else 0 := by
    rw [Finset.sum_boole]; unfold mult; congr 1; ext J; simp [D,mem_powersetCard]
    have := (mem_powersetCard.mp m).1; grind
  rw [sum_congr rfl localCount,sum_comm]; change _=(_*D.card)
  calc (∑ J ∈ D, ∑ K ∈ S.powersetCard k,if J ⊆ K then (1:Nat) else 0)
      = ∑ _J ∈ D,(S.card-j).choose (k-j) := by
        apply sum_congr rfl; intro J m; rw [Finset.sum_boole]; exact extend J (mem_filter.mp m).1
    _ = _ := by simp [Nat.mul_comm]

/-- **Identical intermediate decks determine every shorter positional deck on the same length.**
The hypothesis compares multiplicities of spelled words, not the identities of selected
positions. Different source alphabets of positions may be used, provided both have size
$n$ and the lengths satisfy $j\le k\le n$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
subsequence order. Proved here. -/
theorem recover {I J : Type u} {A : Type*} [LinearOrder I] [LinearOrder J] [DecidableEq A]
    (x : I → A) (y : J → A) (S : Finset I) (T : Finset J) (n k j : Nat)
    (sx : S.card = n) (ty : T.card = n) (small : j ≤ k) (big : k ≤ n)
    (eq : ∀ w, mult x S k w = mult y T k w) : ∀ u,mult x S j u=mult y T j u := by
  intro u
  have shorter {K : Type u} [LinearOrder K] (z : K → A) (P : Finset K) :
      mult z P j u=(((spell z P).sublistsLen j).filter (fun w => w.length=j ∧ w=u)).length := by
    have mapSL (l : List K) (d : Nat) :
        (l.map z).sublistsLen d=(l.sublistsLen d).map (List.map z) := by
      induction l generalizing d with
      | nil => cases d <;> simp
      | cons a l ih => cases d with
        | zero => simp
        | succ d => simp [List.sublistsLen_succ_cons,ih,List.map_map,Function.comp_def]
    let words := (P.sort.sublistsLen j).filter (fun l => decide (l.map z=u))
    have nd : words.Nodup := (List.nodup_sublistsLen _ (P.sort_nodup _)).filter _
    have eq : mult z P j u=words.toFinset.card := by
      apply card_bij (fun J _ => J.sort)
      · intro J h; obtain ⟨inP,sp⟩ := mem_filter.mp h; obtain ⟨sub,sz⟩ := mem_powersetCard.mp inP
        have eqF : (P.sort.filter (fun i => decide (i ∈ J))).toFinset=J := by
          ext i; simp; grind
        have ordered := List.Pairwise.sublist
          ((List.filter_sublist (p:=fun i => decide (i ∈ J)) (l:=P.sort))) (P.pairwise_sort (· ≤ ·))
        have eqL := (List.toFinset_sort (· ≤ ·) ((P.sort_nodup _).filter _)).2 ordered
        rw [eqF] at eqL
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr
          ⟨eqL ▸ List.filter_sublist,by simpa using sz⟩,decide_eq_true sp⟩)
      · intro J _ L _ e; simpa using congrArg List.toFinset e
      · intro l m; obtain ⟨hl,sp⟩ := List.mem_filter.mp (List.mem_toFinset.mp m)
        obtain ⟨sub,sz⟩ := List.mem_sublistsLen.mp hl
        have ndl := (P.sort_nodup _).sublist sub
        have eqL := (List.toFinset_sort (· ≤ ·) ndl).2
          (List.Pairwise.sublist sub (P.pairwise_sort _))
        refine ⟨l.toFinset,mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨?_,by rw [List.toFinset_card_of_nodup ndl,sz]⟩,
          by simpa [spell,eqL] using of_decide_eq_true sp⟩,eqL⟩
        intro i hi; simpa using sub.subset (List.mem_toFinset.mp hi)
    rw [eq,List.toFinset_card_of_nodup nd]; unfold spell; rw [mapSL,List.filter_map,List.length_map]
    dsimp [words]; congr 1; apply List.filter_congr; intro l m
    have len := (List.mem_sublistsLen.mp m).2; simp [len]
  let H (w : List A) := ((w.sublistsLen j).filter (fun a => a.length=j ∧ a=u)).length
  let D := (S.powersetCard k).image (spell x) ∪ (T.powersetCard k).image (spell y)
  have collect {K : Type u} [LinearOrder K] (z : K → A) (P : Finset K)
      (cover : (P.powersetCard k).image (spell z) ⊆ D) :
      (∑ J ∈ P.powersetCard k,mult z J j u)=∑ w ∈ D,mult z P k w*H w := by
    have fibers := sum_fiberwise_of_maps_to (s:=P.powersetCard k) (t:=D) (g:=spell z)
      (fun a h => cover (mem_image_of_mem _ h)) (fun J => H (spell z J))
    simp only [shorter]; change (∑ J ∈ P.powersetCard k,H (spell z J))=_; rw [←fibers]
    apply sum_congr rfl; intro w _
    have localSum := sum_congr (s₁:=(P.powersetCard k).filter (fun J => spell z J=w)) rfl
      (fun J m => congrArg H (mem_filter.mp m).2)
    rw [localSum]; simp [mult]
  have left := (composition x S j k small u).2
  have right := (composition y T j k small u).2
  have covX : (S.powersetCard k).image (spell x) ⊆ D := subset_union_left
  rw [collect x S covX,sx] at left
  have covY : (T.powersetCard k).image (spell y) ⊆ D := subset_union_right
  rw [collect y T covY,ty] at right
  simp only [eq] at left; have pos : 0<(n-j).choose (k-j) := Nat.choose_pos (by omega)
  exact Nat.eq_of_mul_eq_mul_left pos (left.symm.trans right)

end DeckThin
