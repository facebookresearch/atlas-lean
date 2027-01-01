/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Minimum additional marked cells for a family of interval quotas -/

@[expose] public section
namespace TapeMarks
open Finset

/-- **A request counts marked cells within its two inclusive bounds.**
An empty interval contains no cells. A zero demand needs no marks.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and positions, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the ordered tape locations. Defined here. -/
def load (S : Finset Nat) (l r : Nat) := (S.filter (fun x => l≤x ∧ x≤r)).card

/-- **Greedy insertion into an earliest-ending deficient interval preserves optimality.**
Request and site sets are finite. Each request demands distinct marks in its interval;
marks may serve more than one request. Existing marks are retained. All requests are
feasible together exactly when marking every site satisfies each individual demand.
Assuming that marking all sites meets the demands, at any unfinished stage use any deficient
interval with least right endpoint and its largest available unmarked site. The minimum
final mark count stays unchanged, and a finite run of these choices reaches a smallest
feasible superset of the initial marks.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and positions, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tape addresses. Interval demands are specified here. Proved here. -/
theorem greedy {I : Type*} [Finite I] (sites init : Finset Nat) (inside : init ⊆ sites)
    (l r need : I → Nat) :
    let fits := fun S => ∀ i,need i≤load S (l i) (r i)
    let allowed := fun S T : Finset Nat => S ⊆ T ∧ T ⊆ sites ∧ fits T
    let pick := fun (S : Finset Nat) i (p : Nat) => load S (l i) (r i)<need i ∧
      (∀ j,load S (l j) (r j)<need j → r i≤r j) ∧ p ∈ sites \ S ∧ l i≤p ∧ p≤r i ∧
      ∀ v ∈ sites \ S,l i≤v → v≤r i → v≤p
    ((∃ T,allowed init T) ↔ fits sites) ∧
    (∀ S i p, S ⊆ sites → pick S i p → ∀ T,allowed S T →
      ∃ U,allowed (insert p S) U ∧ U.card=T.card) ∧
    (fits sites → ∃ T,Relation.ReflTransGen (fun S U => ∃ i p,pick S i p ∧ U=insert p S) init T ∧
      allowed init T ∧ ∀ U,allowed init U → T.card≤U.card) := by
  classical
  let _ := Fintype.ofFinite I
  intro fits allowed pick
  have mono {S T : Finset Nat} (sub : S ⊆ T) (a b) : load S a b≤load T a b :=
    card_le_card (filter_subset_filter _ sub)
  have exchange (S i p) (pk : pick S i p) (T) (ht : allowed S T) :
      ∃ U,allowed (insert p S) U ∧ U.card=T.card := by
    obtain ⟨bad,early,pm,pl,pr,big⟩ := pk; obtain ⟨st,ts,valid⟩ := ht
    by_cases pt : p ∈ T; · exact ⟨T,⟨insert_subset pt st,ts,valid⟩,rfl⟩
    have vw : ∃ v ∈ T,v ∉ S ∧ l i≤v ∧ v≤r i := by
      by_contra! no; have b := valid i; have cap : load T (l i) (r i)≤load S (l i) (r i) := by
        apply card_le_card; intro v vm; obtain ⟨vt,vl,vr⟩ := mem_filter.mp vm
        exact mem_filter.mpr ⟨by by_contra ns; exact (not_le_of_gt (no v vt ns vl)) vr,vl,vr⟩
      omega
    obtain ⟨v,vt,ns,vl,vr⟩ := vw; have vp := big v (mem_sdiff.mpr ⟨ts vt,ns⟩) vl vr
    let U := insert p (T.erase v); have su : S ⊆ U := fun z zm => mem_insert_of_mem
      (mem_erase.mpr ⟨fun eq => ns (eq ▸ zm),st zm⟩)
    refine ⟨U,⟨insert_subset (mem_insert_self ..) su,insert_subset (mem_sdiff.mp pm).1
      ((erase_subset ..).trans ts),?_⟩,?_⟩
    · intro j; by_cases ok : need j≤load S (l j) (r j); · exact ok.trans (mono su ..)
      have endle := early j (by omega); have tj := valid j
      apply tj.trans; apply card_le_card_of_injOn (fun z => if z=v then p else z)
      · intro z zm; obtain ⟨zt,zl,zr⟩ := mem_filter.mp zm; by_cases zv : z=v
        · subst z; simp [U,show l j≤p by omega,show p≤r j by omega]
        · simp only [ite_eq_right zv]
          exact mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨zv,zt⟩),zl,zr⟩
      · intro z zm y ym eq; have zt := (mem_filter.mp zm).1; have yt := (mem_filter.mp ym).1
        dsimp at eq; split_ifs at eq <;> grind
    · have pe : p ∉ T.erase v := fun m => pt (mem_erase.mp m).2
      simp [U,card_insert_of_notMem pe,card_erase_of_mem vt]; have := card_pos.mpr ⟨v,vt⟩; omega
  have finish (a) (S : Finset Nat) (ss : S ⊆ sites) (h : fits sites) (sz : sites.card-S.card=a) :
      ∃ T,Relation.ReflTransGen (fun S U => ∃ i p,pick S i p ∧ U=insert p S) S T ∧
        allowed S T ∧ ∀ U,allowed S U → T.card≤U.card := by
    induction a using Nat.strong_induction_on generalizing S with | ind a ih =>
      by_cases ok : fits S
      · exact ⟨S,.refl,⟨Subset.rfl,ss,ok⟩,fun U hu => card_le_card hu.1⟩
      · let B := univ.filter (fun i => load S (l i) (r i)<need i)
        have ne : B.Nonempty := by
          by_contra no; apply ok; intro i; by_contra! bad
          exact no ⟨i,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
        obtain ⟨i,im,early⟩ := exists_min_image B r ne; have bad := (mem_filter.mp im).2
        let A := (sites \ S).filter (fun p => l i≤p ∧ p≤r i)
        have av : A.Nonempty := by
          by_contra no; have cap : load sites (l i) (r i)≤load S (l i) (r i) := by
            apply card_le_card; intro x xm; obtain ⟨xs,xl,xr⟩ := mem_filter.mp xm
            apply mem_filter.mpr; refine ⟨?_,xl,xr⟩
            by_contra ns; exact no ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨xs,ns⟩,xl,xr⟩⟩
          have := h i; omega
        let p := A.max' av; obtain ⟨pm,pl,pr⟩ := mem_filter.mp (max'_mem A av)
        have pk : pick S i p := ⟨bad,fun j b => early j (mem_filter.mpr ⟨mem_univ _,b⟩),pm,pl,pr,
          fun x xm xl xr => le_max' A x (mem_filter.mpr ⟨xm,xl,xr⟩)⟩
        have ns := (mem_sdiff.mp pm).2; have ps := (mem_sdiff.mp pm).1
        have us := insert_subset ps ss; have ls := card_le_card us
        have small : sites.card-(insert p S).card<a := by
          rw [card_insert_of_notMem ns] at ls ⊢; omega
        obtain ⟨T,path,ht,opt⟩ := ih _ small (insert p S) us rfl
        refine ⟨T,Relation.ReflTransGen.head ⟨i,p,pk,rfl⟩ path,
          ⟨(subset_insert ..).trans ht.1,ht.2⟩,?_⟩
        intro U hu; obtain ⟨V,hv,eq⟩ := exchange S i p pk U hu; exact (opt V hv).trans eq.le
  exact ⟨⟨fun ⟨T,h⟩ i => (h.2.2 i).trans (mono h.2.1 ..),fun h => ⟨sites,inside,Subset.rfl,h⟩⟩,
    fun S i p _ => exchange S i p,fun h => finish _ init inside h rfl⟩

end TapeMarks
