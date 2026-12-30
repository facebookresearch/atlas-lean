/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # A disjoint-path certificate for unary reset repairs -/

@[expose] public section
namespace ResetPack
open Finset

/-- **The writable rows before a given unary clock expires.**
The initial state is included at positive clocks, and the state at the deadline
itself is not. A repeated address is a single row of the transition table.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic state transitions. The edit window is local. Defined here. -/
def window {Q : Type*} [DecidableEq Q] (f : Q → Q) (x : Q) (t : Nat) :=
  (range t).image (fun k => f^[k] x)

private theorem cover {J V : Type*} (E : Finset J)
    (paths : J → Finset V) (tip : J → V)
    (peel : ∀ S ⊆ E, S.Nonempty → ∃ j ∈ S, tip j ∈ paths j ∧
      ∀ k ∈ S,¬Disjoint (paths j) (paths k) → tip j ∈ paths k) :
    ∃ C : Finset V, ∃ P ⊆ E,C.card=P.card ∧ (∀ j ∈ E,∃ v ∈ C,v ∈ paths j) ∧
      ∀ i ∈ P, ∀ j ∈ P,i≠j → Disjoint (paths i) (paths j) := by
  classical
  generalize sz : E.card=n; induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases empty : E=∅
    · subst E; exact ⟨∅,∅,Subset.rfl,rfl,by simp,by simp⟩
    obtain ⟨j,jm,inP,hit⟩:=peel E Subset.rfl (nonempty_iff_ne_empty.mpr empty)
    let F:=E.filter (fun k => Disjoint (paths j) (paths k))
    have fs : F⊆E := filter_subset ..
    have jout : j ∉ F := by intro h; exact (disjoint_left.mp (mem_filter.mp h).2) inP inP
    have lt : F.card<n := sz ▸ card_lt_card ((ssubset_iff_of_subset fs).mpr ⟨j,jm,jout⟩)
    obtain ⟨C,P,sub,eq,hits,dis⟩:=ih F.card lt F (fun S m => peel S (m.trans fs)) rfl
    have jp : j ∉ P := fun m => jout (sub m)
    let D:=C.erase (tip j)
    have kept : ∀ k ∈ F,∃ v ∈ D,v ∈ paths k := by
      intro k km; obtain ⟨v,vc,vk⟩:=hits k km
      exact ⟨v,mem_erase.mpr ⟨fun e => (disjoint_left.mp (mem_filter.mp km).2) inP (e ▸ vk),vc⟩,vk⟩
    have notIn : tip j ∉ C := by
      intro c; have dc : D.card<C.card := card_erase_lt_of_mem c
      let _ : Nonempty V := ⟨tip j⟩
      choose! sel ins inp using kept
      have le : P.card≤D.card := card_le_card_of_injOn sel (fun k km => ins k (sub km)) (by
        intro a am b bm e; by_contra ne; exact disjoint_left.mp (dis a am b bm ne)
          (inp a (sub am)) (e ▸ inp b (sub bm)))
      omega
    refine ⟨insert (tip j) C,insert j P,insert_subset jm (sub.trans fs),?_,?_,?_⟩
    · rw [card_insert_of_notMem notIn,card_insert_of_notMem jp,eq]
    · intro k km; by_cases kd : Disjoint (paths j) (paths k)
      · obtain ⟨v,c,vk⟩:=hits k (mem_filter.mpr ⟨km,kd⟩); exact ⟨v,mem_insert_of_mem c,vk⟩
      · exact ⟨_,mem_insert_self ..,hit k km kd⟩
    · intro a am b bm ne
      rcases mem_insert.mp am with aj|ma
      · subst a; have mb : b ∈ P := (mem_insert.mp bm).resolve_left (Ne.symm ne)
        exact (mem_filter.mp (sub mb)).2
      · rcases mem_insert.mp bm with bj|mb
        · subst b; exact (mem_filter.mp (sub ma)).2.symm
        · exact dis a ma b mb ne

/-- **The minimum number of reset-row edits equals a packing of unresolved deadline windows.**
There are finitely many states and marked starts. The original unary transition
fixes the target, the unique state at depth zero, and takes one level off the
depth at every move. Each start has a positive, possibly different clock. A
repair must fix the target and be there by each deadline. Some optimal repair
sends every edited row directly to the target. Its number of edits equals the
size of an actual family of failed starts with pairwise disjoint original
windows, so no repair can do better by sending a row to an intermediate state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
successor rows. The sharp deadline-edit certificate is local. Proved here. -/
theorem certify {Q J : Type*} [Fintype Q] [Finite J] [DecidableEq Q] (f : Q → Q) (root : Q)
    (depth : Q → Nat) (zero : ∀ x, depth x = 0 ↔ x = root) (hold : f root = root)
    (down : ∀ x, depth (f x) = depth x - 1) (start : J → Q) (clock : J → Nat)
    (positive : ∀ j, 0 < clock j) :
    let ok := fun g : Q → Q => g root = root ∧ ∀ j, g^[clock j] (start j) = root
    let price := fun g : Q → Q => (univ.filter (fun x => g x≠f x)).card
    ∃ g, ok g ∧ (∀ x, g x = f x ∨ g x = root) ∧ ∃ P : Finset J,
      (∀ j ∈ P, f^[clock j] (start j) ≠ root) ∧
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (window f (start i) (clock i))
        (window f (start j) (clock j))) ∧ price g=P.card ∧ ∀ G, ok G → P.card ≤ price G := by
  classical
  let _ := Fintype.ofFinite J
  let _ : Nonempty Q := ⟨root⟩
  intro ok price
  let E:=univ.filter (fun j => f^[clock j] (start j)≠root)
  let paths:=fun j => window f (start j) (clock j)
  let tip:=fun j => f^[clock j-1] (start j)
  have height k x : depth (f^[k] x)=depth x-k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',down,ih]; omega
  have deep j (jm : j ∈ E) : clock j<depth (start j) := by
    have nr:=(mem_filter.mp jm).2; have :=height (clock j) (start j)
    have nz:=mt (zero _).mp nr; omega
  have peel S (sub : S⊆E) (non : S.Nonempty) : ∃ j ∈ S,tip j ∈ paths j ∧
      ∀ k ∈ S,¬Disjoint (paths j) (paths k) → tip j ∈ paths k := by
    obtain ⟨j,jm,far⟩:=exists_max_image S (fun i => depth (tip i)) non
    have tj : tip j ∈ paths j :=
      mem_image.mpr ⟨clock j-1,mem_range.mpr (by have :=positive j; omega),rfl⟩
    refine ⟨j,jm,tj,?_⟩; intro k km cross
    obtain ⟨v,vj,vk⟩:=not_disjoint_iff.mp cross
    obtain ⟨p,pm,ep⟩:=mem_image.mp vj; obtain ⟨q,qm,eq⟩:=mem_image.mp vk
    have pp:=mem_range.mp pm; have qq:=mem_range.mp qm
    have dj:=deep j (sub jm); have dk:=deep k (sub km)
    have bound:=far k km; dsimp [tip] at bound; simp only [height] at bound
    have meet:=congrArg depth (ep.trans eq.symm); simp only [height] at meet
    let d:=clock j-1-p; have dk' : d+q<clock k := by dsimp [d]; omega
    refine mem_image.mpr ⟨d+q,mem_range.mpr dk',?_⟩; dsimp [tip]
    rw [Function.iterate_add_apply,eq,←ep,←Function.iterate_add_apply]
    congr 2; dsimp [d]; omega
  obtain ⟨C,P,pe,num,hit,dis⟩:=cover E paths tip peel
  let g:=fun x => if x ∈ C then root else f x
  have gr : g root=root := by simp [g,hold]
  have transport (G : Q → Q) x k (same : ∀ i<k,G (f^[i] x)=f (f^[i] x)) : G^[k] x=f^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (fun i h =>
                       same i (by omega)),same k (by omega)]
  have reach x k : f^[k] x=root ∨ (∃ i<k,f^[i] x ∈ C) → g^[k] x=root := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      intro h; by_cases m : x ∈ C
      · rw [Function.iterate_succ_apply,show g x=root by simp [g,m],Function.iterate_fixed gr]
      · rw [Function.iterate_succ_apply,show g x=f x by simp [g,m]]; apply ih
        rcases h with e|⟨i,l,mem⟩; · exact Or.inl (by simpa [Function.iterate_succ_apply] using e)
        cases i with
        | zero => exact False.elim (m mem)
        | succ i => exact Or.inr ⟨i,by omega,by simpa [Function.iterate_succ_apply] using mem⟩
  have works : ok g := by
    refine ⟨gr,?_⟩; intro j; apply reach; by_cases m : f^[clock j] (start j)=root
    · exact Or.inl m
    · obtain ⟨v,c,p⟩:=hit j (mem_filter.mpr ⟨mem_univ _,m⟩)
      obtain ⟨i,im,rfl⟩:=mem_image.mp p; exact Or.inr ⟨i,mem_range.mp im,c⟩
  have lower G (solution : ok G) : P.card≤price G := by
    have touch j (m : j ∈ P) : ∃ v ∈ paths j,G v≠f v := by
      by_contra! none; apply (mem_filter.mp (pe m)).2
      exact (transport G _ _ (fun i l => none _ (mem_image.mpr ⟨i,mem_range.mpr l,rfl⟩))).symm.trans
        (solution.2 j)
    choose! v there edit using touch
    apply card_le_card_of_injOn v (fun j m => mem_filter.mpr ⟨mem_univ _,edit j m⟩)
    intro i im j jm eq; by_contra ne; exact disjoint_left.mp (dis i im j jm ne)
      (there i im) (eq ▸ there j jm)
  have small : price g≤C.card := card_le_card (fun x m => by
    by_contra no; exact (mem_filter.mp m).2 (by simp [g,no]))
  exact ⟨g,works,(fun x => by dsimp [g]; split_ifs <;> simp),P,fun j m => (mem_filter.mp (pe m)).2,
    dis,by have :=lower g works; omega,lower⟩

/-- **All destinations for a one-row reset repair are determined by the late starts alone.**
In a unary forest the target is fixed and is the unique state at depth zero;
every ordinary move reduces positive depth by one. Each named start has its
own natural deadline and at least one is late. Change one proposed row x to
y, without assuming a finite state or start set. The repair succeeds exactly
when every late start visits x on its original path early enough to pay for the
new step and the original depth of y. No separate test of the on-time starts
or of a possible new cycle is needed. In every such repair the new step saves
strictly more depth than an original one-step descent.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
unary successor states. The full one-row destination criterion is local. Proved here. -/
theorem destinations {Q J : Type*} [DecidableEq Q] (f : Q → Q) (root : Q) (depth : Q → Nat)
    (zero : ∀ v, depth v = 0 ↔ v = root) (hold : f root = root)
    (down : ∀ v, depth (f v) = depth v - 1) (start : J → Q) (clock : J → Nat)
    (late : ∃ j, clock j < depth (start j)) (x y : Q) :
    let g := fun v => if v=x then y else f v
    (g root=root ∧ ∀ j, g^[clock j] (start j)=root) ↔
      ∀ j, clock j < depth (start j) → ∃ k, f^[k] (start j)=x ∧ k+1+depth y ≤ clock j := by
  intro g; have root0:=(zero root).2 rfl
  have height k u : depth (f^[k] u)=depth u-k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',down,ih]; omega
  have formula (jump : depth y+1<depth x) k u : g^[k] u=root ↔ depth u≤k ∨
      ∃ t, f^[t] u=x ∧ t+1+depth y≤k := by
    induction k generalizing u with
    | zero => simp [←zero]
    | succ k ih =>
      by_cases hit : u=x
      · subst u; rw [Function.iterate_succ_apply,show g x=y by simp [g],ih]
        have never t : f^[t] y≠x := by intro eq; have h:=height t y; rw [eq] at h; omega
        constructor
        · rintro (l|⟨t,e,_⟩); · exact Or.inr ⟨0,rfl,by omega⟩
          exact False.elim (never t e)
        · rintro (l|⟨t,_,l⟩) <;> exact Or.inl (by omega)
      · rw [Function.iterate_succ_apply,show g u=f u by simp [g,hit],ih,down]
        constructor
        · rintro (l|⟨t,e,l⟩); · exact Or.inl (by omega)
          exact Or.inr ⟨t+1,by simpa [Function.iterate_succ_apply] using e,by omega⟩
        · rintro (l|⟨t,e,l⟩); · exact Or.inl (by omega)
          cases t with
          | zero => exact False.elim (hit e)
          | succ t => exact Or.inr ⟨t,by simpa [Function.iterate_succ_apply] using e,by omega⟩
  obtain ⟨j,behind⟩:=late
  constructor
  · rintro ⟨_,works⟩; have jump : depth y+1<depth x := by
      by_contra! slow
      have step u : depth u≤depth (g u)+1 := by by_cases eq : u=x <;> simp [g,eq,down] <;> omega
      have bound k u : depth u≤depth (g^[k] u)+k := by
        induction k generalizing u with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply]; have :=ih (g u); have :=step u; omega
      have h:=bound (clock j) (start j); rw [works,root0] at h; omega
    intro i bad; exact ((formula jump _ _).1 (works i)).resolve_left bad.not_ge
  · intro fits; obtain ⟨k,e,cap⟩:=fits j behind
    have h:=height k (start j); rw [e] at h; have jump : depth y+1<depth x := by omega
    have ne : root≠x := by intro eq; rw [←eq,root0] at jump; omega
    refine ⟨by simp [g,ne,hold],?_⟩; intro i; apply (formula jump _ _).2
    by_cases b : depth (start i)≤clock i; · exact Or.inl b
    exact Or.inr (fits i (by omega))

end ResetPack
