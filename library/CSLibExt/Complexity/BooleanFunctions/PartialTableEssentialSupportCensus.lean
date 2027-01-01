/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Finset.Pi
import Mathlib.Tactic

/-! # Essential-coordinate inventories for partial Boolean tables -/

@[expose] public section
namespace JuntaFill
open Finset Function

open scoped Classical in
/-- **Essential coordinates are those for which the two fixed-bit slices differ somewhere.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean functions.
Defined here. -/
noncomputable def support {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool) :=
  univ.filter (fun i => ∃ x,f (update x i false)≠f (update x i true))

/-- **Projection records just the specified coordinates of an input row.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean input
variables. The partial observation is local. Defined here. -/
abbrev view {I : Type*} (S : Finset I) (x : I → Bool) : S → Bool :=
  Finset.restrict (π := fun _ : I => Bool) S x

open scoped Classical in
/-- **Free projected rows count compatible tables, and subset subtraction gives exact supports.**
To depend only on a chosen coordinate set, equally projected sample rows must request
the same output. When consistent the projected table is fixed on the occupied rows
and unrestricted elsewhere. Subtract smaller exact-support populations to count the
functions using every chosen variable essentially and using no others.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines Boolean tables. The
partial-table completion law is local. Proved here. -/
theorem census {I : Type*} [Fintype I] [DecidableEq I] (D : Finset (I → Bool))
    (label : (I → Bool) → Bool) (S : Finset I) :
    let W := univ.filter (fun f : (I → Bool) → Bool => ∀ x ∈ D,f x=label x)
    let exactN := fun T => (W.filter (fun f => support f=T)).card
    let total := fun T => (W.filter (fun f => support f ⊆ T)).card
    let ok := ∀ x ∈ D,∀ y ∈ D,view S x=view S y → label x=label y
    let size := if ok then 2^(2^S.card-(D.image (view S)).card) else 0
    total S=size ∧ exactN S=size-∑ T ∈ S.powerset.erase S,exactN T := by
  classical
  intro W exactN total ok size
  let lift (z : S → Bool) (i : I) := if h : i ∈ S then z ⟨i,h⟩ else false
  have sec z : view S (lift z)=z := by funext i; simp [view,lift]
  have desc (f : (I → Bool) → Bool) : support f ⊆ S ↔
      ∀ x y,view S x=view S y → f x=f y := by
    constructor
    · intro sub x y eq
      have changeOne (i : I) (no : i ∉ S) (w : I → Bool) (b : Bool) : f (update w i b)=f w := by
        have yes : f (update w i false)=f (update w i true) := by
          by_contra diff; exact no (sub (mem_filter.mpr ⟨mem_univ _,w,diff⟩))
        have self : f (update w i (w i))=f w := by simp
        cases e : w i <;> cases b <;> rw [e] at self <;> grind
      have edit (T : Finset I) : f (fun i => if i ∈ T then y i else x i)=f x := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert i T no ih =>
          let w := fun j => if j ∈ T then y j else x j
          have upd : (fun j => if j ∈ insert i T then y j else x j)=update w i (y i) := by
            funext j; by_cases same : j=i <;> simp [same,w,update_of_ne]
          rw [upd]; by_cases ins : i ∈ S
          · have v : x i=y i := congrFun eq ⟨i,ins⟩; have wv : w i=y i := by simp [w,no,v]
            rw [←wv,update_eq_self]; exact ih
          · exact (changeOne i ins w _).trans ih
      simpa using (edit univ).symm
    · intro factor i im; obtain ⟨x,diff⟩ := (mem_filter.mp im).2; by_contra no; apply diff
      apply factor; funext j; have neq : j.val≠i := fun e => no (e ▸ j.property)
      simp [view,update_of_ne neq]
  let obs := D.image (view S)
  let menus (z : S → Bool) : Finset Bool :=
    if h : z ∈ obs then {label (mem_image.mp h).choose} else univ
  let U := Fintype.piFinset menus; let T := W.filter (fun f => support f ⊆ S)
  have one (good : ok) : T.card=2^(2^S.card-obs.card) := by
    have eval {x} (m : x ∈ D) : menus (view S x)={label x} := by
      have zm : view S x ∈ obs := mem_image_of_mem _ m; simp only [menus,dite_eq_left zm]
      have p := (mem_image.mp zm).choose_spec; rw [good _ p.1 x m p.2]
    have bij : U.card=T.card := by
      apply card_bij (fun g _ x => g (view S x))
      · intro g gm; apply mem_filter.mpr; refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(desc _).2 ?_⟩
        · intro x xm; have v := Fintype.mem_piFinset.mp gm (view S x); simpa [eval xm] using v
        · intro x y eq; exact congrArg g eq
      · intro g _ h _ eq; funext z; have e := congrFun eq (lift z); simpa only [sec] using e
      · intro f fm; obtain ⟨w,s⟩ := mem_filter.mp fm; let g := fun z => f (lift z)
        have e (x) : g (view S x)=f x := (desc f).1 s _ x (sec _)
        refine ⟨g,Fintype.mem_piFinset.mpr ?_,funext e⟩; intro z; by_cases zm : z ∈ obs
        · obtain ⟨x,m,rfl⟩ := mem_image.mp zm; rw [eval m,mem_singleton,e,(mem_filter.mp w).2 x m]
        · simp [menus,zm]
    rw [←bij]; dsimp only [U]; rw [Fintype.card_piFinset]
    have term (z) : (menus z).card=if z ∈ obs then 1 else 2 := by
      by_cases m : z ∈ obs <;> simp [menus,m]
    simp_rw [term]; rw [prod_ite,prod_const_one,one_mul,prod_const]; congr 1
    have eq : univ.filter (fun z : S → Bool => z ∉ obs)=obsᶜ := by ext; simp
    rw [eq,card_compl,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  have count : total S=size := by
    by_cases good : ok
    · simpa only [size,ite_eq_left good] using one good
    · change T.card=_; have emp : T=∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro f m; obtain ⟨w,s⟩ := mem_filter.mp m; apply good
        intro x xm y ym eq; have agree := (mem_filter.mp w).2
        rw [←agree x xm,←agree y ym]; exact (desc f).1 s x y eq
      simp [emp,size,good]
  refine ⟨count,?_⟩
  have part := card_eq_sum_card_fiberwise (s:=T) (t:=S.powerset) (f:=support)
    (fun f m => mem_powerset.mpr (mem_filter.mp m).2)
  have fiber (t) (tm : t ∈ S.powerset) : (T.filter (fun f => support f=t)).card=exactN t := by
    apply congrArg Finset.card; ext f; simp only [T,mem_filter]
    have sub := mem_powerset.mp tm; grind
  rw [sum_congr rfl fiber,←sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : S ⊆ S))] at part
  change T.card=size at count
  change T.card=(∑ t ∈ S.powerset.erase S,exactN t)+exactN S at part
  exact Nat.eq_sub_of_add_eq (by rw [Nat.add_comm,←part,count])

end JuntaFill
