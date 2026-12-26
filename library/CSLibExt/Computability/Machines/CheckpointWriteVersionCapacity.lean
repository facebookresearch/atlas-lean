/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Historical tape observations and the write versions that must be retained -/

@[expose] public section
namespace CheckpointBits
open Finset

/-- **The source of a cell at a snapshot is its most recent write, if any.**
The write at index $j$ is visible at prefix length $t$ precisely when $j<t$ and it is
the last matching address before that time. An original cell with no write has no index.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape configurations and writes, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
reads and writes at tape locations. Defined here. -/
def source {I : Type*} [DecidableEq I] {n : Nat} (addr : Fin n → I) (t : Nat) (i : I) :
    Option (Fin n) :=
  ((univ : Finset (Fin n)).filter (fun j => j.val<t ∧ addr j=i)).max

/-- **A snapshot reads either the known initial value or one independent historical write.**
Unknown write values, unlike the address sequence, may vary between histories.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape configurations and writes, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
overwrite semantics. Defined here. -/
def cell {I A : Type*} [DecidableEq I] {n : Nat} (addr : Fin n → I) (init : I → A)
    (v : Fin n → A) (t : Nat) (i : I) := ((source addr t i).map v).getD (init i)

/-- **A backup stores the queried versions not still visible on the final tape.**
The fixed snapshot queries are indexed, so several of them may reference the same version.
The set counts each such version just once. Pre-write initial values require no backup.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape configurations and writes, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addressed tape updates. Defined here. -/
def hidden {I J : Type*} [DecidableEq I] [Fintype J] {n : Nat} (addr : Fin n → I)
    (ask : J → Nat × I) := univ.filter (fun v : Fin n =>
      (∃ j, (source addr (ask j).1 (ask j).2)=some v) ∧
      (source addr n (addr v))≠some v)

/-- **The exact number of distinguishable historical observations is an alphabet power.**
Fix the final tape to that of one history. If $h$ different queried write versions have
since been overwritten, the possible observation vectors are in bijection with assignments
to these $h$ versions. Any tag permitting exact decoding needs at least that many values,
and storing the $h$ symbols attains the bound. Initial tape contents are fixed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape configurations and writes, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
specifies tape contents and updates. Proved here. -/
theorem capacity {I J A : Type*} [DecidableEq I] [Fintype J] [Fintype A] {n : Nat}
    (addr : Fin n → I) (init : I → A) (ask : J → Nat × I) (base : Fin n → A) :
    let H := hidden addr ask
    let final := fun v => cell addr init v n
    let obs := fun v (j : J) => cell addr init v (ask j).1 (ask j).2
    let X := {v : Fin n → A // final v=final base}
    (∀ x y : X,obs x.val=obs y.val ↔ ∀ u ∈ H,x.val u=y.val u) ∧
    Nat.card {y : J → A // ∃ x : X,obs x.val=y}=Fintype.card A^H.card ∧
    (∀ k,(∃ (tag : X → Fin k) (decode : Fin k → J → A),∀ x,decode (tag x)=obs x.val) ↔
      Fintype.card A^H.card≤k) := by
  classical
  intro H final obs X
  have origin {t i j} (h : (source addr t i)=some j) : addr j=i := by
    have highest : (source addr t i)=j := h
    exact (mem_filter.mp (Finset.mem_of_max highest)).2.2
  have atQ {t i j} (h : (source addr t i)=some j) (v : Fin n → A) :
      cell addr init v t i=v j := by simp [cell,h]
  have key (x y : X) : obs x.val=obs y.val ↔ ∀ u ∈ H,x.val u=y.val u := by
    constructor
    · intro h u hu; obtain ⟨⟨j,e⟩,_⟩ := (mem_filter.mp hu).2
      simpa only [obs,atQ e] using congrFun h j
    · intro agree; funext j; cases e : (source addr (ask j).1 (ask j).2) with
      | none => simp [obs,cell,e]
      | some u =>
        simp only [obs,atQ e]; by_cases f : (source addr n (addr u))=some u
        · have h := congrFun (x.property.trans y.property.symm) (addr u)
          simpa only [final,atQ f] using h
        · exact agree u (mem_filter.mpr ⟨mem_univ _,⟨j,e⟩,f⟩)
  let tag (x : X) (u : H) := x.val u
  have lift (v : H → A) : ∃ x : X,tag x=v := by
    let fill (j : Fin n) := if h : j ∈ H then v ⟨j,h⟩ else base j
    refine ⟨⟨fill,?_⟩,?_⟩
    · funext i; cases e : (source addr n i) with
      | none => simp [final,cell,e]
      | some j =>
        have no : j ∉ H := fun h => (mem_filter.mp h).2.2 (by rw [origin e,e])
        simp [final,atQ e,fill,no]
    · funext j; simp [tag,fill,j.property]
  choose pick right using lift
  have key' (x y : X) : obs x.val=obs y.val ↔ tag x=tag y := by
    rw [key,funext_iff]; exact ⟨fun h j => h j j.property,fun h i hi => h ⟨i,hi⟩⟩
  let O := {y : J → A // ∃ x : X,obs x.val=y}
  let iso : (H → A) ≃ O := {
    toFun := fun v => ⟨obs (pick v).val,pick v,rfl⟩
    invFun := fun y => tag y.property.choose
    left_inv := by
      intro v; let y : O := ⟨obs (pick v).val,pick v,rfl⟩
      exact ((key' _ _).1 y.property.choose_spec).trans (right v)
    right_inv := by
      intro y; apply Subtype.ext; apply Eq.trans _ y.property.choose_spec
      exact (key' _ _).2 (right _) }
  have cardinal : Nat.card O=Fintype.card A^H.card := by
    rw [Nat.card_congr iso.symm,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe]
  refine ⟨key,cardinal,?_⟩; intro k; constructor
  · rintro ⟨enc,dec,ok⟩; have inj : Function.Injective (fun v => enc (pick v)) := by
      intro u v h; have eq := congrArg dec h; rw [ok,ok,key',right,right] at eq; exact eq
    simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using
      Fintype.card_le_of_injective _ inj
  · intro le; have room : Fintype.card (H → A)≤Fintype.card (Fin k) := by
      simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using le
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le room
    refine ⟨fun x => emb (tag x),fun c =>
      if h : ∃ x : X,emb (tag x)=c then obs h.choose.val else obs base,?_⟩
    intro x; have h : ∃ y : X,emb (tag y)=emb (tag x) := ⟨x,rfl⟩
    dsimp only; rw [dite_eq_left h,key']; exact emb.injective h.choose_spec

end CheckpointBits
