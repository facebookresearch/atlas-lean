/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-! # Delayed signals on a line of tape cells -/

@[expose] public section
namespace TapeWave
open Finset

/-- **Each reported time is the earliest arrival among all emissions.**
Missing entries do not emit. Each other entry sends a unit-speed signal from its
address at its specified nonnegative time.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
addressed tape cells. The wave readout is local. Defined here. -/
def Fits {n H : Nat} (f : Fin n → Nat) (s : Fin n → Option (Fin (H + 1))) :=
  (∀ i j t,s j=some t → f i≤t.val+Nat.dist i.val j.val) ∧
  ∀ i,∃ j t,s j=some t ∧ f i=t.val+Nat.dist i.val j.val

/-- **Strictly necessary launch sites and optional delays give the whole arrival-profile fiber.**
The reported times lie below a common integral deadline and differ between any two
cells by at most their distance. A site is compulsory if no other site can send a
signal arriving there exactly on its reported time when launched on that other's
reported time. Every compulsory site must launch on time. Each other site may be
absent or use any delay from its report to the deadline, independently.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
unit tape motion. The delayed-source inverse and census are local. Proved here. -/
theorem fiber {n H : Nat} (f : Fin n → Nat) (cap : ∀ i, f i ≤ H)
    (lip : ∀ i j, f i ≤ f j + Nat.dist i.val j.val) :
    let must := fun i => ∀ j,j≠i → f i≠f j+Nat.dist i.val j.val
    let menu := fun i => if must i then {some (⟨f i,Nat.lt_succ_of_le (cap i)⟩ : Fin (H+1))} else
      insert none ((Finset.univ.filter (fun t : Fin (H+1) => f i≤t.val)).image some)
    (∀ s,Fits f s ↔ ∀ i,s i ∈ menu i) ∧ Nat.card {s : Fin n → Option (Fin (H+1)) // Fits f s}=
      ∏ i,if must i then 1 else H-f i+2 := by
  classical
  intro must menu
  have non (i j : Fin n) (ne : j≠i) : 0<Nat.dist i.val j.val := by
    exact Nat.dist_pos_of_ne (fun h => ne (Fin.ext h.symm))
  have anchor (k : Nat) (i : Fin n) (h : f i≤k) : ∃ j,must j ∧ f i=f j+Nat.dist i.val j.val := by
    induction k generalizing i with
    | zero => refine ⟨i,?_,by simp⟩; intro j ne eq; have := non i j ne; omega
    | succ k ih =>
      by_cases mi : must i; · exact ⟨_,mi,by simp⟩
      obtain ⟨j,nh⟩ := Classical.not_forall.mp mi; obtain ⟨ne,eq⟩ := not_imp.mp nh
      have eq := not_not.mp eq
      obtain ⟨a,ma,fa⟩ := ih j (by have := non i j ne; omega)
      have t : Nat.dist i.val a.val ≤ Nat.dist i.val j.val + Nat.dist j.val a.val := by
        simp only [Nat.dist]; omega
      have b := lip i a
      exact ⟨a,ma,by omega⟩
  have local' s : Fits f s ↔ ∀ i,s i ∈ menu i := by
    constructor
    · rintro ⟨bd,hit⟩ i; by_cases mi : must i
      · obtain ⟨j,t,src,eq⟩ := hit i; have self := bd j j t src; simp at self
        have z := lip i j; have ji : j=i := by by_contra ne; exact mi j ne (by omega)
        subst j; have e : f i=t.val := by simpa using eq
        rw [src]; simp only [menu,mi,ite_true,mem_singleton,Option.some.injEq]; exact Fin.ext e.symm
      · cases e : s i with
        | none => simp [menu,mi]
        | some t => have z := bd i i t e; simpa [menu,mi,e] using z
    · intro conf; have bound i (t : Fin (H+1)) (e : s i=some t) : f i≤t.val := by
        have h := conf i; rw [e] at h; dsimp only [menu] at h; split_ifs at h with mi
        · have eq := Option.some.inj (mem_singleton.mp h); exact (congrArg Fin.val eq).ge
        · simpa using h
      refine ⟨fun i j t e => (lip i j).trans (Nat.add_le_add_right (bound j t e) _),?_⟩
      intro i; obtain ⟨j,mj,eq⟩ := anchor (f i) i le_rfl
      exact ⟨_,_,by simpa [menu,mj] using conf j,eq⟩
  let W := Fintype.piFinset menu
  have equiv : {s : Fin n → Option (Fin (H+1)) // Fits f s} ≃ ↥W := Equiv.subtypeEquivRight
    (fun s => (local' s).trans Fintype.mem_piFinset.symm)
  refine ⟨local',?_⟩; rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe,
    Fintype.card_piFinset]
  apply prod_congr rfl; intro i _; dsimp only [menu]; split_ifs with mi; · simp
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _)]
  have e : (univ.filter (fun t : Fin (H+1) => f i≤t.val)).card=H+1-f i := by
    let v := (univ : Finset (Fin (H+1))).filter (fun t => f i≤t.val)
    have h : v.image Fin.val=Ico (f i) (H+1) := by
      ext j; constructor
      · intro m; obtain ⟨t,tm,rfl⟩ := mem_image.mp m
        exact mem_Ico.mpr ⟨(mem_filter.mp tm).2,t.isLt⟩
      · intro m; obtain ⟨lo,hi⟩ := mem_Ico.mp m
        exact mem_image.mpr ⟨⟨j,hi⟩,mem_filter.mpr ⟨mem_univ _,lo⟩,rfl⟩
    rw [←card_image_of_injective v Fin.val_injective,h,Nat.card_Ico]
  rw [e]; have := cap i; omega

end TapeWave
