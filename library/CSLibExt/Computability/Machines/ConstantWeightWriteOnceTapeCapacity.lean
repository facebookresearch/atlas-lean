/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-! # Two monotone tape checkpoints of prescribed weights -/

@[expose] public section
namespace LayerWrite
open Finset

/-- **A second write keeps the old marks and encodes both records at the new weight.**
The first record is the entire old marked subset. The extra payload is chosen from
one common alphabet at every old record. Cells may change from zero to one only.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressable tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
indexed tape cells. The checkpoint encoding is local. Defined here. -/
def Fits {I : Type*} (U : Finset I) (r k m : Nat) :=
  ∃ f : (U.powersetCard r × Fin m) → Finset I,Function.Injective f ∧
    ∀ x,f x ∈ U.powersetCard k ∧ x.1.val ⊆ f x

/-- **For $0≤r≤k≤|U|$, the floor of the final-to-initial layer size ratio is an
attainable second-write alphabet size.**
Every final state is used at most once. For the converse, inclusions between the
two weight layers have constant degree on each side. Counting incidences gives a
normalized expansion bound for every family of old records. It supplies distinct
supersets even when each old record has one copy for every new message.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressable tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape locations. The exact two-checkpoint capacity is local. Proved here. -/
theorem capacity {I : Type*} (U : Finset I) (r k m : Nat)
    (rk : r ≤ k) (fit : k ≤ U.card) : Fits U r k m ↔ m ≤ U.card.choose k/U.card.choose r := by
  classical
  let A := U.powersetCard r; let B := U.powersetCard k
  let d := (U.card-r).choose (k-r); let e := k.choose r
  have pa : 0 < A.card := by
    rw [show A=U.powersetCard r from rfl,card_powersetCard]
    exact Nat.choose_pos (rk.trans fit)
  have dega (x) (xm : x ∈ A) : (B.filter (x ⊆ ·)).card=d := by
    obtain ⟨sub,cr⟩ := mem_powersetCard.mp xm
    simpa [B,d,cr] using card_filter_powersetCard_subset x U k sub (by omega)
  have degb (y) (ym : y ∈ B) : (A.filter (· ⊆ y)).card=e := by
    obtain ⟨sub,ck⟩ := mem_powersetCard.mp ym
    have eq : A.filter (· ⊆ y)=y.powersetCard r := by
      ext x; simp only [A,mem_filter,mem_powersetCard]; exact ⟨fun h => ⟨h.2,h.1.2⟩,
        fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩
    rw [eq,card_powersetCard,ck]
  let rel := fun (x y : Finset I) => x ⊆ y
  have balance : A.card*d=B.card*e := card_mul_eq_card_mul rel dega degb
  have criterion : m ≤ U.card.choose k/U.card.choose r ↔ A.card*m ≤ B.card := by
    simpa [A,B,card_powersetCard,Nat.mul_comm] using
      (Nat.le_div_iff_mul_le (k:=A.card) (x:=m) (y:=B.card) pa)
  rw [criterion]; constructor
  · rintro ⟨f,inj,legal⟩
    have le := card_le_card_of_injOn (s:=univ) (t:=B) f (fun x _ => (legal x).1) inj.injOn
    simpa only [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using le
  · intro room; let neighbors (x : A × Fin m) := B.filter (x.1.val ⊆ ·)
    have hall (T : Finset (A × Fin m)) : T.card ≤ (T.biUnion neighbors).card := by
      let F := T.image (fun x => x.1.val); let G := T.biUnion neighbors
      have old {x} (m : x ∈ F) : x ∈ A := by obtain ⟨v,_,rfl⟩ := mem_image.mp m; exact v.1.property
      have new' {y} (m : y ∈ G) : y ∈ B := by
        obtain ⟨v,_,vm⟩ := mem_biUnion.mp m; exact (mem_filter.mp vm).1
      have inc : F.card*d ≤ G.card*e := by
        apply card_mul_le_card_mul rel
        · intro x xm; obtain ⟨v,vm,xv⟩ := mem_image.mp xm
          have sub : B.filter (x ⊆ ·) ⊆ G.bipartiteAbove rel x := by
            intro y ym; obtain ⟨b,xy⟩ := mem_filter.mp ym; exact mem_filter.mpr
              ⟨mem_biUnion.mpr ⟨v,vm,mem_filter.mpr ⟨b,xv ▸ xy⟩⟩,xy⟩
          rw [←dega _ (old xm)]; exact card_le_card sub
        · intro y ym; rw [←degb _ (new' ym)]
          exact card_le_card (filter_subset_filter _ (fun _ m => old m))
      have clones : T.card ≤ F.card*m := by
        have h := card_le_card_of_injOn (s:=T) (t:=F ×ˢ (univ : Finset (Fin m)))
          (fun x => (x.1.val,x.2)) (fun x xm => mem_product.mpr ⟨mem_image_of_mem _ xm,mem_univ _⟩)
          (fun a _ b _ eq => Prod.ext (Subtype.ext (congrArg Prod.fst eq))
            (congrArg (fun p : Finset I × Fin m => p.2) eq))
        simpa using h
      have me : m*e ≤ d := by
        apply Nat.le_of_mul_le_mul_right (c:=A.card) _ pa
        calc m*e*A.card = A.card*m*e := by ring
             _ ≤ B.card*e := Nat.mul_le_mul_right _ room
             _ = d*A.card := by rw [←balance]; ring
      have ep := Nat.choose_pos rk
      exact clones.trans (Nat.le_of_mul_le_mul_right ((by
        calc F.card*m*e = F.card*(m*e) := by ring
             _ ≤ F.card*d := Nat.mul_le_mul_left _ me
             _ ≤ G.card*e := inc) : F.card*m*e ≤ G.card*e) ep)
    obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective neighbors).1 hall
    exact ⟨f,inj,fun x => mem_filter.mp (ok x)⟩

end LayerWrite
