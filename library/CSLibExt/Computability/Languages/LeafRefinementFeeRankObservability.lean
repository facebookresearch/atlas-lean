/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import CSLibExt.Computability.Languages.FixedShapeTerminalRepair
import Mathlib.Tactic

/-! # Observing the rank response to leaf refinements through fees -/

@[expose] public section
namespace RefineRank

/-- **Every original leaf carries the price of replacing it by a binary cherry.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary shapes. Leaf labels in `ShapeRepair.Tree` are prices here. -/
abbrev Tree := ShapeRepair.Tree Nat

/-- **Horton–Strahler order takes the larger child order, adding one exactly on equality.**
Use zero at leaves; prices do not enter the order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary forks. This is the classical branching-order convention. Defined here. -/
def rank : Tree → Nat
  | .leaf _ => 0 | .fork l r => max (rank l) (rank r)+(if rank l=rank r then 1 else 0)

/-- **A refinement mask makes one independent binary choice at each original leaf.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered children. The leaf choices are local. Defined here. -/
def Mask : Tree → Type | .leaf _ => Bool | .fork l r => Mask l × Mask r

/-- **Selected leaves expand once, and their prices add across the two child subtrees.**
The two newly created leaves have no additional fee and are not selected again.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered parse shapes. This priced one-step growth is local. Defined here. -/
def grow : (t : Tree) → Mask t → Tree × Nat
  | .leaf c, b => Bool.rec (.leaf c,0) (.fork (.leaf 0) (.leaf 0),c) b
  | .fork l r,m => let x := grow l m.1; let y := grow r m.2; (.fork x.1 y.1,x.2+y.2)

/-- **The Boolean response of a fork is fixed by its two initial child orders.**
Equal orders require both child increases; at a difference of one either suffices.
At a greater gap only the higher child can raise the parent order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered forks. The response rule is local. Defined here. -/
def response (a b : Nat) (l r : Bool) :=
  if a=b then l && r else if a=b+1 ∨ b=a+1 then l || r else if b<a then l else r

/-- **Each refinement mask is classified by propagating its leaf choices through the forks.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary parses. The change indicator is local. Defined here. -/
def rise : (t : Tree) → Mask t → Bool
  | .leaf _,b => b
  | .fork l r,m => response (rank l) (rank r) (rise l m.1) (rise r m.2)

/-- **The two fee supports retain every attainable total for each order-change outcome.**
At a leaf the unchanged and expanded choices have fees zero and the leaf price. At
a fork feasible pairs of child fees add. Equal totals remain a single observation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary forks. The outcome-indexed fee sets are local. Defined here. -/
def fees : Tree → Bool → Finset Nat
  | .leaf c,b => {if b then c else 0}
  | .fork l r,b => (Finset.univ : Finset (Bool × Bool)).biUnion (fun e =>
      if response (rank l) (rank r) e.1 e.2=b then
        ((fees l e.1).product (fees r e.2)).image (fun z => z.1+z.2) else ∅)

/-- **A total fee reveals rank growth precisely when the two attainable fee sets are disjoint.**
For a finite priced binary tree each original leaf may independently grow into a
cherry. The rank stays fixed or rises once. The two fee sets are exact for these
outcomes, even with zero prices or several masks paying the same total.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary parses. The fee-only observation test is local. Proved here. -/
theorem observe (t : Tree) :
    (∀ m,rank (grow t m).1=rank t+(rise t m).toNat) ∧
      (∀ b c,c ∈ fees t b ↔ ∃ m,rank (grow t m).1=rank t+b.toNat ∧ (grow t m).2=c) ∧
      ((∃ g : Nat → Bool,∀ m,g (grow t m).2=rise t m) ↔ Disjoint (fees t false) (fees t true)) := by
  have change' t (m : Mask t) : rank (grow t m).1=rank t+(rise t m).toNat := by
    induction t with
    | leaf c => cases m <;> simp [grow,rise,rank]
    | fork l r il ir =>
      change (max (rank (grow l m.1).1) (rank (grow r m.2).1)+_) = _
      simp only [rank,il,ir,rise,response]
      cases hl : rise l m.1 <;> cases hr : rise r m.2 <;>
        split_ifs <;> simp_all <;> omega
  have attain t b c : c ∈ fees t b ↔ ∃ m,rise t m=b ∧ (grow t m).2=c := by
    induction t generalizing b c with
    | leaf p => constructor
                · intro h; refine ⟨b,rfl,?_⟩; cases b <;> simpa [fees,grow,eq_comm] using h
                · rintro ⟨m,rfl,rfl⟩; cases m <;> simp [fees,rise,grow]
    | fork l r il ir =>
      constructor
      · intro h; obtain ⟨⟨a,b'⟩,_,m⟩ := Finset.mem_biUnion.mp h
        split_ifs at m with passed
        · obtain ⟨⟨u,v⟩,uv,rfl⟩ := Finset.mem_image.mp m
          obtain ⟨xu,xh,xc⟩ := (il _ _).1 (Finset.mem_product.mp uv).1
          obtain ⟨yv,yh,yc⟩ := (ir _ _).1 (Finset.mem_product.mp uv).2
          exact ⟨(xu,yv),by simpa only [rise,xh,yh] using passed,by simp [grow,xc,yc]⟩
        · simp at m
      · rintro ⟨⟨u,v⟩,rfl,rfl⟩; apply Finset.mem_biUnion.mpr
        refine ⟨(rise l u,rise r v),Finset.mem_univ _,?_⟩
        dsimp only [rise,grow]; simp only [ite_true]
        exact Finset.mem_image.mpr ⟨((grow l u).2,(grow r v).2),Finset.mem_product.mpr
          ⟨(il ..).2 ⟨u,rfl,rfl⟩,(ir ..).2 ⟨v,rfl,rfl⟩⟩,rfl⟩
  refine ⟨change' t,?_,?_⟩
  · intro b c; rw [attain]; apply exists_congr; intro m; rw [change']; constructor
    · rintro ⟨e,h⟩; exact ⟨by rw [e],h⟩
    · rintro ⟨e,h⟩; refine ⟨?_,h⟩; cases b <;> cases v : rise t m <;> simp_all
  · constructor
    · rintro ⟨g,h⟩; apply Finset.disjoint_left.mpr; intro k f y
      obtain ⟨m,hf,cf⟩ := (attain t false k).1 f; obtain ⟨v,hy,cy⟩ := (attain t true k).1 y
      have e := h m; have q := h v; rw [cf,hf] at e; rw [cy,hy] at q; simp_all
    · intro sep; refine ⟨fun k => decide (k ∈ fees t true),?_⟩; intro m
      have mem := (attain t (rise t m) (grow t m).2).2 ⟨m,rfl,rfl⟩
      cases e : rise t m with
      | true => simpa [e] using mem
      | false => rw [e] at mem; simp [Finset.disjoint_left.mp sep mem]

end RefineRank
