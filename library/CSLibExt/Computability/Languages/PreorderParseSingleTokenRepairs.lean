/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ParseFrontierCutIncidence
public import MathlibExt.Combinatorics.Words.BalancedFactorExtremeReturns
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Single-token repairs in binary preorder serializations -/

@[expose] public section
namespace PreRepair
open TreeFrontier (Shape)
open EqualReturns (height)

/-- **Preorder writes a fork bit before its children and a leaf bit at a terminal.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary parse trees. Defined here. -/
def code : Shape → List Bool
  | .leaf => [false] | .fork l r => true::(code l++code r)

@[local simp] private theorem height_nil : height []=0 := rfl

private theorem height_cons (b : Bool) (s : List Bool) :
    height (b::s)=(if b then 1 else -1)+height s := by
  cases b <;> simp [height] <;> omega

/-- **A site is a repair precisely when its corrected total and both prefix margins are legal.** The
height of a word is its number of fork bits minus its number of leaf bits. On a prefix of a valid
single-tree code, one plus the height is the number of pending slots: a single tree starts with one
and ends with none. A flip changes the height by plus or minus two only after that position. Every
accepted repair is a genuine ordered tree code. Conversely each permitted position supplies a
different repaired word. In particular an input with the wrong total for both possible directions
has no one-token repair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes binary parse shapes. Proved here. -/
theorem repairs (w : List Bool) :
    let delta := fun i : Fin w.length => if w[i] then (-2:Int) else 2
    let ok := fun i : Fin w.length => height w+delta i= -1 ∧ ∀ j<w.length,
      0≤height (w.take j)+(if i.val<j then delta i else 0)
    (∀ i : Fin w.length,(∃ t,code t=w.modify i.val (!·)) ↔ ok i) ∧
    Function.Injective (fun i : Fin w.length => w.modify i.val (!·)) := by
  intro delta ok
  let good (d : Nat) (v : List Bool) := (d:Int)+height v=0 ∧
    ∀ j<v.length,0<(d:Int)+height (v.take j)
  have step (d : Nat) (b : Bool) (s) : good (d+1) (b::s) ↔ good (d+if b then 2 else 0) s := by
    simp only [good,height_cons,List.length_cons]; constructor
    · rintro ⟨eq,h⟩; constructor
      · cases b <;> simp_all; omega
      · intro j jl; have z := h (j+1) (by omega); cases b <;> simp [height_cons] at * <;> omega
    · rintro ⟨eq,h⟩; constructor
      · cases b <;> simp_all; omega
      · intro j jl; cases j with
        | zero => simp
        | succ j =>
          have z := h j (by omega)
          cases b <;> simp only [List.take_succ_cons,height_cons,ite_true,Bool.false_eq_true,
            ite_false,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_zero] at z ⊢ <;> omega
  have parse (s : List Bool) (d : Nat) (g : good d s) :
      ∃ ts : List Shape,ts.length=d ∧ ts.flatMap code=s := by
    induction s generalizing d with
    | nil => have h := g.1; simp only [height_nil,add_zero,Int.natCast_eq_zero] at h
             exact ⟨[],h.symm,rfl⟩
    | cons b s ih => cases d with
      | zero => have bad := g.2 0 (by simp); simp at bad
      | succ d => obtain ⟨ts,sz,e⟩ := ih _ ((step ..).1 g); cases b with
        | false => exact ⟨.leaf::ts,by simp_all,by simp [code,e]⟩
        | true => cases ts with
          | nil => simp at sz
          | cons l ts => cases ts with
            | nil => simp at sz
            | cons r t => exact ⟨.fork l r::t,by simp_all,by simp [code] at *; grind⟩
  have consume (t : Shape) (s : List Bool) (d : Nat) : good (d+1) (code t++s) ↔ good d s := by
    induction t generalizing d s with
    | leaf => exact step d false s
    | fork l r il ir =>
      simp only [code,List.cons_append,List.append_assoc]; rw [step]
      exact (il (code r++s) (d+1)).trans (ir s d)
  have tree (s) : (∃ t,code t=s) ↔ good 1 s := by
    constructor
    · rintro ⟨t,rfl⟩; simpa using (consume t [] 0).2 (by simp [good])
    · intro g; obtain ⟨ts,sz,e⟩ := parse _ _ g; obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp sz
      exact ⟨t,by simpa using e⟩
  have diff (s : List Bool) (i : Nat) : height (s.modify i (!·))=height s+
      (s[i]?.map (fun b => if b then (-2:Int) else 2)).getD 0 := by
    induction s generalizing i with
    | nil => simp
    | cons b s ih => cases i <;> cases b <;> simp [height_cons,ih] <;> omega
  constructor
  · intro i; rw [tree]; simp only [good,List.length_modify,List.take_modify,diff,ok]
    have get (j : Nat) : (w.take j)[i.val]?=(if i.val<j then some w[i] else none) := by
      by_cases h : i.val<j <;> simp [h]
    simp only [get,List.getElem?_eq_getElem i.isLt,Option.map_some,Option.getD_some]; constructor
    · rintro ⟨sum,h⟩; refine ⟨by dsimp [delta]; omega,?_⟩; intro j jl; have z := h j jl
      by_cases lt : i.val<j <;> simp [lt,delta] at * <;> omega
    · rintro ⟨sum,h⟩; refine ⟨by dsimp [delta] at *; omega,?_⟩; intro j jl; have z := h j jl
      by_cases lt : i.val<j <;> simp [lt,delta] at * <;> omega
  · intro i j e; by_contra ne; have diff : i.val≠j.val := fun h => ne (Fin.ext h)
    have eq := congrArg (fun l : List Bool => l[i.val]?) e
    simp [Ne.symm diff,i.isLt] at eq

/-- **Each eligible flip position gives one distinct repair word.**
The same test covers a flip in either direction. The empty input has no sites.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary tree shapes. Proved here. -/
theorem census (w : List Bool) :
    let F := (Finset.univ : Finset (Fin w.length)).filter (fun i =>
      let d := if w[i] then (-2:Int) else 2
      height w+d= -1 ∧ ∀ j ∈ Finset.range w.length,0≤height (w.take j)+(if i.val<j then d else 0))
    let out := F.image (fun i => w.modify i.val (!·))
    out.card=F.card ∧ ∀ u,u ∈ out ↔ (∃ i : Fin w.length,u=w.modify i.val (!·)) ∧ ∃ t,code t=u := by
  intro F out; obtain ⟨key,inj⟩ := repairs w
  refine ⟨Finset.card_image_of_injective _ inj,?_⟩; intro u
  have mem (i : Fin w.length) : i ∈ F ↔ ∃ t,code t=w.modify i.val (!·) := by
    rw [key]; simp [F]
  constructor
  · intro h; obtain ⟨i,hit,rfl⟩ := Finset.mem_image.mp h; exact ⟨⟨i,rfl⟩,(mem i).1 hit⟩
  · rintro ⟨⟨i,rfl⟩,t⟩; exact Finset.mem_image.mpr ⟨i,(mem i).2 t,rfl⟩

end PreRepair
