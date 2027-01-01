/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.AnchoredParseTripleBlindClades
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Reconstructing an ordered binary shape from adjacent leaf distances -/

@[expose] public section
namespace CherryGap

/-- **An ordered parse is a leaf or an ordered pair of complete subparses.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
full binary parse trees. The unlabelled shape is `AnchorClade.Tree`. -/
abbrev Tree := AnchorClade.Tree

/-- **The first leaf depth follows only left children.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary parses. The boundary count is local. Defined here. -/
def ld : Tree → Nat | .tip => 0 | .fork l _ => ld l+1
/-- **The final leaf depth follows only right children.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary parses. The boundary count is local. Defined here. -/
def rd : Tree → Nat | .tip => 0 | .fork _ r => rd r+1

/-- **The observation lists the edge distances between consecutive leaves.**
Crossing a fork climbs the right boundary of its left child and descends the left
boundary of its right child. No distance from the root to any leaf is reported.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered parse shapes. The neighboring path observations are local. Defined here. -/
def gaps : Tree → List Nat
  | .tip => [] | .fork l r => gaps l++(rd l+ld r+2)::gaps r

private def paths : Tree → List Bool → List (List Bool)
  | .tip,s => [s] | .fork l r,s => paths l (false::s)++paths r (true::s)

private def next (s : List Bool) (k : Nat) :=
  List.replicate (k-(s.takeWhile id).length-2) false ++ true::(s.dropWhile id).tail

private def scan (s : List Bool) : List Nat → List (List Bool)
  | [] => [s] | k::d => s::scan (next s k) d

/-- **Consecutive leaf distances determine the entire full ordered parse shape.**
Starting at a leaf address, the next gap fixes the next leaf: rise past its final
right turns and the first left turn, then descend as far as the gap allows. The
unknown number of initial left turns is unique because the last address has only
right turns. Thus root-to-leaf distances are not needed, even at the endpoints.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered binary parses. The inverse distance proof is local. Proved here. -/
theorem identify (u v : Tree) : gaps u=gaps v ↔ u=v := by
  have jump (i j : Nat) s : next (List.replicate i true++false::s) (i+j+2)=
      List.replicate j false++true::s := by
    have take : ((List.replicate i true++false::s).takeWhile id)=List.replicate i true := by
      induction i with | zero => rfl | succ i ih => simp [List.replicate_succ,ih]
    have drop : ((List.replicate i true++false::s).dropWhile id)=false::s := by
      induction i with | zero => rfl | succ i ih => simp [List.replicate_succ,ih]
    simp [next,take,drop]; omega
  have join (a b : List Nat) s k : scan s (a++k::b)=
      scan s a++scan (next (a.foldl next s) k) b := by
    induction a generalizing s with
    | nil => rfl
    | cons j a ih => simp only [List.cons_append,scan,List.foldl_cons,ih]
  have rep (n) (a : Bool) s : List.replicate n a++a::s=List.replicate (n+1) a++s := by
    rw [List.replicate_succ',List.append_assoc]; rfl
  have decode (t : Tree) s :
      (gaps t).foldl next (List.replicate (ld t) false++s)=List.replicate (rd t) true++s ∧
      scan (List.replicate (ld t) false++s) (gaps t)=paths t s := by
    induction t generalizing s with
    | tip => exact ⟨rfl,rfl⟩
    | fork l r il ir =>
      obtain ⟨ll,lp⟩ := il (false::s); obtain ⟨rr,rp⟩ := ir (true::s)
      simp only [gaps,ld,rd,←rep,paths,List.foldl_append,List.foldl_cons,join,ll,lp,
        jump,rr,rp,true_and]
  have compare' (a b : Tree) (h : gaps a=gaps b) (le : ld a ≤ ld b) : paths a []=paths b [] := by
    let s := List.replicate (ld b-ld a) false
    have start : List.replicate (ld a) false++s=List.replicate (ld b) false := by
      dsimp only [s]; rw [←List.replicate_add, Nat.add_sub_of_le le]
    obtain ⟨endA,listA⟩ := decode a s; obtain ⟨endB,listB⟩ := decode b []
    simp only [start,h,List.append_nil] at endA endB listA listB
    have sameEnd := endA.symm.trans endB
    have eqn : ld b-ld a=0 := by
      have c := congrArg (List.count false) sameEnd
      simpa [s,List.count_append,List.count_replicate] using c
    have nil : s=[] := by simp [s,eqn]
    rw [nil] at listA
    exact listA.symm.trans listB
  have suffixPath (t : Tree) (s extra : List Bool) :
      paths t (s++extra)=(paths t s).map (·++extra) := by
    induction t generalizing s with
    | tip => rfl
    | fork l r il ir => simp only [paths,List.map_append,←il,←ir,List.cons_append]
  have non (t : Tree) s : 0 < (paths t s).length := by
    induction t generalizing s <;> simp_all [paths]
  have split (l r : Tree) b : ((paths (.fork l r) []).filterMap (fun p =>
      if p.getLast?=some b then some p.dropLast else none))=paths (if b then r else l) [] := by
    simp only [paths]
    rw [show paths l [false]=_ from suffixPath l [] [false],
      show paths r [true]=_ from suffixPath r [] [true]]
    cases b <;> simp [List.filterMap_append,List.filterMap_map]
  have inj (a b : Tree) (e : paths a []=paths b []) : a=b := by
    induction a generalizing b with
    | tip => cases b with
      | tip => rfl
      | fork l r =>
        have n := congrArg List.length e
        simp only [paths,List.length_singleton,List.length_append] at n
        have h1 := non l [false]; have h2 := non r [true]; omega
    | fork l r il ir => cases b with
      | tip =>
        have n := congrArg List.length e
        simp only [paths,List.length_singleton,List.length_append] at n
        have h1 := non l [false]; have h2 := non r [true]; omega
      | fork x y =>
        have side b := (split l r b).symm.trans ((congrArg _ e).trans (split x y b))
        exact congrArg₂ AnchorClade.Tree.fork (il _ (side false)) (ir _ (side true))
  refine ⟨fun h => inj _ _ ?_,fun h => congrArg gaps h⟩
  rcases le_total (ld u) (ld v) with l|l
  · exact compare' u v h l
  · exact (compare' v u h.symm l).symm

end CherryGap
