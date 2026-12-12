/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Basic
public import CSLibExt.Computability.Languages.ParseFrontierCutIncidence
import Mathlib.Tactic

/-! # An erasure code from inorder fork spans -/

@[expose] public section
namespace ForkErasure

/- **An ordered full binary parse records a leaf or two ordered subparses.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary parse shapes. We use `TreeFrontier.Shape`. -/
open TreeFrontier (Shape)

/-- **Each internal fork contributes one gap between consecutive leaves.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary branching. The gap count is local. Defined here. -/
def size : Shape → Nat
  | .leaf => 0 | .fork a b => size a+1+size b

/-- **At each inorder gap report the total fork count below its separating fork, itself included.**
The gap just after the left subparse is assigned to the root. Out-of-range readings
are zero; such readings are not needed by the reconstruction theorem.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered terminal yields. The fork-span readout is local. Defined here. -/
def span : Shape → Nat → Nat
  | .leaf,_ => 0
  | .fork a b,i => if i < size a then span a i else if i=size a then size (.fork a b)
    else span b (i-size a-1)

private def comb : Nat → Shape
  | 0 => .leaf | n+1 => .fork (comb n) .leaf

/-- **One erased span is correctable; any two holes may hide a rotation.**
The leaf count is known. In the sharpness statement the three parameters count the
forks strictly before the first hole, between holes, and after the second hole.
Thus the witnesses have the required size for every pair, not just adjacent gaps.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary parses. The uniform erasure guarantee is local. Proved here. -/
theorem erasures :
    (∀ (s t : Shape) (h : Nat),size s=size t →
      (∀ i < size s,i≠h → span s i=span t i) → s=t) ∧
    ∀ l m r : Nat,∃ s t : Shape,size s=l+m+r+2 ∧ size t=size s ∧
      ∀ i,span s i≠span t i ↔ i=l ∨ i=l+m+1 := by
  have bound t i : span t i≤size t := by
    induction t generalizing i with
    | leaf => rfl
    | fork a b ih jh =>
      have := ih i; have := jh (i-size a-1); dsimp only [span,size]; split_ifs <;> omega
  have peak a b i : span (.fork a b) i=size (.fork a b) ↔ i=size a := by
    have le1 := bound a i; have le2 := bound b (i-size a-1)
    dsimp only [span,size]; split_ifs <;> omega
  constructor
  · intro s; induction s with
    | leaf => intro t h sz _; cases t <;> simp_all [size]; omega
    | fork a b ia ib =>
      intro t hole sz obs; cases t with
      | leaf => simp [size] at sz
      | fork c d =>
        have root : size a=size c := by
          by_contra ne; have l : size a < size (.fork a b) := by simp [size]; omega
          have r : size c < size (.fork a b) := by rw [sz]; simp [size]; omega
          by_cases hh : size a=hole
          · have e := obs _ r (by omega : size c≠hole); rw [(peak c d _).2 rfl,←sz] at e
            exact ne ((peak a b _).1 e).symm
          · have e := obs _ l hh; rw [(peak a b _).2 rfl,sz] at e; exact ne ((peak c d _).1 e.symm)
        have bs : size b=size d := by simp only [size] at sz; omega
        congr 1
        · apply ia c hole root; intro i hi nh; have e := obs i (by simp [size]; omega) nh
          simpa [span,hi,show i < size c by omega] using e
        · apply ib d (hole-(size a+1)) bs; intro i hi nh
          let j := size a+1+i; have jl : j < size (.fork a b) := by dsimp [j,size]; omega
          have e := obs j jl (by dsimp [j]; omega); simp only [span,←root] at e
          have small : ¬ j < size a := by dsimp [j]; omega
          have ne : j≠size a := by dsimp [j]; omega
          simpa only [small,ite_false,ne,show j-size a-1=i by dsimp [j]; omega] using e
  · intro l m r
    have cs n : size (comb n)=n := by
      induction n with | zero => rfl | succ n ih => simp [comb,size,ih]
    let a := comb l; let b := comb m; let c := comb r
    refine ⟨.fork (.fork a b) c,.fork a (.fork b c),by simp [a,b,c,size,cs]; omega,
      by simp [a,b,c,size,cs]; omega,?_⟩
    intro i; simp only [span,size,show size a=l from cs l,show size b=m from cs m,
      show size c=r from cs r]; split_ifs <;> try omega
    grind

end ForkErasure
