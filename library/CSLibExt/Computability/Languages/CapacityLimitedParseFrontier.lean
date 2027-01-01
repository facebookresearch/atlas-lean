/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.AnchoredParseTripleBlindClades
public import CSLibExt.Computability.Languages.MinimumSharedParseDirectory
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Minimum frontiers of a binary parse with a per-piece capacity

An ordered binary parse with a nonnegative size at each terminal is a `ParseDirectory.Tree Nat`; the
capacity constraint concerns the total size of a subtree, not its number of leaves. A frontier is an
`AnchorClade.Tree`: a tip keeps a whole subtree and a fork partitions both child subtrees. Its
number of pieces is `AnchorClade.width`. -/

@[expose] public section
namespace ParseCapacity
open AnchorClade (width)

/-- **Subtree mass is the sum of the terminal sizes.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the binary shape model. Defined here. -/
def mass : ParseDirectory.Tree Nat → Nat
  | .leaf n => n | .fork l r => mass l+mass r

/-- **A legal cut has only fitting pieces and follows the original binary forks.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered parse shapes. Defined here. -/
def Legal (B : Nat) : ParseDirectory.Tree Nat → AnchorClade.Tree → Prop
  | t,.tip => mass t≤B | .leaf _,.fork _ _ => False
  | .fork l r,.fork a b => Legal B l a ∧ Legal B r b

/-- **Refinement only subdivides retained pieces and never joins them back together.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary child positions. Defined here. -/
def Refines : AnchorClade.Tree → AnchorClade.Tree → Prop
  | .tip,_ => True | .fork _ _,.tip => False | .fork a b,.fork u v => Refines a u ∧ Refines b v

/-- **The capacity cut retains each first fitting subtree and otherwise descends.**
On a leaf it returns one piece even if no legal partition exists.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes binary parse shapes. Defined here. -/
def stop (B : Nat) : ParseDirectory.Tree Nat → AnchorClade.Tree
  | .leaf _ => .tip
  | .fork l r => if mass l+mass r≤B then .tip else .fork (stop B l) (stop B r)

/-- **Overflow counts the internal nodes whose mass exceeds the capacity.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the binary trees. Defined here. -/
def overflow (B : Nat) : ParseDirectory.Tree Nat → Nat
  | .leaf _ => 0 | .fork l r => (if B<mass l+mass r then 1 else 0)+overflow B l+overflow B r

/-- **Largest terminal size is the smallest capacity at which a cut can exist.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tree terminals. Defined here. -/
def largest : ParseDirectory.Tree Nat → Nat
  | .leaf n => n | .fork l r => max (largest l) (largest r)

/-- **Every legal frontier refines the capacity cut, with equality exactly at minimum size.**
If even one terminal is too large, no cut can meet the bound. Otherwise the minimum
frontier is unique and its number of pieces is one plus the count of overflowing forks.
Zero-size terminals and zero capacity are included.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes full binary tree shapes. Proved here. -/
theorem minimum (B : Nat) (t : ParseDirectory.Tree Nat) :
    ((∃ c,Legal B t c) ↔ largest t≤B) ∧
    (largest t≤B → Legal B t (stop B t)) ∧ width (stop B t)=1+overflow B t ∧
    ∀ c,Legal B t c → Refines (stop B t) c ∧ width (stop B t)≤width c ∧
      (width c=width (stop B t) ↔ c=stop B t) := by
  have positive (c : AnchorClade.Tree) : 0<width c := by induction c <;> simp [width]; omega
  have mono {c d : AnchorClade.Tree} (h : Refines c d) :
      width c≤width d ∧ (width d=width c ↔ d=c) := by
    induction c generalizing d with
    | tip => cases d with
      | tip => simp
      | fork x y => have := positive x; have := positive y; simp [width]; omega
    | fork a b ia ib => cases d with
      | tip => contradiction
      | fork u v => obtain ⟨x,eq⟩ := ia h.1; obtain ⟨y,ey⟩ := ib h.2
                    simp only [width,AnchorClade.Tree.fork.injEq]; grind
  have clear (v : ParseDirectory.Tree Nat) (h : mass v≤B) : overflow B v=0 := by
    induction v with
    | leaf => rfl
    | fork l r il ir => change mass l+mass r≤B at h
                        simp [overflow,il (by omega),ir (by omega)]; omega
  have spec (v : ParseDirectory.Tree Nat) :
      (largest v≤B → Legal B v (stop B v)) ∧ width (stop B v)=1+overflow B v ∧
      ∀ c,Legal B v c → largest v≤B ∧ Refines (stop B v) c := by
    induction v with
    | leaf n => refine ⟨fun h => h,rfl,?_⟩; rintro (_|⟨a,b⟩) h
                · exact ⟨h,trivial⟩
                · contradiction
    | fork l r il ir =>
      have big : ∀ u,largest u≤mass u := by
        intro u; induction u <;> simp_all [largest,mass]; omega
      have mx : largest (.fork l r)=max (largest l) (largest r) := rfl
      by_cases fit : mass l+mass r≤B
      · have lm := big l; have rm := big r; simp only [stop,ite_eq_left fit,overflow]
        rw [clear l (by omega),clear r (by omega),ite_eq_right (by omega : ¬B<mass l+mass r)]
        exact ⟨fun _ => fit,rfl,fun _ _ => ⟨by rw [mx]; omega,trivial⟩⟩
      · simp only [stop,ite_eq_right fit,overflow,ite_eq_left (by omega : B<mass l+mass r)]
        refine ⟨fun h => ⟨il.1 (by rw [mx] at h; omega),ir.1 (by rw [mx] at h; omega)⟩,?_,?_⟩
        · simp only [width,il.2.1,ir.2.1]; omega
        · rintro (_|⟨u,v⟩) h
          · exact (fit h).elim
          · obtain ⟨x,a⟩ := il.2.2 u h.1; obtain ⟨y,b⟩ := ir.2.2 v h.2
            exact ⟨by rw [mx]; omega,a,b⟩
  obtain ⟨valid,sz,ref⟩ := spec t
  exact ⟨⟨fun ⟨c,h⟩ => (ref c h).1,fun h => ⟨_,valid h⟩⟩,valid,sz,fun c h =>
    ⟨(ref c h).2,mono (ref c h).2⟩⟩

end ParseCapacity
