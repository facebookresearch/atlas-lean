/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

namespace InformationTheory

open Finset

/-- **Successor queues encode a cyclic Markov type without loss.**
Write a nonempty word over a finite alphabet as a first letter and a list of remaining letters.
Close the walk by returning to its first letter. For each symbol record, in traversal order,
the destinations of all steps leaving that symbol. These queues and the first symbol determine
the entire word. If transition multiplicities are fixed, each queue permutes a fixed row list.
Any finite collection of such words therefore has cardinality at most the alphabet size times
the product over symbols of the numbers of distinct row permutations. Repeated destinations
are counted only once per distinct ordering.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.3(b–c), p. 175. Part (c) asks to show that a cycle
of the Markov type class is determined by its starting node together with, at every vertex, the
sequence in which it leaves that vertex; the first conjunct states this for words and their cyclic
successor lists. The bound by the alphabet size times the product of the numbers of distinct row
orderings, the counting step that the exercise then combines with Stirling's approximation, is
derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem markov_type_queues {X : Type*} [Fintype X] [DecidableEq X] :
    let out := fun (a : X) (l : List X) (i : X) =>
      (((a :: l).zip l).filter (fun z => z.1 = i)).map Prod.snd
    let code := fun w : X × List X => (w.1, out w.1 (w.2 ++ [w.1]))
    Function.Injective code ∧ ∀ (rows : X → List X) (C : Finset (X × List X)),
      (∀ w ∈ C, ∀ i j, ((code w).2 i).count j = (rows i).count j) →
      C.card ≤ Fintype.card X * ∏ i, (rows i).permutations.toFinset.card := by
  intro out code
  have step a b l i : out a (b::l) i=if a=i then b::out b l i else out b l i := by
    by_cases h : a=i <;> simp [out,h]
  have recover (a : X) (l m : List X) : out a l=out a m → l=m := by
    induction l generalizing a m with
    | nil =>
      cases m with
      | nil => simp
      | cons b m => intro h; have z := congrFun h a; simp [out,step] at z
    | cons b l ih =>
      cases m with
      | nil => intro h; have z := congrFun h a; simp [out,step] at z
      | cons c m =>
        intro h; have atA := congrFun h a; simp only [step,ite_true, List.cons.injEq] at atA
        obtain ⟨rfl,tail⟩ := atA; congr 1; apply ih b m; funext i
        by_cases eq : i=a
        · simpa [eq] using tail
        · have z := congrFun h i; simpa [step,Ne.symm eq] using z
  have inject : Function.Injective code := by
    rintro ⟨a,l⟩ ⟨b,m⟩ h
    obtain ⟨rfl,hq⟩ := Prod.mk.inj h
    have hm := recover a (l++[a]) (m++[a]) hq
    exact congrArg (Prod.mk a) (List.append_cancel_right hm)
  refine ⟨inject,?_⟩; intro rows C h
  let S := fun i => (rows i).permutations.toFinset
  let enc : C → X × ((i : X) → S i) := fun w => (w.val.1,fun i => ⟨(code w.val).2 i,
    List.mem_toFinset.mpr (List.mem_permutations.mpr (List.perm_iff_count.mpr (h _ w.property i)))⟩)
  have inj : Function.Injective enc := by
    intro x y eq; apply Subtype.ext; apply inject; apply Prod.ext
    · exact congrArg (fun z : X × ((i : X) → S i) => z.1) eq
    · funext i; exact congrArg (fun z : X × ((i : X) → S i) => (z.2 i).val) eq
  simpa [S,Fintype.card_prod,Fintype.card_pi] using Fintype.card_le_of_injective enc inj

end InformationTheory
