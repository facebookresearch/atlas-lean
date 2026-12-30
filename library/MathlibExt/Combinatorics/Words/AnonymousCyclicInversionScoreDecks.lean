/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.Rotate
import Mathlib.Tactic

/-! # Recovering circular bit order from shuffled inversion scores -/

@[expose] public section
namespace InvDeck
open Finset

/-- **A cut ledger changes by the one population or that population minus the length.**
Moving a zero from front to back adds one inversion for each one. Moving a one
subtracts the number of zeroes. The ledger is allowed an arbitrary initial offset.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The ledger uses the cyclic inversion update. Defined here. -/
def tracks (n m : Nat) (w : ZMod n → Bool) (S : ZMod n → ℤ) :=
  ∀ i,S (i+1)=S i+(m:ℤ)-(if w i then (n:ℤ) else 0)

/-- **At coprime weight, even the unordered support of the cut scores identifies the necklace.**
Compare two binary rings of positive common length and known common number of
ones. At coprime population and length, equality of the unindexed sets of scores
forces the indexed profiles and input words to agree after a common phase shift.
Each score residue occurs at one cut, so no multiplicities or cut labels are
needed. The conclusion concerns the anchored integer values, not just residues.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
words. The shuffled-ledger inverse is local. Proved here. -/
theorem align (n m : Nat) [NeZero n] (cop : m.Coprime n) (u v : ZMod n → Bool)
    (S T : ZMod n → ℤ) (su : tracks n m u S) (tv : tracks n m v T)
    (deck : Set.range S = Set.range T) : ∃ d : ZMod n,∀ i,T (d+i)=S i ∧ v (d+i)=u i := by
  have res (P : ZMod n → ℤ) (w : ZMod n → Bool) (h : tracks n m w P) a b :
      (P (a+b) : ZMod n)=(P a:ZMod n)+(m:ZMod n)*b := by
    have nat (k : Nat) : (P (a+(k:ZMod n)) : ZMod n)=(P a:ZMod n)+(m:ZMod n)*k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ,←add_assoc,h]; push_cast; rw [ih]; split_ifs <;> simp <;> ring
    simpa only [ZMod.natCast_zmod_val] using nat b.val
  obtain ⟨d,hd⟩ : S 0 ∈ Set.range T := deck ▸ Set.mem_range_self 0
  have inject : Function.Injective (fun i => (T i : ZMod n)) := by
    intro i j h; have x := res T v tv 0 i; have y := res T v tv 0 j
    change (T i:ZMod n)=(T j:ZMod n) at h; simp only [zero_add] at x y; rw [x,y,add_right_inj] at h
    exact (ZMod.isUnit_iff_coprime m n).2 cop |>.mul_left_cancel h
  have equal i : T (d+i)=S i := by
    obtain ⟨j,hj⟩ : S i ∈ Set.range T := deck ▸ Set.mem_range_self i
    have e := res T v tv d i; have f := res S u su 0 i
    simp only [hd,zero_add] at e f
    have ji : j=d+i := inject (by change (T j:ZMod n)=(T (d+i):ZMod n); rw [hj,e,f])
    exact ji ▸ hj
  refine ⟨d,?_⟩; intro i; refine ⟨equal _,?_⟩; have a := tv (d+i); have b := su i
  rw [add_assoc,equal,equal] at a; have non := Nat.pos_of_ne_zero (NeZero.ne n)
  cases h : v (d+i) <;> cases k : u i <;>
    simp only [h,k,Bool.false_eq_true,ite_false,ite_true] at a b ⊢ <;> omega

/-- **At weight four, two different eight-bit necklaces have identical score multisets.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies words. The failure of uniqueness is local. Proved here. -/
theorem collision :
    let inv := fun (w : List Bool) => (w.sublistsLen 2).count [true,false]
    let u := [false,false,false,true,true,false,true,true]
    let v := [false,false,true,false,false,true,true,true]
    (∀ k : Fin 8,u.rotate k.val≠v) ∧
      ((List.range 8).map (fun k => inv (u.rotate k))).Perm
        ((List.range 8).map (fun k => inv (v.rotate k))) := by decide

end InvDeck
