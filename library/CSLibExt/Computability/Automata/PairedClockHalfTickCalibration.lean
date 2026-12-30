/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Calibrating half a tick on paired cyclic tracks -/

@[expose] public section
namespace HalfTick
open Finset

/-- **A phase translates one track and its one-step complement translates the other.**
The track flag is switched after every half tick.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
deterministic transitions. The two-track phase action is local. Defined here. -/
def action {m : Nat} (p : ZMod m) (s : Bool × ZMod m) : Bool × ZMod m :=
  (!s.1,s.2+(if s.1 then 1-p else p))

/-- **Cross-track observations constrain one phase even when no probe sees the other track.**
A half tick exchanges the two named tracks and applying it twice must advance one
position on each. Each partial reading prescribes an allowed displacement set. The
remaining half-tick maps correspond exactly to phases satisfying the translated
constraints. This counts only square roots that exchange these specific tracks.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
state updates. The phase calibration is local. Proved here. -/
theorem calibrate (m : Nat) [NeZero m] (allow : Bool × ZMod m → Finset (ZMod m)) :
    let valid := fun f : Bool × ZMod m → Bool × ZMod m => ∀ s,
      (f s).1=(!s.1) ∧ f (f s)=(s.1,s.2+1) ∧ (f s).2-s.2 ∈ allow s
    let P := univ.filter (fun p : ZMod m => ∀ x : ZMod m,
      p ∈ allow (false,x) ∧ 1-p ∈ allow (true,x))
    (∀ f,valid f ↔ ∃ p ∈ P,f=action p) ∧ Nat.card {f // valid f}=P.card := by
  classical
  intro valid P
  have criterion f : valid f ↔ ∃ p ∈ P,f=action p := by
    constructor
    · intro ok
      have shift (t : Bool) (x : ZMod m) : f (t,x+1)=((f (t,x)).1,(f (t,x)).2+1) := by
        rw [←(ok (t,x)).2.1]; exact (ok (f (t,x))).2.1
      have atNat (t : Bool) (n : Nat) : (f (t,(n:ZMod m))).2=(f (t,0)).2+n := by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ,shift]; dsimp only; rw [ih]; ring
      have atPos t (x : ZMod m) : (f (t,x)).2=x+(f (t,0)).2 := by
        simpa [add_comm] using atNat t x.val
      let p := (f (false,0)).2
      have first : f (false,0)=(true,p) := Prod.ext (ok _).1 rfl
      have comp : (f (true,0)).2=1-p := by
        have e := congrArg Prod.snd (ok (false,0)).2.1; rw [first,atPos] at e
        dsimp at e; dsimp [p]; linear_combination e
      have eq : f=action p := by
        funext s; rcases s with ⟨t,x⟩; apply Prod.ext (ok _).1
        cases t
        · exact atPos false x
        · exact (atPos true x).trans (congrArg (x+·) comp)
      refine ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩; intro x
      have l := (ok (false,x)).2.2; have r := (ok (true,x)).2.2
      rw [eq] at l r; simpa [action] using And.intro l r
    · rintro ⟨p,h,rfl⟩ ⟨t,x⟩; have obs := (mem_filter.mp h).2 x
      cases t <;> simp [action,obs.1,obs.2,add_assoc]
  refine ⟨criterion,?_⟩
  let e : ↥P ≃ {f // valid f} :=
    { toFun := fun p => ⟨action p.1,(criterion _).2 ⟨p,p.2,rfl⟩⟩
      invFun := fun f => ⟨(f.1 (false,0)).2,by
        obtain ⟨q,h,e⟩ := (criterion _).1 f.2; simpa [e,action] using h⟩
      left_inv := fun p => Subtype.ext (by simp [action])
      right_inv := fun f => Subtype.ext (by
        obtain ⟨q,_,e⟩ := (criterion _).1 f.2; simp [e,action]) }
  simpa using Nat.card_congr e.symm

end HalfTick
