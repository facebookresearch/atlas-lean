/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Initial counter windows of guarded counter traces -/

@[expose] public section
namespace CounterWindow

/-- **The trace alphabet separates updates from branch observations of a single counter.**
A positive guard or decrement requires a strictly positive current value. All values in a
successful run are nonnegative integers; the zero guard changes no register.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 6, counter machines, p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise gives
the counter instructions and zero test. Defined here. -/
inductive Op where
  | inc | dec | nop | zero | pos
  deriving DecidableEq

/-- **Replay either returns a final counter value or fails at a false guard or illegal decrement.**
The input stands for an already chosen branch trace, not a search through a counter
program. The empty trace accepts every natural start.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 6, counter machines, p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
describes nonnegative counter operations. Defined here. -/
def replay : List Op → Nat → Option Nat
  | [],n => some n | .inc::s,n => replay s (n+1) | .nop::s,n => replay s n
  | .dec::_s,0 => none | .dec::s,n+1 => replay s n
  | .zero::s,n => if n=0 then replay s n else none
  | .pos::s,n => if n=0 then none else replay s n

/-- **The summary records net displacement, a lower floor, and all required zero-test equalities.**
The integer coordinate is relative to the starting counter. A pin $z$ requires the start to
equal $z$. Distinct inconsistent pins may occur.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 6, counter machines, p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
the guarded counter model. Defined here. -/
def form : List Op → Int × Int × List Int
  | [] => (0,0,[])
  | t::s => let (d,l,ps) := form s
            match t with
            | .inc => (d+1,max 0 (l-1),ps.map (·-1))
            | .dec => (d-1,max 1 (l+1),ps.map (·+1))
            | .nop => (d,l,ps) | .pos => (d,max 1 l,ps) | .zero => (d,l,0::ps)

/-- **Feasible starts form a ray when `form s` has no pins, and a singleton or the empty set
otherwise.** The floor of `form s` is nonnegative. A replay succeeds exactly at or above the
floor and at every pinned value, and then adds the
net displacement. Among starts at most $B$, the unpinned ray has its truncated interval
size. A pinned trace has one start exactly when every pin agrees with the first, which
must meet the floor and the bound. This covers incompatible tests and illegal decrements.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 6, counter machines, p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
specifies guard and update semantics. Proved here. -/
theorem window (s : List Op) (B : Nat) :
    let (d,l,ps) := form s
    (0≤l) ∧ (∀ n f,replay s n=some f ↔ l≤(n:Int) ∧ (∀ p ∈ ps,p=n) ∧ (f:Int)=n+d) ∧
    ((Finset.range (B+1)).filter (fun n => (replay s n).isSome)).card=
      match ps with
      | [] => B+1-l.toNat
      | p::rest => if l≤p ∧ p≤(B:Int) ∧ ∀ z ∈ rest,z=p then 1 else 0 := by
  have spec (v : List Op) (n : Nat) : 0≤(form v).2.1 ∧
      ((replay v n).isSome ↔ (form v).2.1≤(n:Int) ∧ ∀ p ∈ (form v).2.2,p=n) ∧
      ∀ f,replay v n=some f → (f:Int)=n+(form v).1 := by
    induction v generalizing n with
    | nil => simp [form,replay]
    | cons op v ih =>
      rcases e : form v with ⟨d,l,ps⟩; have H := ih; simp only [e] at H
      have floor := (H 0).1
      cases n with
      | zero => have h0 := H 0; have h1 := H 1
                cases op <;> simp [form,replay,e] at * <;> grind
      | succ n =>
        have h0 := H n; have h1 := H (n+1); have h2 := H (n+1+1)
        cases op <;> simp [form,replay,e] at * <;> grind
  rcases e : form s with ⟨d,l,ps⟩; have h := spec s; simp only [e] at h ⊢
  obtain ⟨floor,_,_⟩ := h 0; refine ⟨floor,?_,?_⟩
  · intro n f; constructor
    · intro yes; have pre := (h n).2.1.mp (by simp [yes])
      exact ⟨pre.1,pre.2,(h n).2.2 _ yes⟩
    · rintro ⟨lo,pins,net⟩; obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp ((h n).2.1.mpr ⟨lo,pins⟩)
      have netZ := (h n).2.2 z hz
      have eq : z=f := by omega
      simpa only [eq] using hz
  · cases ps with
    | nil =>
      have eq : ((Finset.range (B+1)).filter (fun n => (replay s n).isSome))=
          Finset.Ico l.toNat (B+1) := by ext n; simp [(h n).2.1,Finset.mem_Ico]; omega
      rw [eq,Nat.card_Ico]
    | cons p rest =>
      dsimp only; split_ifs with ok
      · have eq : ((Finset.range (B+1)).filter (fun n => (replay s n).isSome))={p.toNat} := by
          ext n; simp [(h n).2.1]; grind
        rw [eq,Finset.card_singleton]
      · have eq : ((Finset.range (B+1)).filter (fun n => (replay s n).isSome))=∅ := by
          ext n; simp [(h n).2.1]; grind
        rw [eq,Finset.card_empty]

end CounterWindow
