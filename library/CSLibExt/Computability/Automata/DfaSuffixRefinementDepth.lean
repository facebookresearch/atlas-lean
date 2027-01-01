/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # When bounded suffix tests have finished refining the state partition -/

@[expose] public section
namespace SuffixDepth

/-- **States are equivalent at a depth when all continuations up to that length agree.**
The empty continuation tests the current verdict at every depth.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic evaluation from a state. Defined here. -/
def layer {A Q : Type*} (M : DFA A Q) (d : Nat) : Setoid Q where
  r p q := ∀ w : List A,w.length≤d → (M.evalFrom p w ∈ M.accept ↔ M.evalFrom q w ∈ M.accept)
  iseqv := ⟨fun _ _ _ => Iff.rfl,fun h w l => (h w l).symm,fun h k w l => (h w l).trans (k w l)⟩

/-- **For a finite quotient this counts the different bounded-depth behaviors.**
The count includes the behaviors of states not reachable from the initial state. For an infinite
quotient `Nat.card` returns zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the finite set of automaton states. Defined here. -/
noncomputable def classes {A Q : Type*} (M : DFA A Q) (d : Nat) := Nat.card (Quotient (layer M d))

/-- **A stationary class count certifies full equivalence, with a sharp stopping test.**
For a finite state population $N$ and $c$ initial verdict classes, refinement finishes
by depth $N-c$. Before its first stationary count each extra letter genuinely splits a
class. At every stationary depth bounded tests agree exactly when the two full suffix
languages agree. There is no finiteness requirement on the alphabet.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic runs and acceptance. Proved here. -/
theorem stabilization {A Q : Type*} [Fintype Q] (M : DFA A Q) :
    let exactAt := fun d => ∀ p q,(layer M d).r p q ↔ M.acceptsFrom p=M.acceptsFrom q
    (∀ d,classes M (d+1)=classes M d ↔ exactAt d) ∧
    ∃ h≤Fintype.card Q-classes M 0,exactAt h ∧
      (∀ d,d<h → classes M d<classes M (d+1)) ∧ ∀ d,h≤d → exactAt d := by
  classical
  intro exactAt
  let inst (d) := Fintype.ofFinite (Quotient (layer M d))
  have weaker (i j : Nat) (ij : i≤j) {a b} (h : (layer M j).r a b) : (layer M i).r a b :=
    fun w le => h w (le.trans ij)
  have unlimited {p q : Q} (h : M.acceptsFrom p=M.acceptsFrom q) (d) : (layer M d).r p q :=
    fun w _ => Set.ext_iff.mp h w
  have lift (d : Nat) : ∃ f : Quotient (layer M (d+1)) → Quotient (layer M d),
      Function.Surjective f ∧ ∀ p,f (Quotient.mk _ p)=Quotient.mk _ p := by
    let f := Quotient.map' id (fun p q h => weaker d (d+1) (by omega) h)
    exact ⟨f,fun u => Quotient.inductionOn u (fun p => ⟨Quotient.mk _ p,rfl⟩),fun _ => rfl⟩
  have holds (d : Nat) : classes M d≤classes M (d+1) ∧
      (classes M (d+1)=classes M d ↔ exactAt d) := by
    obtain ⟨f,sur,act⟩ := lift d
    simp only [classes,Nat.card_eq_fintype_card]; refine ⟨Fintype.card_le_of_surjective f sur,?_⟩
    constructor
    · intro sz; have inj : Function.Injective f := by
        by_contra ni; have lt := Fintype.card_lt_of_surjective_not_injective f sur ni; omega
      have up (p q) (h : (layer M d).r p q) : (layer M (d+1)).r p q := by
        apply Quotient.exact; apply inj; rw [act,act]; exact Quotient.sound h
      intro p q; refine ⟨?_,fun h => unlimited h d⟩; intro h; ext w
      change M.evalFrom p w ∈ M.accept ↔ M.evalFrom q w ∈ M.accept
      induction w generalizing p q with
      | nil => exact h [] (by simp)
      | cons a s ih => apply ih; intro v len; exact up p q h (a::v) (by simp; omega)
    · intro ok; apply Fintype.card_congr (Equiv.ofBijective f ⟨?_,sur⟩)
      rintro a b; induction a using Quotient.inductionOn with | _ p =>
        induction b using Quotient.inductionOn with | _ q =>
          rw [act,act]; intro e; exact Quotient.sound (unlimited ((ok p q).1 (Quotient.exact e)) _)
  have cap (d) : classes M d≤Fintype.card Q := by
    simpa [classes] using
      Fintype.card_le_of_surjective (Quotient.mk (layer M d)) Quotient.mk_surjective
  let K := Fintype.card Q-classes M 0
  have someDepth : ∃ d,d≤K ∧ exactAt d := by
    by_contra! none
    have growth (i) (hi : i≤K+1) : classes M 0+i≤classes M i := by
      induction i with
      | zero => simp
      | succ i ih => have prev := ih (by omega); have n := none i (by omega)
                     have step := holds i; have ne := mt step.2.1 n; omega
    have beyond := growth (K+1) le_rfl; have a := cap 0; have b := cap (K+1); dsimp [K] at beyond b
    omega
  let h := Nat.find someDepth; have spec := Nat.find_spec someDepth
  refine ⟨fun d => (holds d).2,h,spec.1,spec.2,?_,?_⟩
  · intro d dh; have bad := Nat.find_min someDepth dh; have room : d≤K := dh.le.trans spec.1
    have step := holds d; by_contra! no; exact bad ⟨room,step.2.1 (le_antisymm no step.1)⟩
  · intro d hd p q; exact ⟨fun e => (spec.2 p q).1 (weaker h d hd e),fun e => unlimited e d⟩

end SuffixDepth
