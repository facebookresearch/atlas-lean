/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Balanced indegrees in deterministic lifts -/

@[expose] public section
namespace CloneBalance
open Finset

/-- **Each state has its own specified population of distinguishable clones.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic state transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the underlying finite states. Defined here. -/
abbrev Clone {Q : Type*} (m : Q → Nat) := (q : Q) × Fin (m q)

/-- **Incoming mass counts labelled base transitions with their source multiplicities.**
Two letters with the same transition contribute separately.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic state transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies labelled deterministic transitions. Defined here. -/
def incoming {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q]
    (M : DFA A Q) (m : Q → Nat) (q : Q) := ∑ e : Q × A,if M.step e.1 e.2=q then m e.1 else 0

/-- **The base mass equations characterize deterministic clone lifts with balanced indegrees.**
Let each base state have a positive number of clones. A lifted transition must project
to the prescribed base transition. Each lifted state must receive exactly one labelled
arrival per alphabet symbol in total; separate letters need not act by permutations.
This is possible precisely when incoming mass equals the local population times the
alphabet size at every base state. Acceptance is preserved on every word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic state transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word runs and final states. The balanced lift is local. Proved here. -/
theorem lifts {Q A : Type*} [Fintype Q] [Fintype A] [DecidableEq Q]
    (M : DFA A Q) (m : Q → Nat) (positive : ∀ q, 0 < m q) :
    (∀ q,incoming M m q=m q*Fintype.card A) ↔
      ∃ L : DFA A (Clone m),(∀ x a,(L.step x a).1=M.step x.1 a) ∧
        (∀ x,Fintype.card {e : Clone m × A // L.step e.1 e.2=x}=Fintype.card A) ∧
        (∀ x w,(L.evalFrom x w).1=M.evalFrom x.1 w) ∧ L.accepts=M.accepts := by
  classical
  let dest := fun e : Clone m × A => M.step e.1.1 e.2
  let src (q) := {e : Clone m × A // dest e=q}
  have mass (q) : Fintype.card (src q)=incoming M m q := by
    let E := (univ : Finset (Q × A)).filter (fun e => M.step e.1 e.2=q)
    let equiv : src q ≃ ((e : E) × Fin (m e.val.1)) := {
      toFun := fun e => ⟨⟨(e.val.1.1,e.val.2),mem_filter.mpr ⟨mem_univ _,e.property⟩⟩,e.val.1.2⟩
      invFun := fun z => ⟨(⟨z.1.val.1,z.2⟩,z.1.val.2),(mem_filter.mp z.1.property).2⟩
      left_inv := by rintro ⟨⟨⟨_,_⟩,_⟩,_⟩; rfl
      right_inv := by rintro ⟨⟨⟨_,_⟩,_⟩,_⟩; rfl }
    rw [Fintype.card_congr equiv,Fintype.card_sigma]; simp only [Fintype.card_fin]
    rw [sum_coe_sort E (fun e => m e.1)]; unfold incoming; dsimp only [E]; rw [sum_filter]
  let target (e : Clone m × A) := e.1.1
  have bins (q : Q) : {z : Clone m × A // target z=q} ≃ Fin (m q) × A := {
    toFun := fun ⟨⟨⟨v,i⟩,a⟩,eq⟩ => (cast (congrArg (fun q => Fin (m q)) eq) i,a)
    invFun := fun z => ⟨(⟨q,z.1⟩,z.2),rfl⟩
    left_inv := by rintro ⟨⟨⟨v,i⟩,a⟩,eq⟩; change v=q at eq; subst v; rfl
    right_inv := fun _ => rfl }
  have cell (x : Clone m) : {z : Clone m × A // z.1=x} ≃ A := {
    toFun := fun z => z.val.2
    invFun := fun a => ⟨(x,a),rfl⟩
    left_inv := by rintro ⟨⟨y,a⟩,h⟩; change y=x at h; subst y; rfl
    right_inv := fun _ => rfl }
  constructor
  · intro eq
    let E (q) : src q ≃ {z // target z=q} :=
      (Fintype.equivOfCardEq (show Fintype.card (src q)=Fintype.card (Fin (m q) × A) by
        simp [mass,eq])).trans
        (bins q).symm
    let P := Equiv.ofFiberEquiv E
    let L : DFA A (Clone m) :=
      ⟨fun x a => (P (x,a)).1,⟨M.start,⟨0,positive _⟩⟩,{x | x.1 ∈ M.accept}⟩
    have pr (x a) : (L.step x a).1=M.step x.1 a := Equiv.ofFiberEquiv_map E (x,a)
    have proj (x w) : (L.evalFrom x w).1=M.evalFrom x.1 w := by
      induction w generalizing x with
      | nil => rfl
      | cons a w ih => rw [DFA.evalFrom_cons,DFA.evalFrom_cons,ih,pr]
    refine ⟨L,pr,?_,proj,?_⟩
    · intro x; exact Fintype.card_congr
        ((Equiv.subtypeEquivOfSubtype (p:=fun e : Clone m × A => e.1=x) P).trans (cell x))
    · ext w; change (L.evalFrom L.start w).1 ∈ M.accept ↔ M.evalFrom M.start w ∈ M.accept
      rw [proj]
  · rintro ⟨L,pr,balance,_,_⟩ q
    let next (e : Clone m × A) := L.step e.1 e.2
    let E (x : Clone m) : {z // next z=x} ≃ {z : Clone m × A // z.1=x} :=
      (Fintype.equivOfCardEq (balance x)).trans (cell x).symm
    let P := Equiv.ofFiberEquiv E
    have route (e) : target (P e)=dest e :=
      (congrArg Sigma.fst (Equiv.ofFiberEquiv_map E e)).trans (pr ..)
    let restrict : src q ≃ {z // target z=q} := P.subtypeEquiv (fun z => by rw [route])
    rw [←mass,Fintype.card_congr (restrict.trans (bins q))]; simp

end CloneBalance
