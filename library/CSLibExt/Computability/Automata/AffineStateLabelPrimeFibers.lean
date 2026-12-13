/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Prime-dependent calibration of an affine state register -/

@[expose] public section
namespace PrimeLabel
open Relation

/-- **A labeled step applies its integer affine rule to the current register.**
Constants are reduced in the given field. States may have several outgoing steps;
a deterministic machine can use one such edge per state and input letter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
state transitions. The affine register condition is local. Defined here. -/
def Fits {Q E K : Type*} [Field K] (s t : E → Q) (a b : E → ℤ) (f : Q → K) :=
  ∀ e,f (t e)=(a e:K)*f (s e)+b e

/-- **One slope defect determines the root register; consistency at a prime is a minor test.**
Assign each state an affine access map with integer slope and intercept. At the root
this map is the identity (slope one, intercept zero). Require each state to be reachable
from the root along edges for which the target map is the edge map composed with the
source map. No access edge is required to be invertible.
At a prime where the indicated edge has nonzero slope defect, a compatible labeling
exists exactly when the prime divides every indicated two-edge determinant. It is
then unique, including its formerly unknown root value. If all edge slope defects
vanish modulo the prime, the fiber is empty unless all intercept defects vanish,
in which case every prescribed root value has a unique extension.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic runs. The affine prime-fiber test is local. Proved here. -/
theorem calibrate {Q E : Type*} (s t : E → Q) (a b : E → ℤ) (root : Q) (A B : Q → ℤ)
    (beginA : A root = 1) (beginB : B root = 0)
    (access : ∀ q, ReflTransGen (fun i j => ∃ e, s e = i ∧ t e = j ∧
      A j = a e * A i ∧ B j = a e * B i + b e) root q) (p : Nat) [Fact p.Prime] :
    let D := fun e => A (t e)-a e*A (s e)
    let C := fun e => a e*B (s e)+b e-B (t e)
    let make := fun x : ZMod p => fun q => (A q : ZMod p)*x+B q
    (∀ k,¬(p:ℤ) ∣ D k →
      ((∃ f : Q → ZMod p,Fits s t a b f) ↔ ∀ e,(p:ℤ) ∣ D k*C e-D e*C k) ∧
        (∀ f : Q → ZMod p,Fits s t a b f → f=make ((C k:ZMod p)/D k))) ∧
      ((∀ e,(p:ℤ) ∣ D e) → ∀ x : ZMod p,
        (∃! f : Q → ZMod p,Fits s t a b f ∧ f root=x) ↔ ∀ e,(p:ℤ) ∣ C e) := by
  intro D C make
  have transport f (h : Fits s t a b f) q : f q=make (f root) q := by
    induction access q with
    | refl => simp [make,beginA,beginB]
    | tail path step ih =>
      obtain ⟨e,rfl,rfl,ae,be⟩ := step; rw [h,ih]; dsimp [make]; rw [ae,be]; push_cast; ring
  have labels x : Fits s t a b (make x) ↔ ∀ e,(D e:ZMod p)*x=C e := by
    unfold Fits; apply forall_congr'; intro e; dsimp [D,C,make]; push_cast
    constructor <;> intro h <;> linear_combination h
  have observed f (h : Fits s t a b f) : ∀ e,(D e:ZMod p)*f root=C e :=
    (labels _).1 ((funext (transport _ h)) ▸ h)
  constructor
  · intro k good
    have nk : (D k : ZMod p)≠0 := fun e => good ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 e)
    have force f (ok : Fits s t a b f) : f root=(C k:ZMod p)/D k := by
      apply (eq_div_iff nk).2; rw [mul_comm]; exact observed _ ok k
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨f,h⟩ e; apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1; push_cast
      have eq := observed _ h; rw [←eq e,←eq k]; ring
    · intro minors; refine ⟨make ((C k:ZMod p)/D k),(labels _).2 ?_⟩; intro e
      have v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (minors e); push_cast at v
      field_simp; linear_combination -v
    · intro f h; exact (funext (transport _ h)).trans (congrArg make (force _ h))
  · intro vanish x; have zero e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (vanish e)
    constructor
    · rintro ⟨f,⟨h,_⟩,_⟩ e; apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
      have v := observed _ h e; simpa only [zero,zero_mul] using v.symm
    · intro ok; refine ⟨make x,⟨(labels _).2 ?_,by simp [make,beginA,beginB]⟩,?_⟩
      · intro e; rw [zero,zero_mul,(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (ok e)]
      · rintro f ⟨h,atRoot⟩; exact (funext (transport _ h)).trans (congrArg make atRoot)

end PrimeLabel
