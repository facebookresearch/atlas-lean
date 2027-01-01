/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Letter prices from tolls of count-matched return runs -/

@[expose] public section
namespace ReturnPrice

/-- **A charged deterministic run records its final state and accumulated integer toll.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic runs. The toll readout is local. Defined here. -/
def run {Q : Type*} (δ : Q → Bool → Q) (fee : Q → Bool → ℤ) (q : Q) : List Bool → Q × ℤ
  | [] => (q,0)
  | a::w => let r := run δ fee (δ q a) w; (r.1,fee q a+r.2)

/-- **Return profiles store both letter counts and the bill, and add under concatenation.**
A run must return to its specified starting state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
state transitions. The return-profile collection is local. Defined here. -/
def profiles {Q : Type*} (δ : Q → Bool → Q) (fee : Q → Bool → ℤ) (q : Q) :
    AddSubmonoid (ℕ × ℕ × ℤ) where
  carrier := {p | ∃ w,run δ fee q w=(q,p.2.2) ∧ w.count false=p.1 ∧ w.count true=p.2.1}
  zero_mem' := ⟨[],rfl,rfl,rfl⟩
  add_mem' := by
    rintro a b ⟨v,hv,av,bv⟩ ⟨w,hw,aw,bw⟩
    have app i u : run δ fee i (u++w)=
        let r:=run δ fee i u; let t:=run δ fee r.1 w; (t.1,r.2+t.2) := by
      induction u generalizing i with
      | nil => simp [run]
      | cons x xs ih => simp [run,ih,add_assoc]
    exact ⟨v++w,by rw [app]; simp [hv,hw],by simp [av,aw],by simp [bv,bw]⟩

/-- **Two independent profiles give the exact integer billing scales for returns to one state.**
Fix a starting state $q$. Assume two observed returns to $q$ have positively oriented
count determinant $D$. Compare bills only for returns to $q$ having identical counts
of each letter. For each third profile, there are two actual return batches with identical
counts whose bill difference is exactly its scaled deviation from the calibrated
prices. If every matched-count comparison agrees, scaling all bills by an
integer $k$ permits integer per-letter prices exactly when $D$ divides both scaled
price numerators, even for negative or zero tolls.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic runs. The return-batch test and scale criterion are local. Proved here. -/
theorem calibrate {Q : Type*} (δ : Q → Bool → Q) (fee : Q → Bool → ℤ) (q : Q)
    (a b c d : Nat) (u v : ℤ) (A : (a, b, u) ∈ profiles δ fee q) (B : (c, d, v) ∈ profiles δ fee q)
    (det : b * c < a * d) :
    let S := profiles δ fee q
    let D : ℤ := a*d-b*c
    let h : ℤ := d*u-b*v
    let j : ℤ := a*v-c*u
    let good := ∀ x y z Z,(x,y,z) ∈ S → (x,y,Z) ∈ S → z=Z
    (∀ x y z,(x,y,z) ∈ S → ∃ i k : Nat,∃ f g : ℤ,(i,k,f) ∈ S ∧ (i,k,g) ∈ S ∧
      f-g=D*z-h*x-j*y) ∧
      (good ↔ ∀ x y z,(x,y,z) ∈ S → D*z=h*x+j*y) ∧
      (good → ∀ k : ℤ,(∃ H J : ℤ,∀ x y z,(x,y,z) ∈ S → k*z=H*x+J*y) ↔ D ∣ k*h ∧ D ∣ k*j) := by
  intro S D h j good
  have nz : D≠0 := by dsimp [D]; exact sub_ne_zero.mpr (by exact_mod_cast det.ne')
  have batches x y z (W : (x,y,z) ∈ S) : ∃ i k : Nat,∃ f g : ℤ,(i,k,f) ∈ S ∧
      (i,k,g) ∈ S ∧ f-g=D*z-h*x-j*y := by
    have l := S.add_mem (S.add_mem (S.nsmul_mem W (a*d)) (S.nsmul_mem A (c*y)))
      (S.nsmul_mem B (b*x))
    have r := S.add_mem (S.add_mem (S.nsmul_mem W (b*c)) (S.nsmul_mem A (d*x)))
      (S.nsmul_mem B (a*y))
    simp only [Prod.smul_mk,nsmul_eq_mul,Prod.mk_add_mk,Nat.cast_mul,Nat.cast_id] at l r
    refine ⟨_,_,_,(b:ℤ)*c*z+d*x*u+a*y*v,l,?_,?_⟩
    · have e₁ : a*d*x+c*y*a+b*x*c=b*c*x+d*x*a+a*y*c := by ring
      have e₂ : a*d*y+c*y*b+b*x*d=b*c*y+d*x*b+a*y*d := by ring
      rw [e₁,e₂]; exact r
    · dsimp [D,h,j]; ring
  have agree : good ↔ ∀ x y z,(x,y,z) ∈ S → D*z=h*x+j*y := by
    constructor
    · intro agreed x y z W; obtain ⟨i,k,f,g,l,r,e⟩ := batches x y z W
      rw [agreed _ _ _ _ l r] at e; omega
    · intro law x y z Z l r; apply mul_left_cancel₀ nz; rw [law _ _ _ l,law _ _ _ r]
  refine ⟨batches,agree,?_⟩; intro ok k; constructor
  · rintro ⟨H,J,eq⟩; have e := eq _ _ _ A; have f := eq _ _ _ B
    exact ⟨⟨H,by dsimp [D,h]; linear_combination d*e-b*f⟩,
      ⟨J,by dsimp [D,j]; linear_combination a*f-c*e⟩⟩
  · rintro ⟨⟨H,e⟩,⟨J,f⟩⟩; refine ⟨H,J,?_⟩; intro x y z W; apply mul_left_cancel₀ nz
    linear_combination k*(agree.1 ok _ _ _ W)+x*e+y*f

end ReturnPrice
