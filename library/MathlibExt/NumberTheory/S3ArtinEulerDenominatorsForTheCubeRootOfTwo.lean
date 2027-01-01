/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Unramified Euler denominators in the splitting field of the cubic of radicand two -/

namespace MetaMathlibExt
open Equiv Matrix Finset
private abbrev G := Perm (Fin 3)
private def tag : Fin 6 → G :=
  ![1,swap 0 1,swap 0 2,swap 1 2,swap 0 1 * swap 1 2,swap 1 2 * swap 0 1]
private def quad (g : G) : Perm (Fin 2) := if g.sign=1 then 1 else swap 0 1
private def mat {R α : Type*} [CommRing R] [DecidableEq α] (σ : α → α) (t : R) : Matrix α α R :=
  fun i j ↦ (if i=j then 1 else 0)-(if σ i=j then t else 0)
private abbrev D {R α : Type*} [CommRing R] [Fintype α] [DecidableEq α] (σ : α → α) (t : R) :=
  (mat σ t).det
private lemma identity {R α : Type*} [CommRing R] [Fintype α] [DecidableEq α] (t : R) :
    D (id : α → α) t=(1-t)^Fintype.card α := by
  have h : mat (id : α → α) t=diagonal (fun _ ↦ 1-t) := by
    ext i j; by_cases e : i=j <;> simp [mat,e]
  rw [D,h,det_diagonal]; simp
private lemma block {R : Type*} [CommRing R] (t : R) (g : G) (n b : ℕ) [NeZero n]
    (r : Fin b → G) (B : Function.Bijective (fun x : Fin n × Fin b ↦ g^x.1.val*r x.2))
    (C : ∀ x : Fin n, g*g^x.val=g^(x+1).val) :
    D (fun x ↦ g*x) t=(D (fun i : Fin n ↦ i+1) t)^b := by
  let e := Equiv.ofBijective _ B
  have I (x : Fin n × Fin b) : g*e x=e (x.1+1,x.2) := by
    change g*(g^_*_)=g^_*_; rw [← mul_assoc,C]
  have M : (mat (fun x ↦ g*x) t).submatrix e e =
      blockDiagonal (fun _ : Fin b ↦ mat (fun i : Fin n ↦ i+1) t) := by
    ext ⟨i,k⟩ ⟨j,l⟩; simp only [submatrix_apply,mat,I,e.injective.eq_iff,Prod.mk.injEq,
      blockDiagonal_apply]; by_cases h : k=l <;> simp [h]
  rw [D,← det_submatrix_equiv_self e,M,det_blockDiagonal]; simp [D]
private lemma regular {R : Type*} [CommRing R] (t : R) (g : G) :
    D (fun x ↦ g*x) t=if g=1 then (1-t)^6 else if g^2=1 then (1-t^2)^3 else (1-t^3)^2 := by
  by_cases h : g=1
  · subst g; simp only [one_mul,ite_true]; change D (id : G → G) t=_
    rw [identity,Fintype.card_perm,Fintype.card_fin]; rfl
  · rw [ite_eq_right h]; by_cases h2 : g^2=1
    · obtain ⟨r,B⟩ := (show ∀ a : G, a≠1 → a^2=1 → ∃ r : Fin 3 → G,
        Function.Bijective (fun x : Fin 2 × Fin 3 ↦ a^x.1.val*r x.2) by decide +kernel) g h h2
      rw [ite_eq_left h2,block t g 2 3 r B ((show ∀ a : G, a^2=1 → ∀ x : Fin 2,
        a*a^x.val=a^(x+1).val by decide +kernel) g h2)]
      congr 1; rw [D,det_fin_two]; simp +decide [mat]; ring
    · obtain ⟨r,B⟩ := (show ∀ a : G, a^2≠1 → ∃ r : Fin 2 → G,
        Function.Bijective (fun x : Fin 3 × Fin 2 ↦ a^x.1.val*r x.2) by decide +kernel) g h2
      have C := (show ∀ a : G, a^2≠1 → ∀ x : Fin 3, a*a^x.val=a^(x+1).val by decide +kernel) g h2
      rw [ite_eq_right h2,block t g 3 2 r B C]; congr 1; rw [D,det_fin_three]
      simp [mat,Fin.isValue]; ring
private lemma small {R : Type*} [CommRing R] (t : R) (g : G) :
    (D g t,D (quad g) t)=if g=1 then ((1-t)^3,(1-t)^2)
      else if g^2=1 then ((1-t)*(1-t^2),1-t^2) else (1-t^3,(1-t)^2) := by
  obtain ⟨k,rfl⟩ := (show Function.Surjective tag by decide +kernel) g
  fin_cases k <;> simp only [D,det_fin_three,det_fin_two,mat,quad] <;>
    simp +decide only [ite_true,ite_false] <;> congr 1 <;> ring

/-- **Euler denominators of the three permutation actions of $S_3$, and three good primes for
the cubic of two.**
Let $R$ be a commutative ring, $t\in R$ and $g\in S_3$ an arbitrary permutation of three points.
Write $\mathrm{reg}$, $\mathrm{cub}$ and $q$ for $\det(1-tP)$, where $P$ is the permutation matrix
of $g$ acting by left multiplication on $S_3$, of $g$ acting on the three points, and of the sign
of $g$ acting on two points (trivially if $g$ is even, by the swap if $g$ is odd). Then
$(\mathrm{reg},\mathrm{cub},q)$ is $((1-t)^6,(1-t)^3,(1-t)^2)$ if $g$ is the identity,
$((1-t^2)^3,(1-t)(1-t^2),1-t^2)$ if $g$ is a transposition, and $((1-t^3)^2,1-t^3,(1-t)^2)$ if $g$
is a $3$-cycle; and in every case $\mathrm{reg}\,(1-t)^2=q\,\mathrm{cub}^2$.

Separately, $31\cdot5\cdot7$ is coprime to $108$, and the solutions of $x^3=2$ are exactly
$\{4,7,20\}$ modulo $31$, $\{3\}$ modulo $5$, and none modulo $7$.

Reading $g$ as the Frobenius class of an unramified prime in the splitting field of $X^3-2$ is the
intended interpretation of the input permutation; the theorem does not identify Frobenius
classes at these primes.

Source: K. Conrad, [*The splitting field of X³−2 over Q*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw2.pdf),
Theorem 6 and the induced characters, pp. 8–9. The local table and primes are derived here.
Only unramified factors are asserted. -/
public theorem s3_artin_euler_denominators_for_the_cube_root_of_two {R : Type*} [CommRing R]
    (t : R) (g : Perm (Fin 3)) :
    let d {α : Type} [Fintype α] [DecidableEq α] (f : α → α) :=
      Matrix.det (fun i j : α ↦ (if i=j then 1 else 0)-(if f i=j then t else 0))
    let reg := d (fun x : Perm (Fin 3) ↦ g*x); let cub := d g
    let signPerm : Perm (Fin 2) := if g.sign=1 then 1 else swap 0 1
    let q := d signPerm
    (reg,cub,q)=(if g=1 then ((1-t)^6,(1-t)^3,(1-t)^2) else if g^2=1 then
      ((1-t^2)^3,(1-t)*(1-t^2),1-t^2) else ((1-t^3)^2,1-t^3,(1-t)^2)) ∧
    reg*(1-t)^2=q*cub^2 ∧ Nat.Coprime (31*5*7) 108 ∧
    (∀ x : ZMod 31, x^3=2 ↔ x=4 ∨ x=7 ∨ x=20) ∧ (∀ x : ZMod 5, x^3=2 ↔ x=3) ∧
    (∀ x : ZMod 7, x^3≠2) := by
  change (D (fun x ↦ g*x) t,D g t,D (quad g) t)=_ ∧ _
  have H := small t g; have J := regular t g
  refine ⟨?_,?_,by decide,by decide,by decide,by decide⟩
  · rw [J,H]; split_ifs <;> rfl
  · change D (fun x ↦ g*x) t*(1-t)^2=D (quad g) t*(D g t)^2
    rw [J]; split_ifs at H ⊢ <;>
      obtain ⟨a,b⟩ := Prod.mk.inj H <;> rw [a,b] <;> ring

end MetaMathlibExt
