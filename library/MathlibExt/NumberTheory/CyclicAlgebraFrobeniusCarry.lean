/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# The carry in cyclic-algebra multiplication

## References

* J. S. Milne, *Class Field Theory*, v4.03, IV Example 4.2.
-/

namespace AlgEquiv
open Module

private def diag {K L : Type*} [Field K] [Field L] [Algebra K L] (n : ℕ) :
    L →ₐ[K] End K (Fin n → L) where
  toFun a := {
    toFun v := fun i => a * v i
    map_add' := by intro v w; ext i; exact mul_add ..
    map_smul' := by intro c v; ext i; simp [Algebra.smul_def,mul_left_comm] }
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' := by intros; ext; exact add_mul ..
  map_mul' := by intros; ext; exact mul_assoc ..
  commutes' := by
    intro c; apply LinearMap.ext; intro v; funext i; exact (Algebra.smul_def c (v i)).symm

private def shift {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]
    (σ : L ≃ₐ[K] L) (π : K) (k : ℕ) : End K (Fin n → L) where
  toFun v i := algebraMap K L π ^ ((i.val+k)/n) * (σ^k) (v (Fin.ofNat n (i.val+k)))
  map_add' := by intro u v; ext i; simp [mul_add]
  map_smul' := by
    intro c v; funext i
    change _ * (σ^k) (c • v _) = c • (_ * (σ^k) (v _))
    rw [map_smul,Algebra.smul_def,Algebra.smul_def,mul_left_comm]

private lemma shift_add {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]
    (σ : L ≃ₐ[K] L) (π : K) (k l : ℕ) :
    shift (n := n) σ π k * shift σ π l = shift σ π (k+l) := by
  apply LinearMap.ext; intro v; funext i
  change _ * (σ^k) (_ * (σ^l) (v (Fin.ofNat n ((i.val+k)%n+l)))) = _ * _
  rw [map_mul,map_pow,AlgEquiv.commutes,←mul_assoc,←pow_add,←AlgEquiv.mul_apply,←pow_add]
  have dv : (i.val+k)/n + ((i.val+k)%n+l)/n = (i.val+(k+l))/n := by
    conv_rhs => rw [←add_assoc,←Nat.mod_add_div (i.val+k) n]
    rw [show (i.val+k)%n+n*((i.val+k)/n)+l=(i.val+k)%n+l+n*((i.val+k)/n) by omega,
      Nat.add_mul_div_left _ _ (NeZero.pos n),add_comm]
  have eqn : Fin.ofNat n ((i.val+k)%n+l)=Fin.ofNat n (i.val+(k+l)) := by
    apply Fin.ext; change ((i.val+k)%n+l)%n=(i.val+(k+l))%n; rw [Nat.mod_add_mod,add_assoc]
  rw [show (Fin.ofNat n (i.val+k)).val=(i.val+k)%n from rfl,dv,eqn]

/-- **The carry and Frobenius twist in the unramified cyclic algebra.**
For an unramified cyclic extension of degree $n\ge2$, let $\sigma$ be Frobenius and $\pi$
a uniformizer. The basis operators $e_i$ multiply with coefficient $1$ when $i+j<n$ and
$\pi$ when $i+j\ge n$, with indices reduced modulo $n$. They satisfy
$e_i a=\sigma^i(a)e_i$ and $e_1^n=\pi$. Coefficients are unique in their operator expansion.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03, IV, Example 4.2, p. 140, gives the multiplication and the power in the unramified cyclic algebra. The faithful coordinate realization is derived here; it only needs $\sigma^n=1$ and a scalar from the base field. -/
public theorem unramified_cyclic_algebra_frobenius_carry {K L : Type*} [Field K] [Field L]
    [Algebra K L] (n : ℕ) (hn : 2 ≤ n) (σ : L ≃ₐ[K] L) (hσ : σ ^ n = 1) (π : K) :
    ∃ (D : L →ₐ[K] End K (Fin n → L)) (e : Fin n → End K (Fin n → L)),
      (∀ i a, e i * D a = D ((σ ^ (i:ℕ)) a) * e i) ∧
      (∀ i j, e i * e j = D (if i.val+j.val<n then 1 else algebraMap K L π) *
        e ⟨(i.val+j.val)%n,Nat.mod_lt _ (by omega)⟩) ∧
      (e ⟨1,by omega⟩)^n = D (algebraMap K L π) ∧
      Function.Injective (fun c : Fin n → L => ∑ i, D (c i) * e i) := by
  classical
  let : NeZero n := ⟨by omega⟩
  let S := shift (n := n) σ π
  have addS (k l : ℕ) : S k * S l=S (k+l) := shift_add σ π k l
  have S0 : S 0 = 1 := by
    apply LinearMap.ext; intro v; funext i; simp [S,shift,Nat.div_eq_of_lt i.isLt]
  have Sn : S n = diag n (algebraMap K L π) := by
    apply LinearMap.ext; intro v; funext i
    have eqn : Fin.ofNat n (i.val+n)=i := Fin.ext (by simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt])
    change _ * (σ^n) (v (Fin.ofNat n (i.val+n))) = algebraMap K L π * v i
    rw [eqn,hσ]; simp [Nat.add_div_right,NeZero.pos n,Nat.div_eq_of_lt i.isLt]
  have pw (k : ℕ) : S 1 ^ k=S k := by
    induction k with
    | zero => rw [pow_zero,S0]
    | succ k ih => rw [pow_succ,ih]; exact addS k 1
  refine ⟨diag n,fun i => S i,?_,?_,(pw n).trans Sn,?_⟩
  · intro i a; apply LinearMap.ext; intro v; funext j
    change _ * (σ^i.val) (a*v _) = (σ^i.val) a * (_ * (σ^i.val) (v _))
    rw [map_mul,mul_left_comm]
  · intro i j; rw [addS]; by_cases h : i.val+j.val<n
    · simp [h,Nat.mod_eq_of_lt h]
    · have e : i.val+j.val = n+(i.val+j.val)%n := by
        have e := Nat.mod_add_div (i.val+j.val) n
        have H : (i.val+j.val)/n = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by nlinarith [i.isLt,j.isLt])
        rwa [H,mul_one,add_comm,eq_comm] at e
      simp only [h,↓reduceIte]; nth_rw 1 [e]; rw [←addS,Sn]
  · intro a b ab; funext j
    let v (k : Fin n) : L := if k=j then 1 else 0
    have H := congrArg (fun A : End K (Fin n → L) => A v ⟨0,by omega⟩) ab
    simpa [S,diag,shift,LinearMap.sum_apply,mul_apply_eq_comp,Finset.sum_apply,
      Nat.div_eq_of_lt,v,apply_ite] using H

end AlgEquiv
