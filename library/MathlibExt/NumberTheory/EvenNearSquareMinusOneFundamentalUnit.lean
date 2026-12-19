/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum.IsSquare

/-! # The fundamental unit of an even near-square real quadratic field -/

namespace MetaMathlibExt
open Ideal NumberField Matrix
open scoped NumberField nonZeroDivisors Matrix

private lemma coord_norm {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (m : ℤ) (hm : ¬IsSquare m) (θ : K) (hθ : θ ^ 2 = m) (a b : ℚ) :
    Algebra.norm ℚ ((a:K)+b*θ) = a^2-m*b^2 := by
  classical
  have ind : LinearIndependent ℚ ![(1:K),θ] := by
    apply LinearIndependent.pair_iff.mpr; intro r s h
    simp only [Algebra.smul_def,mul_one,eq_ratCast] at h
    by_cases hs : s=0
    · subst s; simpa using h
    · exfalso; have hs' : (s:K)≠0 := by exact_mod_cast hs
      have he : θ=(((-r/s:ℚ):K)) := by
        push_cast; apply (eq_div_iff hs').mpr; linear_combination h
      have hh : (-r/s)^2=(m:ℚ) := by
        apply Rat.cast_injective (α := K); push_cast at he ⊢; rw [← he]; exact hθ
      exact hm (Rat.isSquare_intCast_iff.mp ⟨_,by simpa [sq] using hh.symm⟩)
  let e := basisOfLinearIndependentOfCardEqFinrank ind (by simp [hK])
  have he : ⇑e = ![(1:K),θ] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![a,m*b;b,a]
  let z := (a:K)+b*θ
  have H (j : Fin 2) : z*e j=(M 0 j) • e 0 + (M 1 j) • e 1 := by
    simp only [he,Algebra.smul_def]; fin_cases j <;> dsimp [M,z] <;> push_cast
    · change ((a:K)+b*θ)*1=(a:K)*1+(b:K)*θ; ring
    · norm_num [eq_ratCast]; linear_combination (b:K)*hθ
  have hM : Algebra.leftMulMatrix e z=M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; fin_cases i <;> simp [Module.Basis.repr_self]
  change Algebra.norm ℚ z=_; rw [Algebra.norm_eq_matrix_det e,hM,det_fin_two]; dsimp [M]; ring

/-- **The fundamental unit for the squarefree family one below an even square.**
For even $n\ge2$ with $m=n^2-1$ squarefree, $n+\sqrt m$ is a norm-one unit and is the
least unit strictly greater than one at the positive real embedding of $\mathbb Q(\sqrt m)$.
The least positive Pell solution is $(n,1)$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant/ant1-6.pdf),
§4.2, Proposition 4.9, p. 45. -/
public theorem even_near_square_minus_one_fundamental_unit {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (n m : ℤ) (hn : 2 ≤ n) (he : Even n)
    (hm : m = n ^ 2 - 1) (hs : Squarefree m) (θ : K) (ht : θ ^ 2 = m)
    (σ : K →+* ℝ) (hσ : 0 < σ θ) :
    (n ^ 2 - m * 1 ^ 2 = 1 ∧ ∀ x y : ℤ, 0 < x → 0 < y → x ^ 2 - m * y ^ 2 = 1 → n ≤ x) ∧
      ∃ ε : 𝓞 K, (ε : K) = n + θ ∧ IsUnit ε ∧ Algebra.norm ℤ ε = 1 ∧ 1 < σ (ε : K) ∧
        ∀ u : (𝓞 K)ˣ, 1 < σ ((u : 𝓞 K) : K) → σ (ε : K) ≤ σ ((u : 𝓞 K) : K) := by
  have M : 1 < m := by nlinarith
  have m4 : m % 4 = 3 := by obtain ⟨k,rfl⟩ := he; rw [hm]; ring_nf; omega
  have ns : ¬ IsSquare m := by
    rintro ⟨z,Z⟩; have H := congrArg (fun a : ℤ ↦ (a:ZMod 4)) Z
    have eq : (m:ZMod 4)=3 := (ZMod.intCast_eq_intCast_iff_dvd_sub m 3 4).mpr (by omega)
    push_cast at H; rw [eq] at H; exact (show ∀ x : ZMod 4, 3 ≠ x*x by decide) z H
  have coord (z : K) : z ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, z=a+b*θ := by
    simpa [show m%4≠1 by omega] using mem_integralClosure_iff_of_sq_eq hK ht hs M.ne' z
  let t : 𝓞 K := ⟨θ,(coord θ).mpr ⟨0,1,by simp⟩⟩
  let ε : 𝓞 K := n+t
  have tt : t^2=(m:𝓞 K) := by apply RingOfIntegers.ext; exact ht
  have eqn (z : 𝓞 K) (a b : ℤ) (hz : (z:K)=a+b*θ) : Algebra.norm ℤ z=a^2-m*b^2 := by
    apply Int.cast_injective (α:=ℚ); push_cast; rw [Algebra.coe_norm_int,hz]
    have H := coord_norm hK m ns θ ht (a:ℚ) (b:ℚ); push_cast at H; exact H
  have least (x y : ℤ) (hx : 0<x) (hy : 0<y) (eq : x^2-m*y^2=1) : n≤x := by
    have Y : 1 ≤ y^2 := by nlinarith
    by_contra! bad
    nlinarith [mul_nonneg (show 0≤m by omega) (sub_nonneg.mpr Y),
      mul_pos (show 0<n+x by omega) (show 0<n-x by omega)]
  refine ⟨⟨by rw [hm]; ring,least⟩,ε,rfl,?_,?_,?_,?_⟩
  · apply isUnit_iff_exists_inv.mpr; refine ⟨n-t,?_⟩; dsimp [ε]
    have H : (m : 𝓞 K)=(n:𝓞 K)^2-1 := by exact_mod_cast hm
    linear_combination -tt-H
  · rw [eqn ε n 1 (by change (n:K)+θ=_; simp),hm]; ring
  · change 1<σ ((n:K)+θ); rw [map_add,map_intCast]; have N : (2:ℝ)≤n := by exact_mod_cast hn
    linarith
  · intro u H; obtain ⟨a,b,hu⟩ := (coord _).mp (u:𝓞 K).property
    change ((u:𝓞 K):K)=_ at hu
    have Ne := eqn u a b hu
    have sign := Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ))
    have N : a^2-m*b^2=1 := by
      rcases sign with pos|neg; · omega
      have E := congrArg (fun x : ℤ ↦ (x:ZMod 4)) (Ne.symm.trans neg)
      have eq : (m:ZMod 4)=3 := (ZMod.intCast_eq_intCast_iff_dvd_sub m 3 4).mpr (by omega)
      push_cast at E; rw [eq] at E
      exact False.elim ((show ∀ x y : ZMod 4, x^2-3*y^2≠ -1 by decide) a b E)
    let r := σ θ
    have R : r^2=(m:ℝ) := by simpa [r,← map_pow] using congrArg σ ht
    have V : 1 < (a:ℝ)+b*r := by rw [hu,map_add,map_mul,map_intCast,map_intCast] at H; exact H
    have prod : ((a:ℝ)+b*r)*(a-b*r)=1 := by
      have T : (a:ℝ)^2-(m:ℝ)*b^2=1 := by exact_mod_cast N
      linear_combination T-(b:ℝ)^2*R
    have inv : (a:ℝ)-b*r=1/(a+b*r) := (eq_div_iff (by linarith)).mpr (by rw [mul_comm]; exact prod)
    have pos : 0 < (a:ℝ)-b*r := inv ▸ by positivity
    have lt : (a:ℝ)-b*r<1 := by rw [inv,div_lt_iff₀ (by linarith : 0<(a:ℝ)+b*r)]; simpa using V
    have A : (0:ℝ)<a := by linarith
    have B : (0:ℝ)<b := by by_contra! e; nlinarith [mul_nonpos_of_nonpos_of_nonneg e hσ.le]
    have Y : (1:ℤ)≤b := by exact_mod_cast (show (0:ℤ)<b by exact_mod_cast B)
    have X := least a b (by exact_mod_cast A) (by omega) N
    change σ ((n:K)+θ) ≤ σ ((u:𝓞 K):K)
    rw [hu,map_add,map_add,map_mul,map_intCast,map_intCast,map_intCast]
    have X' : (n:ℝ)≤a := by exact_mod_cast X
    have Y' : (1:ℝ)≤b := by exact_mod_cast Y
    nlinarith [mul_nonneg (sub_nonneg.mpr Y') hσ.le]

end MetaMathlibExt
