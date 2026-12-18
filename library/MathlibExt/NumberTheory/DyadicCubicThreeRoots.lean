/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# Three dyadic roots of a rationally irreducible cubic

## References

* J. S. Milne, *Algebraic Number Theory*, version 3.08, Example 7.45.
-/

namespace Padic
open Polynomial

private lemma irr : Irreducible (X^3+X^2+2*X-8 : ℚ[X]) := by
  let f : ℤ[X] := X^3+X^2+2*X-8
  have hm : f.Monic := by dsimp [f]; monicity!
  have h3 : Irreducible (f.map (Int.castRingHom (ZMod 3))) := by
    simp only [f,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,
      Polynomial.map_ofNat]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have h : (X^3+X^2+2*X-8 : (ZMod 3)[X]).natDegree = 3 := by compute_degree!
      rw [h]; decide
    · intro t; simp only [IsRoot.def,eval_sub,eval_add,eval_pow,eval_mul,eval_X,eval_ofNat]
      revert t; decide
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
    (Polynomial.Monic.irreducible_of_irreducible_map _ f hm h3)
  simpa [f] using h

private lemma lift_odd (F : (ℤ_[2])[X]) (he : ‖aeval (1 : ℤ_[2]) F‖ < 1)
    (hd : ‖aeval (1 : ℤ_[2]) F.derivative‖ = 1) :
    ∃ z : ℤ_[2], aeval z F = 0 ∧ (z : ℚ_[2]) ≠ 0 ∧ (z : ℚ_[2]).valuation = 0 := by
  obtain ⟨z,hz,hh,-⟩ := hensels_lemma (F := F) (a := (1 : ℤ_[2])) (by rwa [hd,one_pow])
  rw [hd] at hh
  have H := PadicInt.norm_eq_of_norm_add_lt_right (z1 := z) (z2 := -1)
    (by simpa [sub_eq_add_neg] using hh)
  have hz1 : ‖(z : ℚ_[2])‖=1 := by simpa using H
  have nz : (z : ℚ_[2])≠0 := fun e => by rw [e,norm_zero] at hz1; norm_num at hz1
  refine ⟨z,hz,nz,?_⟩
  rw [norm_eq_zpow_neg_valuation nz] at hz1
  have hh' := (zpow_right_strictMono₀ (by norm_num : 1<(2:ℝ))).injective
    (show (2:ℝ)^(-(z:ℚ_[2]).valuation) = (2:ℝ)^(0:ℤ) by simpa using hz1)
  omega

/-- **Three dyadic roots of distinct valuations for an irreducible rational cubic.**
The polynomial $X^3+X^2+2X-8$ is irreducible over the rationals but splits over the
$2$-adic numbers. Its three roots have additive valuations $0,1,2$, normalized by $v(2)=1$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08, Example 7.45, p. 126. -/
public theorem dyadic_cubic_roots_zero_one_two :
    let f : ℚ[X] := X ^ 3 + X ^ 2 + 2 * X - 8
    let F := f.map (algebraMap ℚ ℚ_[2])
    Irreducible f ∧ F.Splits ∧ ∃ a b c : ℚ_[2], F.IsRoot a ∧ F.IsRoot b ∧ F.IsRoot c ∧
      a.valuation = 0 ∧ b.valuation = 1 ∧ c.valuation = 2 := by
  classical
  intro f F
  let A : (ℤ_[2])[X] := X^3+X^2+2*X-8
  let B : (ℤ_[2])[X] := 2*X^3+X^2+X-2
  let C' : (ℤ_[2])[X] := 8*X^3+2*X^2+X-1
  obtain ⟨a,ha,_,va⟩ := lift_odd A (by
    have v : aeval (1:ℤ_[2]) A= -(4:ℤ_[2]) := by norm_num [A,map_ofNat]
    rw [v,norm_neg]; exact PadicInt.norm_natCast_lt_one_iff.mpr (by decide : 2∣4)) (by
    have v : aeval (1:ℤ_[2]) A.derivative=7 := by norm_num [A,derivative_X_pow]
    rw [v]; exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 2 7))
  obtain ⟨b,hb,nb,vb⟩ := lift_odd B (by
    have v : aeval (1:ℤ_[2]) B=2 := by norm_num [B,map_ofNat]
    rw [v]; exact PadicInt.norm_natCast_lt_one_iff.mpr (by decide : 2∣2)) (by
    have v : aeval (1:ℤ_[2]) B.derivative=9 := by norm_num [B,derivative_X_pow]
    rw [v]; exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 2 9))
  obtain ⟨c,hc,nc,vc⟩ := lift_odd C' (by
    have v : aeval (1:ℤ_[2]) C'=10 := by norm_num [C',map_ofNat]
    rw [v]; exact PadicInt.norm_natCast_lt_one_iff.mpr (by decide : 2∣10)) (by
    have v : aeval (1:ℤ_[2]) C'.derivative=29 := by norm_num [C',derivative_X_pow]
    rw [v]; exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 2 29))
  simp only [A,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X] at ha
  simp only [B,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X] at hb
  simp only [C',map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X] at hc
  let x := (a:ℚ_[2]); let y := 2*(b:ℚ_[2]); let z := 4*(c:ℚ_[2])
  have vx : x.valuation=0 := va
  have v2 : (2:ℚ_[2]).valuation=1 := valuation_p
  have vy : y.valuation=1 := by dsimp [y]; rw [valuation_mul (by norm_num) nb,v2,vb]; decide
  have vz : z.valuation=2 := by
    dsimp [z]; rw [show (4:ℚ_[2])=2^2 by norm_num,valuation_mul (by norm_num) nc,valuation_pow,
      show (2:ℚ_[2]).valuation=1 from valuation_p,vc]; decide
  have shape : F=X^3+X^2+2*X-8 := by simp [F,f]
  let g : ℤ_[2] →+* ℚ_[2] := (PadicInt.subring 2).subtype
  have Ha := congrArg g ha; have Hb := congrArg g hb; have Hc := congrArg g hc
  simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero,map_one] at Ha Hb Hc
  have rx : F.IsRoot x := by
    rw [shape]; simp only [IsRoot.def,eval_add,eval_sub,eval_mul,eval_X,eval_pow,eval_ofNat]
    exact Ha
  have ry : F.IsRoot y := by
    rw [shape]; simp only [IsRoot.def,eval_add,eval_sub,eval_mul,eval_X,eval_pow,eval_ofNat]
    change (2*g b)^3+(2*g b)^2+2*(2*g b)-8=0; linear_combination 4*Hb
  have rz : F.IsRoot z := by
    rw [shape]; simp only [IsRoot.def,eval_add,eval_sub,eval_mul,eval_X,eval_pow,eval_ofNat]
    change (4*g c)^3+(4*g c)^2+2*(4*g c)-8=0; linear_combination 8*Hc
  have dg : F.natDegree=3 := by rw [shape]; compute_degree!
  have non : F ≠ 0 := by intro e; simp [e] at dg
  have S : ({x,y,z} : Finset ℚ_[2]).val ≤ F.roots := by
    rw [Multiset.le_iff_subset (Finset.nodup _)]
    intro t ht; apply (mem_roots non).mpr; simp only [Finset.mem_val,Finset.mem_insert,
      Finset.mem_singleton] at ht; rcases ht with rfl|rfl|rfl <;> assumption
  refine ⟨irr,splits_iff_card_roots.mpr (le_antisymm F.card_roots' ?_),x,y,z,rx,ry,rz,vx,vy,vz⟩
  have xy : x≠y := fun e => by rw [e,vy] at vx; contradiction
  have xz : x≠z := fun e => by rw [e,vz] at vx; contradiction
  have yz : y≠z := fun e => by rw [e,vz] at vy; contradiction
  simpa [dg,xy,xz,yz] using Multiset.card_le_card S

end Padic
