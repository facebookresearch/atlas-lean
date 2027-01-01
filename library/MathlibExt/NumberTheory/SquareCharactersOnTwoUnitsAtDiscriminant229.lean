/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Squares of two cubic units seen at 13 and 29 -/

namespace MetaMathlibExt
open Polynomial
private noncomputable abbrev P : ℤ[X] := X^3-4*X-1
private abbrev R := AdjoinRoot P
private noncomputable abbrev t : R := AdjoinRoot.root P
private lemma realMap : ∃ f : R →+* ℝ, 0 < f t := by
  let g (x : ℝ) := x^3-4*x-1
  obtain ⟨x,X,E⟩ := intermediate_value_Icc (f:=g) (by norm_num : (2:ℝ)≤3)
    (by fun_prop) (show 0∈Set.Icc (g 2) (g 3) by norm_num [g])
  let F : R →+* ℝ := AdjoinRoot.lift (Int.castRingHom _) x (by simpa [P,g] using E)
  refine ⟨F,?_⟩; rw [show F t=x from AdjoinRoot.lift_root ..]
  exact lt_of_lt_of_le (by norm_num : 0<(2:ℝ)) X.1
private lemma powVal {K : Type} [Field K] (f : R →+* K) (x : Rˣ) (n : ℤ) :
    f (x^n).val=(f x.val)^n := by
  have E := congrArg Units.val (map_zpow (Units.map f.toMonoidHom) x n)
  exact E.trans (Units.val_zpow_eq_zpow_val ..)
private lemma parityTest' (p : ℕ) [Fact p.Prime] (h : (-1 : ZMod p) ≠ 1) (n : ℤ) :
    ((-1:ZMod p)^n=1) ↔ Even n := by rw [neg_one_zpow_eq_ite]; split_ifs <;> simp_all

/-- **Two residue tests determine the parities of the exponents of two cubic units.**
In $\mathbb Z[t]$ with $t^3=4t+1$, the elements $t$ and $t+2$ are units. Let $z=\pm t^m(t+2)^n$ for
integers $m,n$. Its image under $t\mapsto5$ modulo $13$ is a square if and only if $m+n$ is even,
and its image under $t\mapsto16$ modulo $29$ is a square if and only if $n$ is even. In
$\mathbb Z[t]$, $z$ is a square if and only if the sign is $+$ and both exponents are even.

Source: K. Conrad, [*Dirichlet's unit theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf),
Example 5.11 and Table 3, pp. 19–20. The all-exponent decoder and sign test are derived. -/
public theorem
    two_residue_characters_detect_every_exponent_parity_in_the_cubic_order_of_discriminant_229 :
    let f : ℤ[X] := X^3-4*X-1; let O := AdjoinRoot f; let t := AdjoinRoot.root f
    ∃ (u v : Oˣ) (F : O →+* ZMod 13) (G : O →+* ZMod 29), u.val=t ∧ v.val=t+2 ∧
      F t=5 ∧ G t=16 ∧ ∀ (m n : ℤ) (s : Bool),
        let w := (u^m*v^n).val; let z := if s then -w else w
        (IsSquare (F z) ↔ Even (m+n)) ∧ (IsSquare (G z) ↔ Even n) ∧
          (IsSquare z ↔ s=false ∧ Even m ∧ Even n) := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩; let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  have H : t^3-4*t-1=0 := by
    simpa only [P,map_sub,map_pow,map_mul,map_ofNat,map_one,AdjoinRoot.mk_X] using
      (AdjoinRoot.mk_self (f:=P))
  let u := Units.mkOfMulEqOne t (t^2-4) (by linear_combination H)
  let v := Units.mkOfMulEqOne (t+2) (t^2-2*t) (by linear_combination H)
  let F : R →+* ZMod 13 := AdjoinRoot.lift (Int.castRingHom _) 5 (by norm_num [P]; decide)
  let G : R →+* ZMod 29 := AdjoinRoot.lift (Int.castRingHom _) 16 (by norm_num [P]; decide)
  have FT : F t=5 := AdjoinRoot.lift_root ..; have GT : G t=16 := AdjoinRoot.lift_root ..
  refine ⟨u,v,F,G,rfl,rfl,FT,GT,fun m n s ↦ ?_⟩
  let w := (u^m*v^n).val; let z := if s then -w else w
  have img {K : Type} [Field K] (f : R →+* K) : f w=(f t)^m*(f t+2)^n := by
    dsimp only [w,Units.val_mul]; rw [map_mul,powVal,powVal]; change (f t)^m*(f (t+2))^n=_
    rw [map_add,map_ofNat]
  have non {K : Type} [Field K] (f : R →+* K) : f z ≠ 0 := by
    have N : f w≠0 := ((u^m*v^n).isUnit.map f).ne_zero
    cases s <;> simp [z,N]
  have pos (j : ℕ) (e : Even j) {K : Type} [Field K] (f : R →+* K) :
      (f z)^j=(f t^j)^m*((f t+2)^j)^n := by
    have E : (f z)^j=(f w)^j := by cases s <;> simp [z,e.neg_pow]
    rw [E,img f,mul_pow]; simp only [← zpow_natCast,← zpow_mul]; rw [mul_comm m,mul_comm n]
  have A : IsSquare (F z) ↔ Even (m+n) := by
    rw [ZMod.euler_criterion 13 (non F),show 13/2=6 by decide,pos 6 (by decide),FT]
    rw [show (5:ZMod 13)^6= -1 by decide,show ((5:ZMod 13)+2)^6= -1 by decide,
      ← zpow_add₀ (by decide : (-1:ZMod 13)≠0)]
    exact parityTest' 13 (by decide) _
  have B : IsSquare (G z) ↔ Even n := by
    rw [ZMod.euler_criterion 29 (non G),show 29/2=14 by decide,pos 14 (by decide),GT]
    rw [show (16:ZMod 29)^14=1 by decide,show ((16:ZMod 29)+2)^14= -1 by decide,one_zpow,one_mul]
    exact parityTest' 29 (by decide) _
  refine ⟨A,B,?_,?_⟩
  · intro Z; have P := A.mp (Z.map F); have Q := B.mp (Z.map G)
    refine ⟨?_,by rw [Int.even_iff] at P Q ⊢; omega,Q⟩
    cases s with
    | false => rfl
    | true =>
      obtain ⟨f,T⟩ := realMap; have W := (Z.map f).nonneg
      change 0≤f (-w) at W; rw [map_neg,img] at W
      have := mul_pos (zpow_pos T m) (zpow_pos (by linarith : 0<f t+2) n); linarith
  · rintro ⟨rfl,M,N⟩; exact (((M.isSquare_zpow u).mul (N.isSquare_zpow v)).map (Units.coeHom R))

end MetaMathlibExt
