/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Nonfree biquadratic integers over the quadratic integers of discriminant −24

We model the compositum by adjoining $s=√2$ over the field with $a=√{-6}$. Its element
$as/2$ is a square root of $-3$. If two algebraic integers generated the integer ring
over the smaller integer ring, every determinant of an integral pair would be a multiple
of the determinant of that generating pair. The pairs involving $s$ and $(1+as/2)/2$
give incompatible conditions on its denominator.

## References

* Brian Conrad, Math 210B, *Quadratic integer rings*, Example 2.3, p. 3,
  <https://math.stanford.edu/~conrad/210BPage/handouts/quadint.pdf>.
-/

namespace MathlibExt.NumberTheory

open QuadraticAlgebra NumberField Module Polynomial
open scoped TensorProduct QuadraticAlgebra

local notation "K" => QuadraticAlgebra ℚ (-6) 0
local notation "J" => QuadraticAlgebra ℚ (-3) 0
local notation "L" => QuadraticAlgebra K 2 0
public instance bmsnInst1 : Fact (¬IsSquare (-6:ℚ)) := ⟨not_isSquare_of_neg (by norm_num)⟩
public instance bmsnInst2 : Fact (¬IsSquare (-3:ℚ)) := ⟨not_isSquare_of_neg (by norm_num)⟩
public instance bmsnInst3 : Fact (¬IsSquare (2:K)) := by
  constructor; rintro ⟨x,h⟩
  have r := congrArg QuadraticAlgebra.re h; have i := congrArg QuadraticAlgebra.im h
  norm_num at r i
  have z : x.re*x.im=0 := by linarith
  rcases mul_eq_zero.mp z with e|e
  · rw [e] at r; nlinarith [sq_nonneg x.im]
  · have sq : IsSquare (2:ℚ) := ⟨x.re,by rw [e] at r; linarith⟩
    obtain ⟨n,hn⟩ := Rat.isSquare_natCast_iff.mp (show IsSquare ((2:ℕ):ℚ) from sq)
    have small : n≤1 := by nlinarith
    interval_cases n <;> contradiction
private instance bmsnInst4 : NumberField K := NumberField.of_module_finite ℚ K
private instance bmsnInst5 : NumberField J := NumberField.of_module_finite ℚ J
private instance bmsnInst6 : NumberField L := NumberField.of_module_finite K L
private lemma thetaSq : (ω : K)^2 = -6 := by rw [sq,omega_mul_omega_eq_mk]; ext <;> norm_num
private lemma coords (x : K) (hx : IsIntegral ℤ x) : ∃ a b : ℤ, x.re=a ∧ x.im=b := by
  have sf' : Squarefree (-6:ℤ) := by
    rw [← Int.squarefree_natAbs]; change Squarefree (2*3:ℕ)
    exact (Nat.squarefree_mul (by decide)).mpr ⟨Nat.prime_two.squarefree,Nat.prime_three.squarefree⟩
  obtain ⟨a,b,h⟩ := (NumberField.mem_integralClosure_iff_of_sq_eq
    (finrank_eq_two (-6:ℚ) 0) (show (ω:K)^2=((-6:ℤ):K) by simpa using thetaSq)
    sf' (by decide) x).mp hx
  norm_num at h; refine ⟨a,b,?_,?_⟩ <;> rw [h] <;> simp
private lemma norm_ge (x : K) (hx : IsIntegral ℤ x) (nz : x ≠ 0) : (1:ℚ)≤x.norm := by
  obtain ⟨a,b,ha,hb⟩ := coords x hx
  have ne : a≠0 ∨ b≠0 := by by_contra! h; exact nz (by ext <;> simp [ha,hb,h.1,h.2])
  rw [norm_def,ha,hb]; norm_num; rcases ne with h|h
  · have : 1 ≤ a*a := by nlinarith [sq_pos_of_ne_zero h]
    exact_mod_cast (show 1 ≤ a*a+6*b*b by nlinarith [sq_nonneg b])
  · have : 1 ≤ b*b := by nlinarith [sq_pos_of_ne_zero h]
    exact_mod_cast (show 1 ≤ a*a+6*b*b by nlinarith [sq_nonneg a])
private abbrev W (x y : L) := x.re*y.im-x.im*y.re
private lemma discriminantIntegral (u v : 𝓞 L) : IsIntegral ℤ (8*(W (u:L) (v:L))^2) := by
  let σ := (starAlgEquiv (R := K) (a := 2) (b := 0)).toAlgHom.restrictScalars ℤ
  let D := (v:L)*σ u-(u:L)*σ v
  have hi : IsIntegral ℤ D := (v.isIntegral_coe.mul (u.isIntegral_coe.map σ)).sub
    (u.isIntegral_coe.mul (v.isIntegral_coe.map σ))
  have e : D^2=algebraMap K L (8*(W (u:L) (v:L))^2) := by
    change ((v:L)*star (u:L)-(u:L)*star (v:L))^2=_
    change (_ * _ - _ * _) ^ 2 = (⟨8*(W (u:L) (v:L))^2,0⟩:L)
    rw [sq]; apply QuadraticAlgebra.ext <;> simp [W] <;> ring
  apply (isIntegral_algebraMap_iff (B := L)).mp; rw [← e]; exact hi.pow _
private def twoGen (u v : 𝓞 L) := ∀ x : 𝓞 L, ∃ a b : 𝓞 K, x=a • u+b • v
private lemma noPair (u v : 𝓞 L) (gen : twoGen u v) : False := by
  let T := W (u:L) (v:L)
  have div (x y : 𝓞 L) : ∃ c : 𝓞 K, W (x:L) (y:L)=(c:K)*T := by
    obtain ⟨a,b,e⟩ := gen x; obtain ⟨d,f,g⟩ := gen y; refine ⟨a*f-b*d,?_⟩
    rw [e,g]; simp only [Algebra.smul_def]
    change W ((⟨(a:K),0⟩:L)*u+(⟨(b:K),0⟩:L)*v) ((⟨(d:K),0⟩:L)*u+(⟨(f:K),0⟩:L)*v)=((a:K)*f-b*d)*T
    simp [W,T]; ring
  let s : L := ω
  have s2 : s^2=2 := by rw [sq,omega_mul_omega_eq_mk]; ext <;> norm_num
  let w : L := ⟨⟨1/2,0⟩,⟨0,1/4⟩⟩
  have ew : w^2-w+1=0 := by
    rw [sq]; ext <;> norm_num [w,norm_def]
  let S : 𝓞 L := ⟨s,IsIntegral.of_pow (n := 2) (by decide) (by
    rw [s2]; exact isIntegral_natCast (R := ℤ) (B := L) 2)⟩
  let B : 𝓞 L := ⟨w,⟨X^2-X+1,by monicity!,by simpa using ew⟩⟩
  obtain ⟨c,hc⟩ := div 1 S; obtain ⟨f,hf⟩ := div 1 B
  have cT : (c:K)*T=1 := by change W 1 (ω:L)=_ at hc; simpa [W] using hc.symm
  have fT : (f:K)*T=(⟨0,1/4⟩:K) := by simpa [W,B,w] using hf.symm
  have eqω : (4:K)*(⟨0,1/4⟩:K)=ω := by ext <;> norm_num
  have rel : (4:K)*f=(ω:K)*c := by linear_combination 4*(c:K)*fT-4*(f:K)*cT+(c:K)*eqω
  obtain ⟨a,b,ha,hb⟩ := coords c c.isIntegral_coe
  obtain ⟨i,j,hi,hj⟩ := coords f f.isIntegral_coe
  have re : (4:ℚ)*i= -(6*b) := by simpa [ha,hb,hi,hj] using congrArg QuadraticAlgebra.re rel
  have im : (4:ℚ)*j=a := by simpa [ha,hb,hi,hj] using congrArg QuadraticAlgebra.im rel
  have eq1 : a=4*j := by apply Rat.intCast_injective; push_cast; exact im.symm
  have eq2 : 4*i= -6*b := by apply Rat.intCast_injective; push_cast; linarith
  have nz : a≠0 ∨ b≠0 := by
    by_contra! h
    have e : (c:K)=0 := by ext <;> simp [ha,hb,h.1,h.2]
    simp [e] at cT
  have large : (8:ℚ)<(c:K).norm := by
    have Z : 8 < a*a+6*b*b := by
      rcases nz with h|h
      · have jne : j≠0 := by omega
        rw [eq1]; nlinarith [sq_pos_of_ne_zero jne,sq_nonneg b]
      · have bb : b≤ -2 ∨ 2≤b := by omega
        rcases bb with hh|hh
        · nlinarith [sq_nonneg a,mul_nonneg (show 0≤ -b-2 by omega) (show 0≤ -b+2 by omega)]
        · nlinarith [sq_nonneg a,mul_nonneg (show 0≤b-2 by omega) (show 0≤b+2 by omega)]
    have rat : (8:ℚ)<(a:ℚ)*a+6*b*b := by exact_mod_cast Z
    rw [norm_def,ha,hb]; linarith
  have nonzero : T≠0 := fun e ↦ by simp [e] at cT
  have lb := norm_ge (8*T^2) (discriminantIntegral u v)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ nonzero))
  have id : (c:K)^2*(8*T^2)=8 := by linear_combination 8*((c:K)*T+1)*cT
  have n := congrArg QuadraticAlgebra.norm id
  rw [map_mul,map_pow] at n
  have eight : (8:K).norm=64 := by norm_num [norm_def]
  rw [eight] at n; nlinarith [mul_le_mul_of_nonneg_left lb (sq_nonneg (c:K).norm)]

private noncomputable def emb : J →ₐ[ℚ] L :=
  QuadraticAlgebra.lift ⟨⟨0,⟨0,1/2⟩⟩,by
    change (_:L)*_ = (-3:ℚ) • (1:L) + (0:ℚ) • _
    ext <;> norm_num⟩

/-- **The biquadratic integers for the radicands minus six and minus three are not free.**
In the compositum over the rationals, the integer ring is not free over the integers of
$\mathbb Q(\sqrt{-6})$. Multiplication from the tensor product of the two quadratic
integer rings is not surjective. In the displayed model the outer quadratic generator
is $\sqrt 2$, and $\sqrt{-3}$ maps to $\sqrt{-6}\sqrt2/2$.

Source: Brian Conrad, Math 210B, *Quadratic integer rings*, Example 2.3, p. 3,
<https://math.stanford.edu/~conrad/210BPage/handouts/quadint.pdf>. The handout states
nonfreeness without proof; the determinant and denominator proof is derived here. -/
public theorem biquadratic_minus_six_nonfree :
    ¬ Module.Free (𝓞 K) (𝓞 L) ∧ ∃ j : J →ₐ[ℚ] L, j ω=(⟨0,⟨0,1/2⟩⟩:L) ∧
      Function.Bijective (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom ℚ K L) j
        (fun _ _ ↦ Commute.all ..) : K ⊗[ℚ] J →ₐ[ℚ] L) ∧
      ¬Function.Surjective (Algebra.TensorProduct.lift
        (algebraMap (𝓞 K) (𝓞 L)).toIntAlgHom (RingOfIntegers.mapRingHom j.toRingHom).toIntAlgHom
        (fun _ _ ↦ Commute.all ..) : (𝓞 K) ⊗[ℤ] (𝓞 J) →ₐ[ℤ] (𝓞 L)) := by
  classical
  constructor
  · intro free
    have rank : finrank (𝓞 K) (𝓞 L)=2 :=
      (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm.trans (finrank_eq_two 2 0)
    let b := finBasisOfFinrankEq (𝓞 K) (𝓞 L) rank
    exact noPair (b 0) (b 1) (fun x ↦ ⟨b.repr x 0,b.repr x 1,by
      simpa only [Fin.sum_univ_two] using (b.sum_repr x).symm⟩)
  · refine ⟨emb,by simp [emb],?_,?_⟩
    · let m := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom ℚ K L) emb
        (fun _ _ ↦ Commute.all ..)
      let h : K := ⟨0,-1/3⟩
      have inv : h*(⟨0,2⁻¹⟩:K)=1 := by ext <;> norm_num [h]
      have sur : Function.Surjective m := by
        intro x; refine ⟨x.re ⊗ₜ[ℚ] 1 + (x.im*h) ⊗ₜ[ℚ] (ω:J),?_⟩
        rw [map_add]; change (⟨x.re,0⟩:L)*emb 1+(⟨x.im*h,0⟩:L)*emb ω=x
        rw [map_one,mul_one,show emb ω=(⟨0,⟨0,1/2⟩⟩:L) by simp [emb]]
        apply QuadraticAlgebra.ext <;> simp [mul_assoc,inv]
      refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := m.toLinearMap) ?_).mpr sur,sur⟩
      rw [Module.finrank_tensorProduct,← Module.finrank_mul_finrank ℚ K L,
        finrank_eq_two (-3:ℚ) 0,finrank_eq_two (2:K) 0]
    · intro sur
      let g := RingOfIntegers.mapRingHom emb.toRingHom
      let b := finBasisOfFinrankEq ℤ (𝓞 J) ((RingOfIntegers.rank J).trans (finrank_eq_two (-3:ℚ) 0))
      let u := g (b 0); let v := g (b 1)
      apply noPair u v; intro x; obtain ⟨t,rfl⟩ := sur x
      induction t using TensorProduct.inductionOn with
      | tmul a y =>
        refine ⟨a*(b.repr y 0:ℤ),a*(b.repr y 1:ℤ),?_⟩
        have eq := congrArg g (b.sum_repr y).symm
        simp only [Fin.sum_univ_two,map_add,zsmul_eq_mul] at eq
        change algebraMap (𝓞 K) (𝓞 L) a*g y=_
        rw [eq]; simp [u,v,Algebra.smul_def]; ring
      | add t s ht hs => obtain ⟨a,b,ha⟩ := ht; obtain ⟨c,d,hc⟩ := hs
                         exact ⟨a+c,b+d,by rw [map_add,ha,hc,add_smul,add_smul]; abel⟩

end MathlibExt.NumberTheory
