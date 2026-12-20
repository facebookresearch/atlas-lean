/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-! # Two seven-adic progressions in the field of square root of minus five -/

namespace MetaMathlibExt
open PadicInt Polynomial
local instance cancellationPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev Z := ℤ_[7]
private lemma valTest (z : Z) (Z0 : z ≠ 0) (n : ℕ) : n≤z.valuation ↔ toZModPow n z=0 := by
  rw [← mem_span_pow_iff_le_valuation _ Z0,← ker_toZModPow,RingHom.mem_ker]
private lemma roots : ∃ t : Z, t^2= -5 ∧ toZMod t=3 ∧ toZModPow 3 t=311 := by
  let f : ℤ[X] := X^2+5
  have E (x : Z) : f.aeval x=x^2+5 := by simp [f,map_ofNat]
  have D (x : Z) : f.derivative.aeval x=2*x := by simp [f,map_ofNat]
  have small (z : Z) : ‖z‖<1 ↔ toZMod z=0 := by
    rw [norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,← ker_toZMod]; rfl
  have N : ‖(2:Z)*3‖=1 := by
    rw [show (2:Z)*3=(6:ℕ) by norm_num]; exact norm_natCast_eq_one_iff.mpr (by decide)
  have S : ‖(3:Z)^2+5‖<1 := (small _).mpr (by rw [map_add,map_pow,map_ofNat,map_ofNat]; decide)
  obtain ⟨t,T,H,_,_⟩ := hensels_lemma (F:=f) (a:=(3:Z)) (by rwa [E,D,N,one_pow])
  rw [E] at T; rw [D,N,small,map_sub,map_ofNat,sub_eq_zero] at H
  have U : IsUnit (t+311) :=
    PadicInt.isUnit_iff.mpr (le_antisymm (norm_le_one _) (le_of_not_gt fun h ↦ by
    have z := (small _).mp h; rw [map_add,map_ofNat,H] at z; revert z; decide))
  have u := U.map (toZModPow 3); rw [map_add,map_ofNat] at u
  have q := congrArg (toZModPow 3) T; rw [map_add,map_pow,map_ofNat,map_zero] at q
  refine ⟨t,by linear_combination T,H,?_⟩; apply sub_eq_zero.mp; apply u.mul_left_inj.mp
  rw [zero_mul]
  have B : (311:ZMod (7^3))^2+5=0 := by decide +kernel
  linear_combination q - B
private lemma profile (t c : Z) (T : t ^ 2 = -5) (C : 67 * c = -(14 + t)) (m : ℤ) :
    let y := 8+9*t; let x := 1+2*t
    (x+m*y).valuation=y.valuation+((m:Z)-c).valuation ∧
    ∀ k : ℕ, y.valuation+k≤(x+m*y).valuation ↔ (m:ZMod (7^k))=toZModPow k c := by
  let y := 8+9*t; let x := 1+2*t
  have Y : y≠0 := by
    intro h; change 8+9*t=0 at h; have e : (469:Z)=0 := by linear_combination (8-9*t)*h+81*T
    norm_num at e
  have M : (m:Z)-c≠0 := by
    intro h; obtain rfl := (sub_eq_zero.mp h).symm
    have E : t=((-67*m-14:ℤ):Z) := by push_cast; linear_combination C
    rw [E] at T; have e : (-67*m-14)^2=(-5:ℤ) := by exact_mod_cast T
    nlinarith [sq_nonneg (-67*m-14)]
  have A : x+m*y=((m:Z)-c)*y := by
    apply mul_left_cancel₀ (by norm_num : (67:Z)≠0); dsimp only [x,y]
    linear_combination (8+9*t)*C-9*T
  have K := valuation_mul M Y; change (x+m*y).valuation=_ ∧ _; rw [A,K,add_comm _ y.valuation]
  refine ⟨rfl,fun k ↦ ?_⟩; rw [Nat.add_le_add_iff_left,valTest _ M,map_sub,map_intCast,sub_eq_zero]

/-- **Two disjoint seven-adic progressions govern cancellation for an integral parameter.**
In the two embeddings of $s^2=-5$ over seven, put $x=1+2s$ and $y=8+9s$. At the first
place the valuation of $x+my$ is $1$ plus the $7$-adic valuation of $m-a$; at the second
place it equals the $7$-adic valuation of $m-b$, for two specified seven-adic integers
$a$ and $b$. The centers are $246$ and $286$ modulo $343$.

Source: K. Conrad, [*Ostrowski for number fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskinumbfield.pdf),
Examples 2.2 and 4.3, pp. 1, 6. The parameter families and center digits are derived. -/
public theorem two_seven_adic_progressions_control_cancellation_in_the_minus_five_field :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let s := Zsqrtd.sqrtd (d:= -5); let x := 1+2*s; let y := 8+9*s
    ∃ (F G : Zsqrtd (-5) →+* ℤ_[7]) (a b : ℤ_[7]), toZMod (F s)=3 ∧ toZMod (G s)=4 ∧
      67*a= -(14+F s) ∧ 67*b= -(14+G s) ∧ toZModPow 3 a=246 ∧ toZModPow 3 b=286 ∧
      (∀ k : ℕ, 0<k → toZModPow k a≠toZModPow k b) ∧ ∀ m : ℤ,
      (F (x+m*y)).valuation=1+((m:ℤ_[7])-a).valuation ∧
      (G (x+m*y)).valuation=((m:ℤ_[7])-b).valuation ∧ ∀ k : ℕ,
        (k+1≤(F (x+m*y)).valuation ↔ (m:ZMod (7^k))=toZModPow k a) ∧
        (k≤(G (x+m*y)).valuation ↔ (m:ZMod (7^k))=toZModPow k b) := by
  obtain ⟨t,T,Zr,R⟩ := roots
  let F := Zsqrtd.lift (d:= -5) (⟨t,by simpa [← sq] using T⟩)
  let G := Zsqrtd.lift (d:= -5) (⟨-t,by simpa [← sq] using T⟩)
  have FT : F Zsqrtd.sqrtd=t := by simp [F,Zsqrtd.lift_apply_apply,Zsqrtd.sqrtd]
  have GT : G Zsqrtd.sqrtd= -t := by simp [G,Zsqrtd.lift_apply_apply,Zsqrtd.sqrtd]
  obtain ⟨j,J⟩ := PadicInt.isUnit_iff.mpr
    (show ‖(67:Z)‖=1 from norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 67))
  let c (z : Z) := j⁻¹.val*(-(14+z))
  have C (z : Z) : 67*c z= -(14+z) := by
    dsimp only [c]; rw [← J,← mul_assoc,Units.mul_inv,one_mul]
  have dig (z : Z) (v d : ℕ) (D : toZModPow 3 z=v) (K : (67:ZMod (7^3))*d= -(14+v)) :
      toZModPow 3 (c z)=d := by
    have L := congrArg (toZModPow 3) (C z); simp only [map_mul,map_ofNat,map_neg,map_add,D] at L
    have u := j.isUnit.map (toZModPow 3); rw [J,map_ofNat] at u
    exact u.mul_right_inj.mp (L.trans K.symm)
  have A := dig t 311 246 R (by decide)
  have B := dig (-t) 32 286 (by rw [map_neg,R]; decide)
    (by decide)
  have small (z : Z) (d : ℕ) (H : toZModPow 3 z=d) (k : ℕ) (K : k≤3) :
      toZModPow k z=d := by rw [← cast_toZModPow k 3 K,H,ZMod.cast_natCast (pow_dvd_pow _ K)]
  have valuation (z : Z) (d v : ℕ) (D : toZModPow 3 z=d) (h : v<3)
      (zero : (d:ZMod (7^v))=0) (nz : (d:ZMod (7^(v+1)))≠0) : z.valuation=v := by
    have e := small _ _ D (v+1) (by omega); have a := small _ _ D v (by omega)
    have ne : z≠0 := by rintro rfl; rw [map_zero] at e; exact nz e.symm
    have l := (valTest z ne v).mpr (a.trans zero)
    have u : ¬v+1≤z.valuation := fun V ↦ nz (e.symm.trans ((valTest z ne _).mp V)); omega
  have Y := valuation (8+9*t) 63 1 (by rw [map_add,map_mul,map_ofNat,map_ofNat,R]; decide)
    (by decide) (by decide) (by decide)
  have Y' := valuation (8+9*(-t)) 296 0
    (by rw [map_add,map_mul,map_ofNat,map_ofNat,map_neg,R]; decide)
    (by decide) (by decide) (by decide)
  refine ⟨F,G,c t,c (-t),by rw [FT,Zr],by rw [GT,map_neg,Zr]; decide,
    by rw [FT]; exact C t,by rw [GT]; exact C (-t),A,B,?_,?_⟩
  · intro k K h; apply (by decide : (246:ZMod (7^1))≠286)
    have D := congrArg (fun x : ZMod (7^k) ↦ (x.cast:ZMod (7^1))) h
    simp only [cast_toZModPow 1 k K,small _ _ A 1 (by decide),small _ _ B 1 (by decide)] at D
    exact D
  · intro m; simp only [map_add,map_mul,map_intCast,map_one,map_ofNat,FT,GT]
    obtain ⟨W,H⟩ := profile t (c t) T (C t) m
    obtain ⟨V,K⟩ := profile (-t) (c (-t)) (by simpa using T) (C _) m
    rw [Y] at W H; simp only [Y',zero_add] at V K
    exact ⟨W,V,fun k ↦ ⟨by simpa only [add_comm k 1] using H k,K k⟩⟩

end MetaMathlibExt
