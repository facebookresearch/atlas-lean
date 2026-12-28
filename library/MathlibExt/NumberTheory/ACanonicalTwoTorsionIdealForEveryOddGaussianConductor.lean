/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-! # A marked ideal class for Gaussian orders of odd conductor c > 1 -/

namespace MetaMathlibExt
open Ideal
open scoped nonZeroDivisors
private abbrev O (c : ℤ) := Zsqrtd (-(c^2))
private abbrev S := Zsqrtd (-1)
private def incl (c : ℤ) : O c →+* S :=
  Zsqrtd.lift ⟨⟨0,c⟩,by apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,
    Zsqrtd.re_intCast,Zsqrtd.im_intCast] <;> ring⟩
private lemma coords (c : ℤ) (x y : ℤ) : incl c ⟨x,y⟩=⟨x,c*y⟩ := by
  change (x:S)+(y:S)*(⟨0,c⟩:S)=_; apply Zsqrtd.ext <;> simp [mul_comm]
private abbrev t (c : ℤ) : O c := ⟨c,1⟩
private abbrev J (c : ℤ) : Ideal (O c) := span {2,t c}
private abbrev P : Ideal S := span {(⟨1,1⟩:S)}
private lemma lat (c x y : ℤ) : (⟨x,y⟩:O c)∈J c ↔ ∃ a : ℤ, x=2*a+c*y := by
  rw [J,mem_span_pair]; constructor
  · rintro ⟨⟨i,j⟩,⟨k,l⟩,h⟩; have e := congrArg Zsqrtd.re h; have f := congrArg Zsqrtd.im h
    dsimp [t] at e f; refine ⟨i-c*j-c^2*l,?_⟩; linear_combination -e+c*f
  · rintro ⟨a,rfl⟩; exact ⟨a,y,by apply Zsqrtd.ext <;> simp [t]; ring⟩
private lemma memP (x y : ℤ) : (⟨x,y⟩:S)∈P ↔ 2∣x-y := by
  rw [P,mem_span_singleton]; constructor
  · rintro ⟨⟨i,j⟩,h⟩; have e := congrArg Zsqrtd.re h; have f := congrArg Zsqrtd.im h
    dsimp at e f; exact ⟨-j,by linarith⟩
  · rintro ⟨a,h⟩; exact ⟨⟨y+a,-a⟩,by apply Zsqrtd.ext <;> dsimp <;> linarith⟩
private lemma sqJ (c : ℤ) (odd : Odd c) : (J c)^2=span {(2:O c)} := by
  let I := J c; let B := span {(2:O c)}
  have M : (2:O c)∈I := subset_span (by simp)
  have T : t c∈I := subset_span (by simp)
  have sq : t c*t c=(2:O c)*⟨0,c⟩ := by apply Zsqrtd.ext <;> dsimp [t] <;> ring
  rw [pow_two (J c)]; change I*I=B
  apply le_antisymm
  · change span {2,t c} * span {2,t c} ≤ B; rw [span_pair_mul_span_pair]
    apply span_le.mpr; rintro _ (rfl|rfl|rfl|H)
    · exact B.mul_mem_left _ (mem_span_singleton_self _)
    · exact B.mul_mem_right _ (mem_span_singleton_self _)
    · exact B.mul_mem_left _ (mem_span_singleton_self _)
    · obtain rfl := Set.mem_singleton_iff.mp H; exact mem_span_singleton.mpr ⟨_,sq⟩
  · apply (span_singleton_le_iff_mem _).mpr; obtain ⟨k,H⟩ := odd
    have A := (I*I).mul_mem_left (c:O c) (Ideal.mul_mem_mul M T)
    have D := (I*I).sub_mem A (Ideal.mul_mem_mul T T)
    have E := (I*I).sub_mem D ((I*I).mul_mem_left ((2*k*(k+1):ℤ):O c) (Ideal.mul_mem_mul M M))
    convert E using 1; apply Zsqrtd.ext <;> dsimp [t] <;>
      simp only [Zsqrtd.re_intCast,Zsqrtd.im_intCast,H] <;> ring
private lemma extJ (c : ℤ) (odd : Odd c) : (J c).map (incl c)=P := by
  rw [J,map_span,Set.image_pair,map_ofNat,coords]; obtain ⟨k,H⟩ := odd
  apply le_antisymm
  · apply span_le.mpr; rintro _ (rfl|e)
    · exact mem_span_singleton.mpr ⟨⟨1,-1⟩,by decide⟩
    · obtain rfl := Set.mem_singleton_iff.mp e; exact (memP ..).mpr ⟨0,by ring⟩
  · apply (span_singleton_le_iff_mem _).mpr; apply mem_span_pair.mpr
    exact ⟨⟨-k,-k⟩,1,by apply Zsqrtd.ext <;> dsimp <;> linarith⟩
private lemma nonprincipal (c : ℤ) (h : 1 < c) (odd : Odd c) [IsDomain (O c)] :
    ¬(J c).IsPrincipal := by
  rintro ⟨⟨u,U⟩⟩; have E := sqJ c odd; rw [U,span_singleton_pow] at E
  have N := Zsqrtd.norm_eq_of_associated (by nlinarith [sq_nonneg c])
    (span_singleton_eq_span_singleton.mp E)
  rw [pow_two u,Zsqrtd.norm_mul] at N
  have N2 : (2:O c).norm=4 := by simp [Zsqrtd.norm_def]
  rw [N2] at N
  have H := Zsqrtd.norm_nonneg (by nlinarith [sq_nonneg c]) u
  have eq : u.norm=2 := by nlinarith
  rcases u with ⟨a,b⟩; change a*a - -(c^2)*b*b=2 at eq
  have B : b=0 := by
    by_contra n; have b1 : 1≤b*b := by nlinarith [sq_pos_of_ne_zero n]
    have CC : 4≤c*c := by nlinarith [mul_self_nonneg (c-2)]
    nlinarith [mul_nonneg (by omega : 0≤c*c-4) (by omega : 0≤b*b-1),sq_nonneg a]
  subst b; simp only [mul_zero,sub_zero] at eq
  have := congrArg (fun k : ℤ ↦ (k:ZMod 4)) eq; push_cast at this
  exact (by decide : ∀ x : ZMod 4, x*x≠2) _ this
private lemma modTwo (c : ℤ) : Nonempty (O c ⧸ J c ≃+* ZMod 2) := by
  let f : O c →+* ZMod 2 := Zsqrtd.lift ⟨(c:ZMod 2),by
    push_cast; exact (show ∀ z : ZMod 2, z*z = -z^2 by decide) c⟩
  have ker : J c=RingHom.ker f := by
    ext ⟨x,y⟩; rw [lat]; change _ ↔ (x:ZMod 2)+y*c=0
    constructor
    · rintro ⟨a,rfl⟩; push_cast; exact (by decide : ∀ a c y : ZMod 2, 2*a+c*y+y*c=0) _ _ _
    · intro H; have v : ((x-c*y:ℤ):ZMod 2)=0 := by push_cast; exact
          (by decide : ∀ x y c : ZMod 2, x+y*c=0 → x-c*y=0) _ _ _ H
      obtain ⟨a,A⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp v
      change x-c*y=2*a at A; exact ⟨a,by linarith⟩
  rw [ker]; apply Nonempty.intro; apply RingHom.quotientKerEquivOfSurjective
  intro z; obtain ⟨a,rfl⟩ := ZMod.intCast_surjective z; exact ⟨a,map_intCast ..⟩
private lemma cls {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (I : Ideal R)
    (H : I ^ 2 = span {(2 : R)}) (N : ¬I.IsPrincipal) :
    ∃ u : (FractionalIdeal R⁰ (FractionRing R))ˣ, u.val=I ∧
      (↑u⁻¹ : FractionalIdeal R⁰ (FractionRing R))=
        FractionalIdeal.spanSingleton R⁰ (1/2:FractionRing R)*
          (I:FractionalIdeal R⁰ (FractionRing R)) ∧
      orderOf (ClassGroup.mk (FractionRing R) u)=2 := by
  let K := FractionRing R; let F := FractionalIdeal R⁰ K; let J : F := I
  have Z : J^2=(span {(2:R)}:Ideal R) := by rw [← FractionalIdeal.coeIdeal_pow,H]
  let V : F := FractionalIdeal.spanSingleton R⁰ (1/2:K)*J
  have inv : J*V=1 := by
    change J*(_*J)=_; rw [mul_left_comm,← pow_two,Z,FractionalIdeal.coeIdeal_span_singleton,
      ← map_mul,map_ofNat,one_div,inv_mul_cancel₀ (by norm_num),map_one]
  let u := Units.mkOfMulEqOne J V inv; refine ⟨u,rfl,rfl,orderOf_eq_prime ?_ ?_⟩
  · rw [← map_pow]; apply (ClassGroup.mk_eq_one_of_coe_ideal (I:=u^2) Z).mpr
    exact ⟨2,by norm_num,rfl⟩
  · intro E; obtain ⟨a,_,A⟩ := (ClassGroup.mk_eq_one_of_coe_ideal (I:=u) (I':=I) rfl).mp E
    exact N ⟨⟨a,A⟩⟩

/-- **The ramified Gaussian prime gives a marked two-torsion class at each odd conductor c > 1.**
For an odd integer $c>1$, in the order $\mathbb Z[ci]$ the contraction of $(1+i)$ is $\mathfrak
a=(2,c+ci)$, the set of $x+yci$ with $x\equiv y\pmod2$. Its square is $(2)$, but $\mathfrak a$ is
not principal in $\mathbb Z[ci]$; its extension to $\mathbb Z[i]$ is the principal ideal $(1+i)$.
So the class of $\mathfrak a$ has exact order two. The parity test, the inverse
$\tfrac12\mathfrak a$ and the class order are derived here.

Source: [K. Conrad, *The conductor ideal of an order*
(Example 5.1, pp. 13–14)][conrad2024conductor]. -/
public theorem a_canonical_two_torsion_ideal_for_every_odd_gaussian_conductor
    (c : ℤ) (h : 1 < c) (odd : Odd c) :
    let R := Zsqrtd (-(c^2)); let S := Zsqrtd (-1)
    let I := span {(2:R),(⟨c,1⟩:R)}; let P := span {(⟨1,1⟩:S)}
    ∃ e : R →+* S, Function.Injective e ∧ (∀ a b : ℤ, e ⟨a,b⟩=⟨a,c*b⟩) ∧
      I=P.comap e ∧ I.map e=P ∧ (∀ a b : ℤ, (⟨a,b⟩:R)∈I ↔ ∃ x : ℤ, a=2*x+c*b) ∧
      Nonempty (R ⧸ I ≃+* ZMod 2) ∧ I^2=span {(2:R)} ∧ ¬I.IsPrincipal ∧
      (∃ _ : IsDomain R, ∃ u : (FractionalIdeal R⁰ (FractionRing R))ˣ, u.val=I ∧
        (↑u⁻¹ : FractionalIdeal R⁰ (FractionRing R))=
        FractionalIdeal.spanSingleton R⁰ (1/2:FractionRing R)*
          (I:FractionalIdeal R⁰ (FractionRing R)) ∧
        orderOf (ClassGroup.mk (FractionRing R) u)=2) := by
  have inj : Function.Injective (incl c) := by
    rintro ⟨x,y⟩ ⟨z,w⟩ H; rw [coords,coords] at H; have A := congrArg Zsqrtd.re H
    have B := congrArg Zsqrtd.im H; exact Zsqrtd.ext A (mul_left_cancel₀ (by omega : c≠0) B)
  let _ : IsDomain (O c) := inj.isDomain _
  refine ⟨incl c,inj,coords c,?_,extJ c odd,lat c,modTwo c,sqJ c odd,nonprincipal c h odd,
    inferInstance,cls _ (sqJ c odd) (nonprincipal c h odd)⟩
  ext ⟨x,y⟩; rw [lat,Ideal.mem_comap,coords,memP]; constructor
  · rintro ⟨a,A⟩; exact ⟨a,by linarith⟩
  · rintro ⟨a,A⟩; exact ⟨a,by linarith⟩

end MetaMathlibExt
