/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# A primary Eisenstein prime and the representation of four times its norm

## References

* J. S. Milne, *Class Field Theory*, v4.03, VIII Example 10.1.
-/

namespace QuadraticAlgebra
private abbrev E := QuadraticAlgebra ℤ (-1) (-1)
private def N (u v : ℤ) := u^2-u*v+v^2
private lemma posN (u v : ℤ) (h : u ≠ 0 ∨ v ≠ 0) : 0<N u v := by
  dsimp [N]; rcases h with hu|hv
  · nlinarith [sq_pos_of_ne_zero hu,sq_nonneg v,sq_nonneg (u-v)]
  · nlinarith [sq_nonneg u,sq_pos_of_ne_zero hv,sq_nonneg (u-v)]

private lemma latticePoint (p : ℕ) [hp : Fact p.Prime] (h : p % 3 = 1) : ∃ u v : ℤ, N u v=p := by
  classical
  have dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [Fintype.card_units,ZMod.card]; omega
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card 3 dvd
  let t : ZMod p := z
  have cube : t^3=1 := by exact congrArg Units.val (show z^3=1 by rw [←hz,pow_orderOf_eq_one])
  have ne : t≠1 := by intro e; have : z=1 := Units.ext e; simp [this] at hz
  have eqt : t^2+t+1=0 := by
    apply (mul_eq_zero.mp (show (t-1)*(t^2+t+1)=0 by linear_combination cube)).resolve_left
    exact sub_ne_zero.mpr ne
  let m := p.sqrt
  have lo : m*m<p := by
    refine lt_of_le_of_ne (Nat.sqrt_le _) ?_
    intro e; exact (Nat.prime_iff.mp hp.out).not_isSquare ⟨m,e.symm⟩
  have hi : p<(m+1)*(m+1) := Nat.lt_succ_sqrt _
  let F (ij : Fin (m+1) × Fin (m+1)) : ZMod p := ij.1.val+ij.2.val*t
  obtain ⟨i,j,hn,eqn⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by simpa using hi)
  let u : ℤ := (i.1.val:ℤ)-j.1.val
  let v : ℤ := (i.2.val:ℤ)-j.2.val
  have uv : u≠0 ∨ v≠0 := by
    by_contra! e; apply hn; apply Prod.ext <;> apply Fin.ext <;> dsimp [u,v] at e <;> omega
  have top : N u v < 3*(p:ℤ) := by
    have bu : -(m:ℤ) ≤ u ∧ u≤m := by dsimp [u]; omega
    have bv : -(m:ℤ) ≤ v ∧ v≤m := by dsimp [v]; omega
    have e : (m:ℤ)*m<p := by exact_mod_cast lo
    dsimp [N]; nlinarith [mul_nonneg (sub_nonneg.mpr bu.2) (by linarith : 0≤(m:ℤ)+u),
      mul_nonneg (sub_nonneg.mpr bv.2) (by linarith : 0≤(m:ℤ)+v),
      mul_nonneg (sub_nonneg.mpr bu.2) (sub_nonneg.mpr bv.2),
      mul_nonneg (by linarith : 0≤(m:ℤ)+u) (by linarith : 0≤(m:ℤ)+v)]
  have ez : (u:ZMod p)+(v:ZMod p)*t=0 := by
    dsimp [u,v]; push_cast; dsimp [F] at eqn; linear_combination eqn
  have div : (p:ℤ) ∣ N u v := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
    dsimp [N]; push_cast; linear_combination ((u:ZMod p)-(v:ZMod p)*(t+1))*ez+(v:ZMod p)^2*eqt)
  obtain ⟨k,hk⟩ := div; have po : (0:ℤ)<p := by exact_mod_cast hp.out.pos
  have pos := posN _ _ uv; have bounds : 1≤k ∧ k≤2 := by constructor <;> by_contra! H <;> nlinarith
  have odd : p%2=1 := by have := hp.out.eq_two_or_odd; omega
  have notTwo : k≠2 := by
    intro ek; rw [ek] at hk
    have eqp : p = 2*(p/2)+1 := by omega
    have bad : (N u v:ZMod 4)=2 := by
      rw [hk]; push_cast; nth_rw 1 [eqp]; push_cast
      have H : ∀ w : ZMod 4, (2*w+1)*2=2 := by decide
      exact H _
    have no : ∀ x y : ZMod 4, x^2-x*y+y^2≠2 := by decide +kernel
    exact no u v (by simpa [N] using bad)
  exact ⟨u,v,by rw [show k=1 by omega,mul_one] at hk; exact hk⟩

private lemma primaryCoords (p : ℕ) (hp : p % 3 = 1) {x y : ℤ} (H : N x y = p) :
    ∃ u v : ℤ, N u v=p ∧ (u:ZMod 3)=1 ∧ (v:ZMod 3)=0 := by
  have hz : (x:ZMod 3)^2-x*y+y^2=1 := by
    have h := congrArg (fun a : ℤ => (a:ZMod 3)) H
    have e : (p:ZMod 3)=1 := by rw [←ZMod.natCast_mod p 3,hp]; rfl
    simpa [N,e] using h
  have tab : ∀ a b : ZMod 3, a^2-a*b+b^2=1 →
      (a=1 ∧ b=0) ∨ (a= -1 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=0 ∧ b= -1) ∨
      (a=1 ∧ b=1) ∨ (a= -1 ∧ b= -1) := by decide +kernel
  rcases tab _ _ hz with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · exact ⟨x,y,H,h,k⟩
  · exact ⟨-x,-y,by simpa [N] using H,by simp [h],by simp [k]⟩
  · refine ⟨y-x,-x,?_,by simp [h,k],by simp [h]⟩; unfold N at *; linear_combination H
  · refine ⟨x-y,x,?_,by simp [h,k],h⟩; unfold N at *; linear_combination H
  · refine ⟨y,y-x,?_,k,by simp [h,k]⟩; unfold N at *; linear_combination H
  · refine ⟨-y,x-y,?_,by simp [k],by simp [h,k]⟩; unfold N at *; linear_combination H

private lemma prime_norm (z : E) {p : ℕ} (hp : p.Prime) (hz : z.norm = p) : Prime z := by
  classical
  have z0 : z≠0 := by intro e; rw [e,norm_zero] at hz; exact hp.ne_zero (by exact_mod_cast hz.symm)
  let I : Ideal E := Ideal.span {z}
  let M := I.restrictScalars ℤ
  let f := DistribSMul.toLinearMap ℤ E z
  have rng : LinearMap.range f = M := by
    ext x; change (∃ y, z * y = x) ↔ x ∈ Ideal.span {z}
    rw [Ideal.mem_span_singleton]; exact exists_congr fun y => eq_comm
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp; apply le_antisymm _ bot_le; intro x hx
    change z*x=0 at hx
    have H := congrArg QuadraticAlgebra.norm hx
    rw [map_mul,hz,norm_zero] at H
    have h0 := (mul_eq_zero.mp H).resolve_left (by exact_mod_cast hp.ne_zero)
    by_contra he
    apply (posN x.re x.im (by by_contra! e; apply he; exact QuadraticAlgebra.ext e.1 e.2)).ne'
    simpa [N,norm_def,sq,sub_eq_add_neg] using h0
  let e := (LinearEquiv.ofInjective f inj).trans (LinearEquiv.ofEq _ _ rng)
  have H := Submodule.natAbs_det_equiv M e
  change f.det.natAbs = Nat.card (E ⧸ I) at H
  rw [show f.det=z.norm from det_toLinearMap_eq_norm z,hz,Int.natAbs_natCast] at H
  let : Finite (E ⧸ I) := Nat.finite_of_card_ne_zero (H ▸ hp.ne_zero)
  let : Fintype (E ⧸ I) := Fintype.ofFinite _
  let : Fact p.Prime := ⟨hp⟩
  let iso := ZMod.ringEquivOfPrime (R := E ⧸ I) hp (by rw [←Nat.card_eq_fintype_card]; exact H.symm)
  have : IsDomain (E ⧸ I) := iso.symm.injective.isDomain _
  exact (Ideal.span_singleton_prime z0).mp ((Ideal.Quotient.isDomain_iff_prime I).mp inferInstance)

/-- **A primary Eisenstein factor represents four times a split prime.**
If $p$ is a rational prime congruent to $1$ modulo $3$, the Eisenstein integers contain a
prime $\pi$ of norm $p$ with $\pi\equiv1\pmod3$. Writing $\pi=u+v\omega$, where
$\omega^2+\omega+1=0$, one has $v=3b$, $a=2u-v$, and $4p=a^2+27b^2$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03, VIII, Example 10.1, p. 262, gives the primary normalization and this norm representation. The construction is derived here. -/
public theorem split_eisenstein_prime_four_p_representation (p : ℕ) [hp : Fact p.Prime]
    (h : p % 3 = 1) :
    ∃ π : QuadraticAlgebra ℤ (-1) (-1), Prime π ∧ π.norm = p ∧ π * star π = p ∧
      (3 : QuadraticAlgebra ℤ (-1) (-1)) ∣ π - 1 ∧
      ∃ a b : ℤ, π.im=3*b ∧ a=2*π.re-π.im ∧ 4*(p:ℤ)=a^2+27*b^2 := by
  obtain ⟨x,y,H⟩ := latticePoint p h
  obtain ⟨u,v,hN,hu,hv⟩ := primaryCoords p h H
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hv
  have du : ((u-1:ℤ):ZMod 3)=0 := by simp [hu]
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp du
  let π : E := ⟨u,v⟩
  have norm : π.norm=p := by dsimp [π,norm_def]; unfold N at hN; linear_combination hN
  have split : π*star π=p := by rw [←algebraMap_norm_eq_mul_star,norm,map_natCast]
  refine ⟨π,prime_norm π hp.out norm,norm,split,⟨⟨w,b⟩,?_⟩,2*u-v,b,hb,rfl,?_⟩
  · apply QuadraticAlgebra.ext <;> simp [π,re_mul,im_mul] <;> omega
  · unfold N at hN; rw [hb] at hN ⊢; linear_combination -4*hN

end QuadraticAlgebra
