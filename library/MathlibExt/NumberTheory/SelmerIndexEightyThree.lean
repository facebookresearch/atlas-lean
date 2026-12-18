/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# An index divisor for the degree-130 Selmer trinomial

In the integral power order, divide the first divided difference at eight by 83. A second
divided difference gives an integral equation for the resulting fraction, while its leading
coordinate prevents it from belonging to the original power order.

## References

* Keith Conrad, *The Galois group of xⁿ − x − 1 over Q*, §3, Theorem 3.1, pp. 3–4,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/galoisselmerpoly.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial AdjoinRoot

private noncomputable abbrev P : ℤ[X] := X^130-X-1
private lemma mon : P.Monic := by dsimp [P]; monicity!
private lemma degreeP : P.natDegree = 130 := by dsimp [P]; compute_degree!
private instance : IsDomain (AdjoinRoot P) := AdjoinRoot.isDomain_of_prime
  (Polynomial.X_pow_sub_X_sub_one_irreducible (n := 130) (by decide)).prime
private instance : CharZero (AdjoinRoot P) := by
  have H := AdjoinRoot.of.injective_of_degree_ne_zero (f := P) (by
    rw [degree_eq_natDegree mon.ne_zero,degreeP]; decide)
  constructor; intro a b h; exact_mod_cast H (show (of P) (a:ℤ) = (of P) (b:ℤ) by simpa using h)

private lemma indexWitness {A : Type*} [CommRing A] [IsDomain A] [CharZero A] [Module.Finite ℤ A]
    (y : FractionRing A) (hi : IsIntegral ℤ y) (hnot : y ∉ (algebraMap A (FractionRing A)).range)
    (hm : 83 * y ∈ (algebraMap A (FractionRing A)).range) :
    (algebraMap A (FractionRing A)).range < (integralClosure ℤ (FractionRing A)).toSubring ∧
    83 ∣ (algebraMap A (FractionRing A)).range.toAddSubgroup.relIndex
      (integralClosure ℤ (FractionRing A)).toSubring.toAddSubgroup := by
  let R := (algebraMap A (FractionRing A)).range
  let O := integralClosure ℤ (FractionRing A)
  have sub : R ≤ O.toSubring := by
    rintro _ ⟨x,rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := ℤ) x).map
      (IsScalarTower.toAlgHom ℤ A (FractionRing A))
  refine ⟨lt_of_le_of_ne sub (fun eq ↦ hnot (eq ▸ hi)),?_⟩
  let H := R.toAddSubgroup.addSubgroupOf O.toSubring.toAddSubgroup
  let x : O := ⟨y,hi⟩
  let v := QuotientAddGroup.mk' H x
  have hv : v ≠ 0 := fun he ↦ hnot ((QuotientAddGroup.eq_zero_iff _).mp he)
  have h83 : 83 • v = 0 := by
    change 83 • ((QuotientAddGroup.mk' H) x) = 0; rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr; change ((83:ℕ) • y) ∈ R
    simpa only [nsmul_eq_mul,Nat.cast_ofNat] using hm
  have : Fact (Nat.Prime 83) := ⟨by decide⟩
  exact (addOrderOf_eq_prime h83 hv) ▸ addOrderOf_dvd_natCard v

/-- **Eighty-three divides the index of the degree-130 Selmer power order.**
Put $A=\mathbb Z[T]/(T^{130}-T-1)$, $K=\operatorname{Frac}(A)$, and let $O$ be the integral
closure of $\mathbb Z$ in $K$. The image of $A$ is strictly smaller than $O$, and its additive
index in $O$ is divisible by $83$. This concerns the specified generator, not every power basis.

Source: Keith Conrad, *The Galois group of xⁿ − x − 1 over Q*, §3, Theorem 3.1 and Method 1,
pp. 3–4, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/galoisselmerpoly.pdf>. The index
obstruction is stated there; the explicit integral element used in the proof is derived here. -/
public theorem selmer_index_eighty_three :
    let A := AdjoinRoot (X^130-X-1 : ℤ[X])
    let K := FractionRing A
    (algebraMap A K).range < (integralClosure ℤ K).toSubring ∧
      83 ∣ (algebraMap A K).range.toAddSubgroup.relIndex
        (integralClosure ℤ K).toSubring.toAddSubgroup := by
  intro A K
  let i := algebraMap A K
  let f := P /ₘ (X - C 8); let g := f /ₘ (X-C 8)
  let u := mk P f; let v := mk P g; let a := root P
  have rel (Q : ℤ[X]) : (X-C 8)*(Q /ₘ (X-C 8)) = Q-C (Q.eval 8) := by
    rw [X_sub_C_mul_divByMonic_eq_sub_modByMonic,modByMonic_X_sub_C_eq_C_eval]
  have eq1 : (a-8)*u = -(P.eval 8 : ℤ) := by
    have T := congrArg (mk P) (rel P); simpa [a,u,f,map_ofNat] using T
  have eq2 : (a-8)*v = u-(f.eval 8:ℤ) := by
    have T := congrArg (mk P) (rel f); simpa [a,u,v,g,map_ofNat] using T
  have fd : f.eval 8=P.derivative.eval 8 := by
    have H := congrArg (fun w : ℤ[X] ↦ w.eval 8)
      (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative P 8)
    simpa [f] using H
  have e0 : (83:ℤ)^2 ∣ P.eval 8 := by norm_num [P]
  have e1 : (83:ℤ) ∣ f.eval 8 := by rw [fd]; norm_num [P,derivative_pow]
  obtain ⟨b,hb⟩ := e0; obtain ⟨c,hc⟩ := e1
  have pol : u^2 - (83: A)*c*u + (83:A)^2*b*v = 0 := by
    have T := eq1; have U := eq2; rw [hb] at T; rw [hc] at U
    push_cast at T U; linear_combination v*T - u*U
  let y : K := i u/83
  have hlt : f.natDegree = 129 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C _),degreeP,natDegree_X_sub_C]
  have fm : f.Monic := (leadingCoeff_divByMonic_of_monic (monic_X_sub_C 8) (by
    rw [degree_X_sub_C,degree_eq_natDegree mon.ne_zero,degreeP]; decide)).trans mon
  have n83 : (83:K) ≠ 0 := by norm_num
  have hy : (83:K)*y=i u := by dsimp [y]; field_simp
  have : Module.Finite ℤ A := mon.finite_adjoinRoot
  apply indexWitness y _ _ ⟨u,hy.symm⟩
  · apply isIntegral_trans (A := A) y
    refine ⟨X^2-C (c:A)*X+C ((b:A)*v),by monicity!,?_⟩
    have H := congrArg i pol
    simp only [map_zero,map_add,map_sub,map_mul,map_pow,map_ofNat,map_intCast] at H
    change aeval y (X^2-C (c:A)*X+C ((b:A)*v))=0
    rw [map_add,map_sub,map_pow,map_mul,aeval_X,aeval_C,aeval_C,map_mul,map_intCast,map_intCast]
    change y^2-(c:K)*y+(b:K)*i v=0
    dsimp [y]; field_simp; linear_combination H
  · rintro ⟨w,hw⟩
    have e : (83:A)*w=u := (IsFractionRing.injective A K) (by rw [map_mul,map_ofNat,hw,hy])
    let D := modByMonicHom mon
    have HH := congrArg (fun z : A ↦ (D z).coeff 129) e
    rw [show (83:A)*w = (83:ℤ) • w by simp [zsmul_eq_mul],map_smul] at HH
    have eqf : D u=f := by
      rw [show D u=f%ₘP from rfl,modByMonic_eq_self_iff mon |>.mpr]
      exact degree_lt_degree (by rw [hlt,degreeP]; decide)
    rw [eqf,← hlt,coeff_natDegree,fm.leadingCoeff] at HH
    change (83 • (D w : ℤ[X])).coeff f.natDegree = 1 at HH
    simp only [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul] at HH; omega

end MathlibExt.NumberTheory
