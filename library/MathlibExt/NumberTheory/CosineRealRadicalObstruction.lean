/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# Real radicals and regular polygons

Over a real field, an odd prime root of an element of the base cannot first appear in
an abelian Galois extension inside the reals: its conjugates have the same odd power.
Keeping track of the remaining degree of the real cyclotomic generator across a radical
tower gives a stronger obstruction than nonconstructibility by square roots alone.

## References

* Brian Conrad, Math 210B, *Radical towers and roots of unity*, Theorems 2.1 and 3.1,
  pp. 1–4, <https://math.stanford.edu/~conrad/210BPage/handouts/radreal.pdf>.
-/

namespace MathlibExt.NumberTheory

open IntermediateField Polynomial Module
open scoped IntermediateField

private abbrev PowTwo (d : ℕ) := ∃ k : ℕ, d = 2 ^ k

private lemma powTwo_dvd {a b : ℕ} (h : a ∣ b) (hb : PowTwo b) : PowTwo a := by
  obtain ⟨k,rfl⟩ := hb
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  exact ⟨i,hi⟩

private noncomputable abbrev extend (E : IntermediateField ℚ ℝ) (r : ℝ) :=
  E⟮r⟯.restrictScalars ℚ

private lemma cyclReal (E : Type*) [Field E] [Algebra E ℝ] (n : ℕ) [NeZero n]
    (z : ℂ) (hz : IsPrimitiveRoot z n) (c : ℝ) (hc : (c : ℂ) = (z + z⁻¹) / 2) :
    FiniteDimensional E E⟮c⟯ ∧ IsAbelianGalois E E⟮c⟯ := by
  let S := E⟮z⟯
  let := hz.intermediateField_adjoin_isCyclotomicExtension E
  let := IsCyclotomicExtension.finite {n} E S
  let := IsCyclotomicExtension.isAbelianGalois {n} E S
  let g := Complex.ofRealAm.restrictScalars E
  have h : E⟮c⟯ ≤ S.comap g := by
    apply adjoin_simple_le_iff.mpr; change (c:ℂ) ∈ S
    rw [hc]; have h := mem_adjoin_simple_self E z
    exact S.div_mem (S.add_mem h (S.inv_mem h)) (S.natCast_mem 2)
  let f : E⟮c⟯ →ₐ[E] S := (g.comp E⟮c⟯.val).codRestrict S.toSubalgebra (fun x ↦ h x.prop)
  exact ⟨FiniteDimensional.of_injective f.toLinearMap f.injective,IsAbelianGalois.of_algHom f⟩

private lemma oddRank (E : Type*) [Field E] [Algebra E ℝ] (r : ℝ) {p : ℕ} (hp : p.Prime)
    (odd : Odd p) (a : E) (hr : r ^ p = algebraMap E ℝ a) (out : r ∉ Set.range (algebraMap E ℝ)) :
    finrank E E⟮r⟯=p := by
  have m : (X^p-C a : E[X]).Monic := monic_X_pow_sub_C a hp.ne_zero
  have zero : aeval r (X^p-C a : E[X])=0 := by simp [hr]
  have irr := irreducible_X_pow_sub_C_of_prime hp (a := a) (by
    intro b hb; apply out; use b; apply odd.pow_injective
    change (algebraMap E ℝ b)^p=r^p
    rw [← map_pow,hb,hr])
  rw [adjoin.finrank (⟨_,m,zero⟩ : IsIntegral E r),← minpoly.eq_of_irreducible_of_monic irr zero m,
    natDegree_X_pow_sub_C]

private lemma descendPrime (E : IntermediateField ℚ ℝ) (r c : ℝ) {p : ℕ} (hp : p.Prime)
    (hr : r ^ p ∈ E) (hc : FiniteDimensional E E⟮c⟯) (gal : IsAbelianGalois E E⟮c⟯)
    (after : PowTwo (finrank E⟮r⟯ E⟮r⟯⟮c⟯)) : PowTwo (finrank E E⟮c⟯) := by
  let S := E⟮c⟯; let R := E⟮r⟯
  let a : E := ⟨r^p,hr⟩
  have intR : IsIntegral E r := ⟨X^p-C a,monic_X_pow_sub_C _ hp.ne_zero,by
    change aeval r (X^p-C a : E[X])=0; simp [a]⟩
  let := adjoin.finiteDimensional intR
  let := adjoin.finiteDimensional (intR.tower_top (A := S))
  have intC : IsIntegral E c := by
    exact (IsIntegral.of_finite E (AdjoinSimple.gen E c)).map E⟮c⟯.val
  let := adjoin.finiteDimensional (intC.tower_top (A := R))
  have product : finrank E S * finrank S S⟮r⟯=finrank E R * finrank R R⟮c⟯ := by
    rw [finrank_mul_finrank E S S⟮r⟯,finrank_mul_finrank E R R⟮c⟯]
    exact (equivOfEq (adjoin_simple_comm E c r)).toLinearEquiv.finrank_eq
  have pos : 0<finrank S S⟮r⟯ := finrank_pos
  have DVD : finrank E S ∣ finrank E R * finrank R R⟮c⟯ := ⟨_,product.symm⟩
  by_cases inside : r∈E
  · have eq : R=⊥ := adjoin_simple_eq_bot_iff.mpr ⟨⟨r,inside⟩,rfl⟩
    have one : finrank E R=1 := finrank_eq_one_iff.mpr eq
    rw [one,one_mul] at DVD; exact powTwo_dvd DVD after
  rcases hp.eq_two_or_odd with e|odd
  · subst p
    have le : finrank E R ≤ 2 := by
      rw [adjoin.finrank intR]
      have zero : aeval r (X^2-C a : E[X])=0 := by simp [a]
      exact (natDegree_le_of_dvd (minpoly.dvd E r zero)
        (monic_X_pow_sub_C a two_ne_zero).ne_zero).trans (by simp)
    have gt : 0<finrank E R := finrank_pos
    have Rtwo : finrank E R = 1 ∨ finrank E R = 2 := by omega
    obtain ⟨k,hk⟩ := after; apply powTwo_dvd DVD
    rcases Rtwo with h|h
    · exact ⟨k,by rw [h,one_mul]; exact hk⟩
    · exact ⟨k+1,by rw [h,pow_succ',← hk]⟩
  · have odd : Odd p := Nat.odd_iff.mpr odd
    have out : r ∉ Set.range (algebraMap E ℝ) := by rintro ⟨b,rfl⟩; exact inside b.prop
    have outS : r ∉ Set.range (algebraMap S ℝ) := by
      rintro ⟨b,hb⟩
      have root : b^p=algebraMap E S a := Subtype.ext (by exact congrArg (·^p) hb)
      have fixed (σ : S ≃ₐ[E] S) : σ b=b := by
        apply Subtype.ext; apply odd.pow_injective
        change ((σ b)^p : S).val = (b^p).val; rw [← map_pow,root,σ.commutes]
      obtain ⟨d,hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed b).mpr fixed
      exact out ⟨d,(congrArg Subtype.val hd).trans hb⟩
    have dr := oddRank E r hp odd a rfl out
    have ds := oddRank S r hp odd (algebraMap E S a) rfl outS
    change finrank E R=p at dr; rw [dr,ds,mul_comm p] at product
    exact (Nat.eq_of_mul_eq_mul_right hp.pos product) ▸ after

private lemma descend (c : ℝ) (data : ∀ E : IntermediateField ℚ ℝ,
    FiniteDimensional E E⟮c⟯ ∧ IsAbelianGalois E E⟮c⟯) (n : ℕ) :
    ∀ (E : IntermediateField ℚ ℝ) (r : ℝ), 0<n → r^n∈E →
    PowTwo (finrank (extend E r) (extend E r)⟮c⟯) → PowTwo (finrank E E⟮c⟯) := by
  induction n using Nat.recOnMul with
  | zero => intros; omega
  | one =>
    intro E r _ h g; rw [pow_one] at h
    have eq : extend E r=E := by rw [extend,restrictScalars_adjoin_eq_sup,
      sup_eq_left.mpr (adjoin_simple_le_iff.mpr h)]
    rwa [eq] at g
  | prime p hp => exact fun E r _ hr h ↦ descendPrime E r c hp hr (data E).1 (data E).2 h
  | mul a b ha hb =>
    intro E r hn hr h
    rw [pow_mul] at hr
    apply hb E (r^a) (Nat.pos_of_mul_pos_left hn) hr
    apply ha (extend E (r^a)) r (Nat.pos_of_mul_pos_right hn) (mem_adjoin_simple_self E (r^a))
    have eq : extend (extend E (r^a)) r=extend E r := by
      simp only [extend,restrictScalars_adjoin_eq_sup,sup_assoc]
      congr 1; apply sup_eq_right.mpr; apply adjoin_simple_le_iff.mpr
      exact (ℚ⟮r⟯).pow_mem (mem_adjoin_simple_self ℚ r) a
    rwa [eq]

/-- **A cyclotomic cosine of non-power-of-two degree belongs to no real radical tower.**
For $n>2$ with $\varphi(n)/2$ not a power of two, $\cos(2\pi/n)$ cannot be obtained by
successively adjoining real roots of arbitrary positive integer degrees to the rationals.
The tower itself is not assumed normal or restricted to square-root adjunctions.

Source: Brian Conrad, Math 210B, *Radical towers and roots of unity*, Theorem 3.1, p. 4,
using Theorem 2.1, pp. 1–3, <https://math.stanford.edu/~conrad/210BPage/handouts/radreal.pdf>. -/
public theorem cosine_real_radical_obstruction (n : ℕ) (hn : 2 < n)
    (bad : ¬ ∃ k : ℕ, n.totient / 2 = 2 ^ k) (T : IntermediateField ℚ ℝ)
    (tower : Relation.ReflTransGen (fun E F : IntermediateField ℚ ℝ ↦
      ∃ (r : ℝ) (m : ℕ), 0 < m ∧ r ^ m ∈ E ∧ F = E⟮r⟯.restrictScalars ℚ) ⊥ T) :
    Real.cos (2 * Real.pi / n) ∉ T := by
  classical
  let : NeZero n := ⟨by omega⟩
  let θ := 2 * Real.pi / n; let c := Real.cos θ; let z := Complex.exp ((θ:ℂ)*Complex.I)
  have hz : IsPrimitiveRoot z n := by
    convert Complex.isPrimitiveRoot_exp n (NeZero.ne n) using 1; dsimp [z,θ]; push_cast; ring_nf
  have hc : (c:ℂ)=(z+z⁻¹)/2 := by
    rw [show (c:ℂ)=Complex.cos (θ:ℂ) from Complex.ofReal_cos θ,Complex.cos]; dsimp [z]
    rw [neg_mul,Complex.exp_neg]
  intro h
  have step : PowTwo (finrank T T⟮c⟯) := by
    refine ⟨0,?_⟩
    have mem : c ∈ Set.range (algebraMap T ℝ) := ⟨⟨c,h⟩,rfl⟩
    rw [adjoin_simple_eq_bot_iff.mpr mem,IntermediateField.finrank_bot]; rfl
  let B := (⊥ : IntermediateField ℚ ℝ)
  have start : PowTwo (finrank B B⟮c⟯) := by
    clear h
    induction tower with
    | refl => exact step
    | tail _ one ih =>
      obtain ⟨r,m,hm,hr,rfl⟩ := one
      exact ih (descend c (fun F ↦ cyclReal F n z hz c hc) m _ r hm hr step)
  let A := B⟮c⟯
  let := (cyclReal B n z hz c hc).1
  let := hz.intermediateField_adjoin_isCyclotomicExtension A
  let V := A⟮z⟯; let := IsCyclotomicExtension.finite {n} A V
  have m2 : finrank A V ≤ 2 := by
    let a : A := AdjoinSimple.gen B c
    let P : A[X] := X^2-C (2*a)*X+1
    have mon : P.Monic := by dsimp [P]; monicity!
    have root : aeval z P=0 := by
      have hnz := hz.ne_zero (NeZero.ne n)
      change aeval z (X^2-C (2*a)*X+1 : A[X])=0
      simp only [map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,map_ofNat,map_one]
      change z^2-(2*(c:ℂ))*z+1=0; rw [hc]; field_simp; ring
    rw [adjoin.finrank (⟨P,mon,root⟩ : IsIntegral A z)]
    exact (natDegree_le_of_dvd (minpoly.dvd _ _ root) mon.ne_zero).trans
      (by dsimp [P]; compute_degree!)
  have mp : 0<finrank A V := finrank_pos
  have dA : finrank ℚ A=finrank B A := by
    rw [← finrank_mul_finrank ℚ B A,show finrank ℚ B=1 from IntermediateField.finrank_bot,one_mul]
  have dV : PowTwo (finrank ℚ V) := by
    rw [← finrank_mul_finrank ℚ A V,dA]; obtain ⟨s,hs⟩ := start
    rcases (show finrank A V=1 ∨ finrank A V=2 by omega) with h|h
    · exact ⟨s,by rw [h,mul_one]; exact hs⟩
    · exact ⟨s+1,by rw [h,pow_succ,← hs]⟩
  let w : V := AdjoinSimple.gen A z
  have hw : IsPrimitiveRoot w n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  have div := minpoly.degree_dvd (hw.isIntegral (NeZero.pos n) |>.tower_top (A := ℚ))
  rw [← hw.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (NeZero.pos n)),
    natDegree_cyclotomic] at div
  exact bad (powTwo_dvd ((Nat.div_dvd_of_dvd (Nat.totient_even hn).two_dvd).trans div) dV)

end MathlibExt.NumberTheory
