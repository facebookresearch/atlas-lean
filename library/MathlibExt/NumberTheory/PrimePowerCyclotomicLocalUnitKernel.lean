/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# The inverse unit residue for local cyclotomic reciprocity

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter I, Example 3.13(b).
-/

namespace Padic
open Polynomial

private lemma irr_cyc (p r : ℕ) [Fact p.Prime] : Irreducible (cyclotomic (p^(r+1)) ℚ_[p]) := by
  let n := p^(r+1)
  let P := (cyclotomic n ℤ).comp (X+1)
  let Q := P.map (Int.castRingHom ℤ_[p])
  let I : Ideal ℤ_[p] := Ideal.span {(p:ℤ_[p])}
  have hm : P.Monic := (cyclotomic.monic _ _).comp (by monicity!) (by
    rw [show (X+1 : ℤ[X])=X+C 1 by simp,natDegree_X_add_C]; decide)
  have mq : Q.Monic := hm.map _
  have E := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p r
  change P.IsEisensteinAt (Ideal.span {(p:ℤ)}) at E
  have prime : I.IsPrime := (Ideal.span_singleton_prime (NeZero.ne _)).mpr PadicInt.prime_p
  have he : Q.IsEisensteinAt I := by
    refine ⟨?_,?_,?_⟩
    · rw [mq.leadingCoeff]; exact fun h => prime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    · intro i hi; rw [hm.natDegree_map] at hi
      obtain ⟨v,h⟩ := Ideal.mem_span_singleton.mp (E.mem hi)
      apply Ideal.mem_span_singleton.mpr; refine ⟨(v:ℤ_[p]),?_⟩
      rw [coeff_map,h]; simp
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,coeff_map]
      intro h; apply E.notMem; rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      exact (PadicInt.pow_p_dvd_int_iff 2 _).mp h
  have deg : Q.natDegree≠0 := by
    rw [hm.natDegree_map,natDegree_comp,natDegree_cyclotomic,show (X+1 : ℤ[X])=X+C 1 by simp,
      natDegree_X_add_C,mul_one]
    exact (Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)).ne'
  have irr := (mq.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).mp
    (he.irreducible prime mq.isPrimitive (Nat.pos_of_ne_zero deg))
  have rr : Irreducible ((cyclotomic n ℚ_[p]).comp (X+1)) := by
    simpa only [Q,P,map_comp,map_cyclotomic,Polynomial.map_add,map_X,Polynomial.map_one] using irr
  let e := algEquivAevalXAddC (1:ℚ_[p])
  have rr' : Irreducible (e (cyclotomic n ℚ_[p])) := by
    simpa [e,algEquivAevalXAddC,aeval_def,comp] using rr
  exact (MulEquiv.irreducible_iff (f := e) (x := cyclotomic n ℚ_[p])).mp rr'

private theorem decomp (p : ℕ) [Fact p.Prime] : ∀ a : ℚ_[p]ˣ,
    ∃! c : ℤ_[p]ˣ × ℤ, (a:ℚ_[p])=(c.1.val:ℚ_[p])*(p:ℚ_[p])^c.2 := by
  classical
  let prime := (Fact.out : p.Prime)
  let P : ℚ_[p] := p
  have pn : P≠0 := Nat.cast_ne_zero.mpr prime.ne_zero
  have uv (u : ℤ_[p]ˣ) : (u.val:ℚ_[p]).valuation=0 := by
    have nu : (u.val:ℚ_[p])≠0 := PadicInt.coe_ne_zero.mpr u.ne_zero
    have h := norm_eq_zpow_neg_valuation nu
    rw [PadicInt.norm_coe,PadicInt.norm_units] at h
    exact neg_eq_zero.mp ((zpow_right_inj₀ (by exact_mod_cast prime.pos : (0:ℝ)<p)
      (by exact_mod_cast prime.ne_one)).mp (by
        simpa using h.symm : (p:ℝ)^(-(u.val:ℚ_[p]).valuation)=(p:ℝ)^(0:ℤ)))
  have value (u : ℤ_[p]ˣ) (t : ℤ) : ((u.val:ℚ_[p])*P^t).valuation=t := by
    rw [valuation_mul (PadicInt.coe_ne_zero.mpr u.ne_zero) (zpow_ne_zero _ pn),uv,valuation_zpow,
      show P.valuation=1 from valuation_p,zero_add,mul_one]
  intro a
  obtain ⟨t,u,h⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    (PadicInt.irreducible_p (p := p)) a.ne_zero
  have e : (a:ℚ_[p])=(u.val:ℚ_[p])*P^t := by simpa [Units.smul_def,Algebra.smul_def,P] using h
  refine ⟨(u,t),e,?_⟩; rintro ⟨v,m⟩ hv; change (a:ℚ_[p])=(v.val:ℚ_[p])*P^m at hv
  have he := e.symm.trans hv
  have tt := congrArg valuation he; rw [value,value] at tt; subst m
  have ee := mul_right_cancel₀ (zpow_ne_zero _ pn) he
  exact Prod.ext (Units.ext (Subtype.ext ee.symm)) rfl

private noncomputable def part (p : ℕ) [Fact p.Prime] (a : ℚ_[p]ˣ) := (decomp p a).choose

private lemma spec {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ) :
    (a:ℚ_[p])=((part p a).1.val:ℚ_[p])*(p:ℚ_[p])^(part p a).2 := (decomp p a).choose_spec.1

private lemma uniq {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (t : ℤ)
    (h : (a : ℚ_[p]) = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ t) : (u,t)=part p a :=
  (decomp p a).choose_spec.2 _ h

private noncomputable def unitHom (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ →* ℤ_[p]ˣ where
  toFun a := (part p a).1
  map_one' := congrArg Prod.fst (uniq 1 1 0 (by simp)).symm
  map_mul' a b := by
    have pn : (p:ℚ_[p])≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    apply congrArg Prod.fst (uniq (a*b) ((part p a).1*(part p b).1)
      ((part p a).2+(part p b).2) ?_).symm
    simp only [Units.val_mul,PadicInt.coe_mul,zpow_add₀ pn]; rw [spec a,spec b]; ring

private lemma unitHom_spec {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (t : ℤ)
    (h : (a : ℚ_[p]) = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ t) : unitHom p a=u :=
  congrArg Prod.fst (uniq a u t h).symm

/-- **The local prime-power cyclotomic exponent and its unit kernel.**
Every $a\in\mathbb Q_p^\times$ is $a=u p^t$ for a unique pair of $u\in\mathbb Z_p^\times$ and
$t\in\mathbb Z$. Let $n=p^{r+1}$. There is a surjective homomorphism
$\Phi:\mathbb Q_p^\times\to(\mathbb Z/n)^\times$ sending $a$ to the inverse of the reduction of
$u$ modulo $n$, and $a$ lies in its kernel exactly when $u\equiv1\pmod{p^{r+1}}$. For every
$n$-th cyclotomic extension $L$ of $\mathbb Q_p$ there is a surjective homomorphism from
$\mathbb Q_p^\times$ onto the group of $\mathbb Q_p$-automorphisms of $L$ whose value at $a$
raises each $n$-th root of unity in $L$ to the power $\Phi(a)$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03, Chapter I, Example 3.13(b), p. 44, with the inverse-unit normalization. The source shows that this map is the local Artin map; that identification is not formalized here. -/
public theorem prime_power_cyclotomic_local_unit_kernel (p r : ℕ) [Fact p.Prime] :
    let n := p^(r+1)
    let R := Units.map (PadicInt.toZModPow (p := p) (r+1)).toMonoidHom
    ∃ Φ : ℚ_[p]ˣ →* (ZMod n)ˣ, Function.Surjective Φ ∧
      (∀ a : ℚ_[p]ˣ, ∃! c : ℤ_[p]ˣ × ℤ, (a:ℚ_[p]) = (c.1.val:ℚ_[p])*(p:ℚ_[p])^c.2) ∧
      (∀ (a : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (t : ℤ), (a : ℚ_[p]) = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ t →
        Φ a = (R u)⁻¹ ∧ (a ∈ Φ.ker ↔ PadicInt.toZModPow (r+1) u.val = 1)) ∧
      ∀ (L : Type*) [Field L] [Algebra ℚ_[p] L] [IsCyclotomicExtension {n} ℚ_[p] L],
        ∃ A : ℚ_[p]ˣ →* (L ≃ₐ[ℚ_[p]] L), Function.Surjective A ∧
          ∀ a (ζ : L), ζ^n=1 → A a ζ = ζ^((Φ a).val.val) := by
  classical
  intro n R
  let Φ : ℚ_[p]ˣ →* (ZMod n)ˣ := (R.comp (unitHom p))⁻¹
  have rule (a : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (t : ℤ)
      (h : (a : ℚ_[p]) = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ t) : Φ a=(R u)⁻¹ := by
    change (R (unitHom p a))⁻¹=_; rw [unitHom_spec a u t h]
  have sur : Function.Surjective Φ := by
    intro w; let z := ((w⁻¹).val).val
    have cp := (ZMod.val_coe_unit_coprime w⁻¹).of_dvd_right (dvd_pow_self p (by omega : r+1≠0))
    have hu : IsUnit (z:ℤ_[p]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr cp.symm)
    let u := hu.unit; let a := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom u
    refine ⟨a,?_⟩; rw [rule a u 0 (by simp [a])]
    suffices e : R u=w⁻¹ by rw [e,inv_inv]
    apply Units.ext; change PadicInt.toZModPow (r+1) u.val = _
    rw [show u.val=(z:ℤ_[p]) from hu.unit_spec,map_natCast]; exact ZMod.natCast_zmod_val _
  refine ⟨Φ,sur,decomp p,?_,?_⟩
  · intro a u t h; refine ⟨rule a u t h,?_⟩; rw [MonoidHom.mem_ker,rule a u t h,inv_eq_one]
    exact Units.ext_iff.symm.symm
  · intro L fL aL cyclo; let e := IsCyclotomicExtension.autEquivPow L (irr_cyc p r)
    refine ⟨e.symm.toMonoidHom.comp Φ,e.symm.surjective.comp sur,?_⟩; intro a ζ hζ
    simpa [e] using IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L (irr_cyc p r)
      (e.symm (Φ a)) hζ

end Padic
