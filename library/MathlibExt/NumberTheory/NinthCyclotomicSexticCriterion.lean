/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The prime root criterion for the sextic associated to the ninth cyclotomic field

## References

* Keith Conrad, *Primes of degree 1 and congruence conditions*, p. 2.
-/

open Polynomial
namespace ZMod

private lemma trace9 {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) {L : Type*} [Field L] [CharP L p]
    (a z : L) (h : a ^ 3 - 3 * a - 1 = 0) (q : z ^ 2 + a * z + 1 = 0) :
    IsPrimitiveRoot z 9 ∧ a= -(z+z⁻¹) := by
  have zn : z ≠ 0 := by rintro rfl; simp at q
  have atz : a= -(z+z⁻¹) := by field_simp; linear_combination q
  have six : z^6+z^3+1=0 := by
    calc
      _ = -((a*z)^3-3*(a*z)*z^2-z^3) := by rw [show a*z= -(z^2+1) by linear_combination q]; ring
      _ = 0 := by linear_combination -(z^3)*h
  have nine : NeZero ((9 : ℕ) : L) := ⟨fun e => hp ((Nat.prime_dvd_prime_iff_eq Fact.out
    Nat.prime_three).mp ((Fact.out : p.Prime).dvd_of_dvd_pow
      (show p ∣ 3 ^ 2 from (CharP.cast_eq_zero_iff L p 9).mp e)))⟩
  have cyc : cyclotomic 9 L = X^6+X^3+1 := by
    rw [show 9 = 3^(1+1) by norm_num, cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
    simp [Finset.sum_range_succ]; ring
  refine ⟨isRoot_cyclotomic_iff.mp ?_,atz⟩
  rw [cyc]; simpa using six

private lemma primitive_trace_fixed {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    (z : L) (hz : IsPrimitiveRoot z 9) :
    (-(z+z⁻¹))^p= -(z+z⁻¹) ↔ p%9=1 ∨ p%9=8 := by
  let fr := frobenius L p
  have H : (-(z+z⁻¹))^p = -(z^p+(z^p)⁻¹) := by
    change fr (-(z+z⁻¹))=_; rw [map_neg,map_add,map_inv₀]; rfl
  rw [H,neg_inj]; have nz := hz.ne_zero (by decide); have np := pow_ne_zero p nz
  have order : orderOf z=9 := hz.eq_orderOf.symm
  have pp (n m : ℕ) : z^n=z^m ↔ n ≡ m [MOD 9] := by
    have fi : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨9,by decide,hz.pow_eq_one⟩
    rw [fi.pow_eq_pow_iff_modEq,order]
  constructor
  · intro e
    have m : (z^p-z)*(z^p*z-1)=0 := by field_simp [nz,np] at e; linear_combination e
    rcases mul_eq_zero.mp m with m|m
    · have q := (pp p 1).mp (show z^p=z^1 by simpa using sub_eq_zero.mp m)
      exact Or.inl q
    · have d := (hz.pow_eq_one_iff_dvd (p+1)).mp (by rw [pow_succ]; exact sub_eq_zero.mp m)
      omega
  · rintro (h|h)
    · rw [show z^p=z from ((pp p 1).mpr (show p ≡ 1 [MOD 9] from h)).trans (pow_one z)]
    · have d : 9 ∣ p+1 := by omega
      have inv : z^p=z⁻¹ := eq_inv_of_mul_eq_one_left (by
        rw [←pow_succ]; exact (hz.pow_eq_one_iff_dvd (p+1)).mpr d)
      rw [inv,inv_inv,add_comm]

private lemma square_root_of_cubic {p : ℕ} [Fact p.Prime] (a : ZMod p) (h : a ^ 3 - 3 * a - 1 = 0) :
    ∃ x : ZMod p, x^6-3*x^2-1=0 := by
  let b := 2-a^2; let c := a^2-a-2
  have hb : b^3-3*b-1=0 := by dsimp [b]; linear_combination (-a^3+3*a-1)*h
  have hc : c^3-3*c-1=0 := by dsimp [c]; linear_combination (a^3-3*a^2+3)*h
  have pr : a*b*c=1 := by dsimp [b,c]; linear_combination (-a^2+a+1)*h
  have S : IsSquare a ∨ IsSquare b ∨ IsSquare c := by
    by_contra! hn; have H := congrArg (quadraticChar (ZMod p)) pr
    rw [map_mul,map_mul,(quadraticChar_neg_one_iff_not_isSquare.mpr hn.1),
      (quadraticChar_neg_one_iff_not_isSquare.mpr hn.2.1),
      (quadraticChar_neg_one_iff_not_isSquare.mpr hn.2.2),map_one] at H
    norm_num at H
  rcases S with ⟨s,hs⟩|⟨s,hs⟩|⟨s,hs⟩
  · exact ⟨s,by rw [hs] at h; linear_combination h⟩
  · exact ⟨s,by rw [hs] at hb; linear_combination hb⟩
  · exact ⟨s,by rw [hs] at hc; linear_combination hc⟩

/-- **Prime moduli admitting a root of the sextic associated to ninth roots of unity.**
The polynomial $X^6-3X^2-1$ has a root modulo a prime $p$ exactly when $p=3$ or
$p\equiv\pm1\pmod 9$. This includes the exceptional characteristic, not only a criterion
up to finitely many primes.

Source: Keith Conrad, [*Primes of degree 1 and congruence conditions*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/chebappn.pdf), worked sextic example on p. 2. The direct argument via the negative traces of primitive ninth roots and the square classes of the three cubic roots is derived here. -/
public theorem sextic_ninth_cyclotomic_prime_root_criterion (p : ℕ) [Fact p.Prime] :
    (∃ x : ZMod p, x^6-3*x^2-1=0) ↔ p=3 ∨ p%9=1 ∨ p%9=8 := by
  by_cases h3 : p=3
  · subst p
    exact ⟨fun _ => Or.inl rfl,fun _ => ⟨(1:ZMod 3),by norm_num; exact ZMod.natCast_self 3⟩⟩
  rw [or_iff_right h3]; let F := ZMod p; let L := AlgebraicClosure F
  have lift (a : L) (g : a^3-3*a-1=0) : ∃ z : L, IsPrimitiveRoot z 9 ∧ a= -(z+z⁻¹) := by
    let f : L[X] := X^2+C a*X+1
    have deg : f.degree ≠ 0 := by
      have hn : f.natDegree=2 := by dsimp [f]; compute_degree!
      intro E; have H := natDegree_le_of_degree_le (n := 0) E.le; omega
    obtain ⟨z,h⟩ := IsAlgClosed.exists_aeval_eq_zero L f deg
    exact ⟨z,trace9 h3 a z g (by simpa [f] using h)⟩
  constructor
  · rintro ⟨x,h⟩; let a := algebraMap F L (x^2)
    have g : a^3-3*a-1=0 := by
      have H := congrArg (algebraMap F L) h; dsimp [a]
      simp only [map_sub,map_pow,map_mul,map_ofNat,map_one,map_zero] at H ⊢; linear_combination H
    obtain ⟨z,hz,eq⟩ := lift a g
    apply (primitive_trace_fixed z hz).mp; rw [←eq]
    change (algebraMap F L (x^2))^p = _; rw [←map_pow,ZMod.pow_card]
  · intro condition
    let f : L[X] := X^3-C 3*X-1
    have nd : f.natDegree=3 := by dsimp [f]; compute_degree!
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_aeval_eq_zero L f (fun E => by
      have H := natDegree_le_of_degree_le (n := 0) E.le; omega)
    have g : a^3-3*a-1=0 := by simpa [f,map_ofNat] using ha
    obtain ⟨z,hz,eq⟩ := lift a g
    have fixed : a^p=a := eq ▸ (primitive_trace_fixed z hz).mpr condition
    have mem := (Subfield.mem_bot_iff_pow_eq_self (F := L) (p := p)).mpr fixed
    have range : a ∈ (algebraMap F L).fieldRange := (bot_le : (⊥ : Subfield L) ≤ _) mem
    obtain ⟨u,rfl⟩ := range
    apply square_root_of_cubic u
    apply (algebraMap F L).injective
    simpa only [map_sub,map_pow,map_mul,map_ofNat,map_one,map_zero] using g

end ZMod
