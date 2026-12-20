/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Salié's sum at a prime modulus

Detect the square-root condition by additive orthogonality. Completing a square in the
remaining variable leaves a quadratic Gauss sum, whose square determines the normalization.

## References

* N. Elkies, Harvard Math 229, *An application of Kloosterman sums*, Exercise 6, pp. 3–4,
  <https://people.math.harvard.edu/~elkies/M229.19/kloos.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset

variable {p : ℕ} [Fact p.Prime]

private noncomputable abbrev leg (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private lemma pure_quad (hp : p ≠ 2) (e : AddChar (ZMod p) ℂ) (he : e ≠ 1)
    (k : ZMod p) (hk : k ≠ 0) : ∑ v, e (k * v^2) = leg p k * gaussSum (leg p) e := by
  classical
  have hch : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hq : (leg p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  have hshift := gaussSum_mulShift_eq (leg p) e (Units.mk0 k hk)
  rw [hq.inv,Units.val_mk0] at hshift
  rw [← hshift]
  change (∑ v : ZMod p, e (k * v^2)) = ∑ r, leg p r * e (k*r)
  have H (r : ZMod p) : ((univ.filter (fun v : ZMod p ↦ v^2=r)).card : ℂ) = leg p r + 1 := by
    have hc := quadraticChar_card_sqrts hch r
    have hset : {x : ZMod p | x^2 = r}.toFinset = univ.filter (fun v ↦ v^2 = r) := by
      ext v; simp
    rw [hset] at hc
    change _ = ((quadraticChar (ZMod p) r : ℤ) : ℂ) + 1
    exact_mod_cast hc
  have ho := AddChar.sum_mulShift k (AddChar.IsPrimitive.of_ne_one he)
  rw [ite_eq_right hk,Nat.cast_zero] at ho
  calc
    _ = ∑ r : ZMod p, ∑ v : ZMod p, if v^2=r then e (k*r) else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro v _; simp
    _ = ∑ r : ZMod p, (leg p r+1) * e (k*r) := by
      apply sum_congr rfl; intro r _; rw [← H, ← sum_filter]; simp
    _ = _ := by
      simp only [add_mul,one_mul,sum_add_distrib]
      rw [add_eq_left,show (∑ r, e (k*r)) = _ from (by simpa only [mul_comm] using ho)]

/-- **Salié's evaluation over a prime field.** Let $p$ be an odd prime, $e$ a nontrivial complex
additive character of $\mathbb F_p$, and $\chi$ the quadratic character of $\mathbb F_p$, with
$\chi(0)=0$. For $a,b\in\mathbb F_p$ with $b\ne0$, $\sum_{x\ne0}\chi(x)e(ax+b/x)$ equals
$\chi(b)G\sum_{v^2=4ab}e(v)$, where $G=\sum_t\chi(t)e(t)$ and $t$ runs over $\mathbb F_p$. In
particular an empty root set gives zero.

Source: posed as an exercise in N. Elkies, *An application of Kloosterman sums*, Exercise 6, pp.
3–4,
<https://people.math.harvard.edu/~elkies/M229.19/kloos.pdf>. The formula with this choice
of additive character and Gauss-sum normalization is derived here. -/
public theorem salie_sum_eq_root_sum (hp : p ≠ 2) (e : AddChar (ZMod p) ℂ) (he : e ≠ 1)
    (a b : ZMod p) (hb : b ≠ 0) :
    let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    ∑ x : ZMod p, χ x * e (a*x+b/x) = χ b * gaussSum χ e * ∑ v ∈ univ.filter
      (fun v : ZMod p ↦ v^2 = 4*a*b), e v := by
  classical
  let χ := leg p
  let G := gaussSum χ e
  have hch : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hch
  have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2^2 by ring]; exact pow_ne_zero _ h2
  have hs (x : ZMod p) (hx : x ≠ 0) : χ x ^ 2 = 1 := by
    change ((quadraticChar (ZMod p) x : ℤ) : ℂ)^2 = 1
    exact_mod_cast quadraticChar_sq_one hx
  have hq : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  have hnon : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
    (quadraticChar_ne_one hch)
  have hG : G^2 = χ (-1)*(p:ℂ) := by
    simpa only [G,ZMod.card] using gaussSum_sq hnon hq (AddChar.IsPrimitive.of_ne_one he)
  let roots := univ.filter (fun v : ZMod p ↦ v^2 = 4*a*b)
  let k (x : ZMod p) := -x/(4*b)
  have hcoef (x : ZMod p) : χ (k x) = χ (-1)*χ b*χ x := by
    have hb' := hs b hb; have htwo := hs 2 h2
    have hi : χ b⁻¹ = χ b := by rw [← MulChar.inv_apply',hq.inv]
    dsimp only [k]; rw [div_eq_mul_inv, mul_inv_rev, neg_eq_neg_one_mul, map_mul, map_mul,
      map_mul,hi,show (4 : ZMod p) = 2^2 by ring, ← MulChar.inv_apply', hq.inv, map_pow, htwo]; ring
  have inner (x : ZMod p) (hx : x ≠ 0) : ∑ v : ZMod p, e (v+k x*v^2) =
      e (b/x) * (χ (-1)*χ b*χ x*G) := by
    let c := -(2*b)/x
    have hk : k x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx) (mul_ne_zero h4 hb)
    have hh (v : ZMod p) : v+k x*v^2 = b/x + k x*(v+c)^2 := by
      dsimp [k,c]; field_simp; ring
    simp_rw [hh,e.map_add_eq_mul,← mul_sum]
    have hshift := Equiv.sum_comp (Equiv.addRight c) (fun v : ZMod p ↦ e (k x*v^2))
    simp only [Equiv.coe_addRight] at hshift
    rw [hshift,pure_quad hp e he _ hk]; change _ = _; rw [← hcoef]
  have ortho (v : ZMod p) : ∑ x : ZMod p, e (x*(a-v^2/(4*b))) =
      if v^2 = 4*a*b then (p:ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one he), ZMod.card, Nat.cast_ite,
      Nat.cast_zero]
    congr 1; apply propext; rw [sub_eq_zero, eq_div_iff (mul_ne_zero h4 hb)]
    constructor <;> intro h <;> linear_combination -h
  have H : (p:ℂ) * ∑ v ∈ roots, e v = χ (-1)*χ b*G * ∑ x : ZMod p, χ x * e (a*x+b/x) := by
    calc
      _ = ∑ v : ZMod p, e v * ∑ x : ZMod p, e (x*(a-v^2/(4*b))) := by
        simp_rw [ortho]; dsimp only [roots]; rw [mul_sum,sum_filter]
        apply sum_congr rfl; intro v _; split_ifs <;> ring
      _ = ∑ x : ZMod p, ∑ v : ZMod p, e (a*x) * e (v+k x*v^2) := by
        simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl
        intro v _; rw [← e.map_add_eq_mul, ← e.map_add_eq_mul]; congr 1; dsimp [k]; ring
      _ = _ := by
        rw [mul_sum]; apply sum_congr rfl; intro x _; rw [← mul_sum]
        by_cases hx : x=0
        · subst x; simp only [k,neg_zero,zero_div,zero_mul,add_zero,mul_zero,e.map_zero_eq_one,
            χ.map_zero,AddChar.sum_eq_zero_of_ne_one he,div_zero,mul_one]
        · rw [inner x hx,e.map_add_eq_mul]; ring
  change (∑ x : ZMod p, χ x * e _) = χ b*G*∑ v ∈ roots, e v
  have hprod : χ b * G * (χ (-1)*χ b*G) = p := by
    calc
      _ = χ b^2 * χ (-1)*G^2 := by ring
      _ = _ := by rw [hs b hb,hG,one_mul,← mul_assoc,← sq,hs (-1) (by simp),one_mul]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:ℂ) ≠ 0)
  linear_combination -(χ b*G)*H - (∑ x : ZMod p, χ x*e (a*x+b/x))*hprod


/-- **The Salié sum at zero inverse frequency.** Let $p$ be an odd prime, $e$ a complex additive
character of the field $\mathbb F_p$, $\chi$ the quadratic character of $\mathbb F_p$, extended by
zero, and $a$ any field element. the sum $\sum_{x}\chi(x)e(ax)$ over $x\in\mathbb F_p$ equals
$\chi(a)G$, where $G=\sum_x\chi(x)e(x)$ and $x$ ranges over the field.

Source: posed as an exercise in N. Elkies, *An application of Kloosterman sums*, Exercise 6, pp.
3–4,
<https://people.math.harvard.edu/~elkies/M229.19/kloos.pdf>. This boundary case is derived here. -/
public theorem salie_sum_zero_inverse_frequency (hp : p ≠ 2) (e : AddChar (ZMod p) ℂ)
    (a : ZMod p) :
    let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    (∑ x : ZMod p, χ x * e (a * x)) = χ a * gaussSum χ e := by
  let χ := leg p
  have hq : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  change (∑ x : ZMod p, χ x * e (a*x)) = χ a * gaussSum χ e
  by_cases ha : a = 0
  · subst a; simp only [zero_mul, e.map_zero_eq_one, mul_one, χ.map_zero]
    exact MulChar.sum_eq_zero_of_ne_one ((MulChar.ringHomComp_ne_one_iff
      (Int.cast_injective (α := ℂ))).mpr (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n])))
  · have h := gaussSum_mulShift_eq χ e (Units.mk0 a ha)
    rw [hq.inv, Units.val_mk0] at h; exact h

end MathlibExt.NumberTheory
