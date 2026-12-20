/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

/-!
# The sum and product of a square root of two and a cube root of five

Each candidate primitive element recovers both radicals. Tower divisibility by two and
three forces degree at least six and turns two explicit annihilators into minimal polynomials.

## References

* William Stein, *Algebraic Number Theory, a Computational Approach*, Example 2.3.11,
  pp. 29–30, <https://wstein.org/books/ant/ant.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial IntermediateField

private lemma notPow {k q : ℕ} (hk : 0 < k) (h : ∀ u : ℤ, u ^ k ≠ q) (x : ℚ) : x ^ k ≠ q := by
  intro H; have hi : IsIntegral ℤ x :=
    IsIntegral.of_pow hk (H ▸ isIntegral_algebraMap (x := (q:ℤ)))
  obtain ⟨u,hu⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hi
  exact h u (by exact_mod_cast (show (u:ℚ)^k=q by rw [← H]; congr 1))

private lemma sextic {s a b : ℝ} (ha : a ^ 2 = 2) (hb : b ^ 3 = 5) (f : ℚ[X]) (hm : f.Monic)
    (hd : f.natDegree = 6) (h0 : aeval s f = 0) (A : a ∈ ℚ⟮s⟯) (B : b ∈ ℚ⟮s⟯) :
    minpoly ℚ s = f := by
  let K := ℚ⟮s⟯; let u : K := ⟨a,A⟩; let v : K := ⟨b,B⟩
  have hi : IsIntegral ℚ s := ⟨f,hm,h0⟩
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  have part {k q : ℕ} (hk : k.Prime) (h : ∀ z : ℤ, z^k≠q) (x : K) (hx : x^k=q) :
      k ∣ (minpoly ℚ s).natDegree := by
    let F : ℚ[X] := X^k-C (q:ℚ)
    have ir : Irreducible F := irreducible_X_pow_sub_C_of_prime hk (notPow hk.pos h)
    have eq : minpoly ℚ x=F := (minpoly.eq_of_irreducible_of_monic ir (by simp [F,hx])
      (monic_X_pow_sub_C _ hk.ne_zero)).symm
    have H := minpoly.degree_dvd (K := ℚ) (L := K) (Algebra.IsIntegral.isIntegral (R := ℚ) x)
    rw [eq, show F.natDegree=k from natDegree_X_pow_sub_C ..] at H
    exact IntermediateField.adjoin.finrank hi ▸ H
  have d2 := part Nat.prime_two (fun z h ↦ by
    have e := congrArg (fun t : ℤ ↦ (t:ZMod 4)) h
    push_cast at e; revert e; generalize (z:ZMod 4)=t; decide +revert) u (Subtype.ext ha)
  have d3 := part Nat.prime_three (fun z h ↦ by
    have e := congrArg (fun t : ℤ ↦ (t:ZMod 9)) h
    push_cast at e; revert e; generalize (z:ZMod 9)=t; decide +revert) v (Subtype.ext hb)
  have dv := minpoly.dvd ℚ s h0
  have pos := minpoly.natDegree_pos hi
  symm; apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm dv; omega

/-- **The two mixed-radical sextic minimal polynomials.**
For real $a,b$ satisfying $a^2=2$ and $b^3=5$, the rational minimal polynomials of
$a+b$ and $ab$ are respectively $X^6-6X^4-10X^3+12X^2-60X+17$ and $X^6-200$.

Source: William Stein, *Algebraic Number Theory, a Computational Approach*, Example 2.3.11,
pp. 29–30, <https://wstein.org/books/ant/ant.pdf>. Stein computes both for the positive
radicals. The field-degree proof and allowance for either square root are derived here. -/
public theorem mixed_radical_sextics (a b : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 3 = 5) :
    minpoly ℚ (a + b) = X ^ 6 - 6 * X ^ 4 - 10 * X ^ 3 + 12 * X ^ 2 - 60 * X + 17 ∧
    minpoly ℚ (a * b) = X ^ 6 - 200 := by
  constructor
  · let s := a+b; let K := ℚ⟮s⟯
    have hs : s ∈ K := mem_adjoin_simple_self ℚ s
    have E : a=(s^3+6*s-5)/(3*s^2+2) := by
      apply (eq_div_iff (by positivity)).mpr; dsimp [s]; linear_combination (2*a+3*b)*ha - hb
    have A : a ∈ K := by
      apply (congrArg (fun x : ℝ ↦ x ∈ K) E).mpr
      exact K.div_mem
        (K.sub_mem (K.add_mem (K.pow_mem hs 3) (K.mul_mem (K.natCast_mem 6) hs)) (K.natCast_mem 5))
        (K.add_mem (K.mul_mem (K.natCast_mem 3) (K.pow_mem hs 2)) (K.natCast_mem 2))
    apply sextic ha hb _ (by monicity!) (by compute_degree!) _ A (by simpa [s] using K.sub_mem hs A)
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,aeval_X]
    change s^6-6*s^4-10*s^3+12*s^2-60*s+17=0
    have t := (eq_div_iff (show 3*s^2+2≠0 by positivity)).mp E
    linear_combination (3*s^2+2)^2*ha - (a*(3*s^2+2)+(s^3+6*s-5))*t
  · let s := a*b; let K := ℚ⟮s⟯; have hs : s∈K := mem_adjoin_simple_self ℚ s
    have E : a=s^3/10 := by dsimp [s]; rw [mul_pow,hb,show a^3=a^2*a from pow_succ ..,ha]; ring
    have A : a ∈ K :=
      (congrArg (fun x : ℝ ↦ x ∈ K) E).mpr (K.div_mem (K.pow_mem hs 3) (K.natCast_mem 10))
    have B : b ∈ K := by
      have n : a≠0 := by intro h; simp [h] at ha
      exact (show b=s/a by dsimp [s]; field_simp) ▸ K.div_mem hs A
    apply sextic ha hb _ (by monicity!) (by compute_degree!) _ A B
    simp only [map_sub,map_pow,aeval_X,map_ofNat]
    rw [mul_pow,show a^6=(a^2)^3 from pow_mul a 2 3,
      show b^6=(b^3)^2 from pow_mul b 3 2,ha,hb]; norm_num

end MathlibExt.NumberTheory
