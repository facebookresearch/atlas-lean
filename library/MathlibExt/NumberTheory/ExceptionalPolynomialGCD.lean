/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# A polynomial gcd with two exceptional characteristics

A Bézout relation with integer constant 155 forces the gcd to be one away from five and
thirty-one. At the two exceptional characteristics the common factor is linear.

## References

* Keith Conrad, *Analogies with polynomials*, Example 2.1, (2.2), Example 5.1 and Remark 5.2,
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/analogypoly.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial

private noncomputable abbrev f {K : Type*} [CommRing K] : K[X] := X^4+X^3+X^2+X+1
private noncomputable abbrev g {K : Type*} [CommRing K] : K[X] := X^3-2*X-4
private lemma comb {K : Type*} [Field K] {d : K[X]} (hf : d ∣ f) (hg : d ∣ g)
    (u v : K[X]) : d ∣ u*f+v*g := dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)

private lemma val5 : (f : (ZMod 5)[X]).eval 1=0 ∧ (g : (ZMod 5)[X]).eval 1=0 := by
  constructor
  · simp only [f,eval_add,eval_pow,eval_X,eval_one]; decide
  · simp only [g,eval_sub,eval_pow,eval_X,eval_mul,eval_ofNat]; decide
private lemma val31 : (f : (ZMod 31)[X]).eval 2=0 ∧ (g : (ZMod 31)[X]).eval 2=0 := by
  constructor
  · simp only [f,eval_add,eval_pow,eval_X,eval_one]; decide
  · simp only [g,eval_sub,eval_pow,eval_X,eval_mul,eval_ofNat]; decide

/-- **The two exceptional primes in a quartic–cubic gcd.**
Let $p$ be a prime and take the monic gcd of $T^4+T^3+T^2+T+1$ and $T^3-2T-4$ over
$\mathbb F_p$. It is $T-1$ when $p=5$, $T-2$ when $p=31$, and $1$ otherwise.

Source: Keith Conrad, *Analogies with polynomials*, Example 2.1, equation (2.2), p. 3;
Example 5.1, Table 1 and Remark 5.2, pp. 6–7; Example 5.3, p. 8 (not read; unverified),
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/analogypoly.pdf>. The Bézout certificate
for $p=5$ is Example 5.3; the one for $p=31$ is derived here. -/
public theorem exceptional_polynomial_gcd (p : ℕ) [Fact p.Prime] :
    let f := (X^4+X^3+X^2+X+1 : (ZMod p)[X])
    let g := (X^3-2*X-4 : (ZMod p)[X])
    let d : (ZMod p)[X] := if p=5 then X-1 else if p=31 then X-2 else 1
    d.Monic ∧ d ∣ f ∧ d ∣ g ∧ ∀ t, t ∣ f → t ∣ g → t ∣ d := by
  dsimp only; split_ifs with h5 h31
  · subst p; have hz : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
    have h : ((2+2*X)*f+(2+X+3*X^2)*g : (ZMod 5)[X]) = X-1 := by
      dsimp [f,g]; linear_combination (-1-X-2*X^2+X^4+X^5)*hz
    change (X-C (1:ZMod 5)).Monic ∧ X-C (1:ZMod 5) ∣ f ∧ X-C (1:ZMod 5) ∣ g ∧ _
    refine ⟨monic_X_sub_C _,dvd_iff_isRoot.mpr ?_,dvd_iff_isRoot.mpr ?_,?_⟩
    · exact val5.1
    · exact val5.2
    · intro t hf hg; rw [← h]; exact comb hf hg _ _
  · subst p; have hz : (31 : (ZMod 31)[X]) = 0 := CharP.cast_eq_zero _ 31
    have h : ((14+25*X)*f+(4+23*X+6*X^2)*g : (ZMod 31)[X]) = X-2 := by
      dsimp [f,g]; linear_combination (-2*X-X^2+X^3+2*X^4+X^5)*hz
    have hC : C (2:ZMod 31) = 2 := map_ofNat C 2
    rw [← hC]; refine ⟨monic_X_sub_C _,dvd_iff_isRoot.mpr ?_,dvd_iff_isRoot.mpr ?_,?_⟩
    · exact val31.1
    · exact val31.2
    · intro t hf hg; rw [hC,← h]; exact comb hf hg _ _
  · have hp : p.Prime := Fact.out
    have hn : (155:ZMod p) ≠ 0 := by
      change (↑(155:ℕ):ZMod p) ≠ 0; rw [Ne,ZMod.natCast_eq_zero_iff]
      rw [show (155:ℕ)=5*31 by decide,hp.dvd_mul,Nat.dvd_prime (by decide : Nat.Prime 5),
        Nat.dvd_prime (by decide : Nat.Prime 31)]; have := hp.ne_one; tauto
    have h : ((16*X^2+X-61)*f+(-16*X^3-17*X^2+12*X-54)*g : (ZMod p)[X]) = 155 := by
      dsimp [f,g]; ring
    refine ⟨monic_one,one_dvd _,one_dvd _,?_⟩
    intro t hf hg
    have hd := comb hf hg (16*X^2+X-61) (-16*X^3-17*X^2+12*X-54)
    rw [h,← map_ofNat C 155] at hd
    exact hd.trans (isUnit_iff_dvd_one.mp (hn.isUnit.map C))

end MathlibExt.NumberTheory
