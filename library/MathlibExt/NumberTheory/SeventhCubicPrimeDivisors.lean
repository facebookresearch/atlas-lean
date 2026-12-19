/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Prime divisors of a cubic from the seventh roots of unity

If $t$ is a root of $X^3+X^2-2X-1$ modulo $p$, lift it to a root $z$ of
$Z^2-tZ+1$ in the algebraic closure. The seventh cyclotomic sum vanishes at $z$.
Frobenius permutes $z$ and its reciprocal, the two roots of the quadratic.

## References

* Keith Conrad, *Euclidean proofs of Dirichlet's theorem*, p. 1, the example for 6 modulo 7,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/dirichleteuclid.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial

/-- **Prime divisors of values of the real seventh-cyclotomic cubic.**
For an integer $n$, each prime divisor $p$ of $n^3+n^2-2n-1$ is either $7$ or congruent
to $1$ or $-1$ modulo $7$.

Source: Keith Conrad, *Euclidean proofs of Dirichlet's theorem*, p. 1, bullet for 6 modulo 7,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/dirichleteuclid.pdf>.
The blurb states the implication. The proof using Frobenius on a pair of roots is derived here. -/
public theorem seventh_cubic_prime_divisors (n : ℤ) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ n ^ 3 + n ^ 2 - 2 * n - 1) :
    p = 7 ∨ p % 7 = 1 ∨ p % 7 = 6 := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p); let t := (n:K)
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
  have F : t^3+t^2-2*t-1=0 := by
    have H := congrArg (algebraMap (ZMod p) K) h0; push_cast at H; simpa [t,map_ofNat] using H
  let f : K[X] := X^2-C t*X+1
  have deg : f.degree = 2 := by dsimp [f]; compute_degree!
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f (by rw [deg]; decide)
  have e : z^2-t*z+1=0 := by simpa [IsRoot,f] using hz
  have nz : z≠0 := by rintro rfl; simp at e
  have H : z^6+z^5+z^4+z^3+z^2+z+1=0 := by
    linear_combination z^3*F + (z^4+(t+1)*z^3+(t^2+t)*z^2+(t+1)*z+1)*e
  have seven : z^7=1 := by linear_combination (z-1)*H
  by_cases one : z=1
  · left; rw [one] at H; norm_num at H
    have d : p ∣ 7 := (CharP.cast_eq_zero_iff K p 7).mp (by exact_mod_cast H)
    exact (Nat.dvd_prime Nat.prime_seven).mp d |>.resolve_left hp.ne_one
  right
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ord : orderOf z=7 := orderOf_eq_prime seven one
  have tp : t^p=t := by
    have h := congrArg (algebraMap (ZMod p) K) (ZMod.pow_card (n:ZMod p))
    simpa only [map_pow,map_intCast] using h
  have Ep := congrArg (frobenius K p) e
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,frobenius_def,tp] at Ep
  have split : (z^p-z)*(z^p*z-1)=0 := by linear_combination z*Ep - z^p*e
  rcases mul_eq_zero.mp split with ha|ha
  · have equal := sub_eq_zero.mp ha
    have H : z^(p-1)=1 := by
      apply mul_right_cancel₀ nz; rw [← pow_succ,Nat.sub_add_cancel hp.pos,equal,one_mul]
    have : 7 ∣ p-1 := ord ▸ orderOf_dvd_of_pow_eq_one H
    have := hp.pos; omega
  · have H : z^(p+1)=1 := by rw [pow_succ,sub_eq_zero.mp ha]
    have : 7 ∣ p+1 := ord ▸ orderOf_dvd_of_pow_eq_one H
    have := hp.pos; omega

end MathlibExt.NumberTheory
