/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DividedPowerAlgebra.DigitFactors.Words
public import Mathlib.RingTheory.DividedPowerAlgebra.Init
import Mathlib.Tactic

/-!
# The prime-power generators in the rank-one divided power algebra
-/

@[expose] public noncomputable section
open Nat DividedPowerAlgebra Finset
namespace DividedPowerDigits
variable (p : ℕ) [Fact p.Prime]
abbrev D := DividedPowerAlgebra (F p) (F p)
abbrev c (n : ℕ) : D p := dp (F p) n 1
abbrev gen (i : ℕ) : D p := c p (p ^ i)

private lemma scaledChoose (a b i : ℕ) :
    ((p ^ i * a).choose (p ^ i * b) : D p) = (a.choose b : D p) := by
  have e := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (a := a) (b := b) (k := i))
  simpa using congrArg (algebraMap (F p) (D p)) e

private lemma lowChoose {r : ℕ} (hr : r < p) (q : ℕ) : ((r + p * q).choose r : D p) = 1 := by
  have e := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := r + p*q) (k := r) (p := p))
  have hc : ((r+p*q).choose r : F p) = 1 := by
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr] using e
  simpa using congrArg (algebraMap (F p) (D p)) hc

/-- **Powers of a prime-power divided generator carry a factorial coefficient.** In the
rank-one divided power algebra over the prime field, raising the divided power of index
$p^i$ to the $d$th power gives $d!$ times the divided power of index $p^i d$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.5 and Lemma 3C.6, printed pp. 286–287. The
single-digit factorial formula for every exponent is derived here. -/
theorem gen_pow (i d : ℕ) : gen p i ^ d = (d.factorial : D p) * c p (p ^ i * d) := by
  induction d with
  | zero => simp [c, dp_zero]
  | succ d ih =>
    rw [pow_succ, ih, mul_assoc, c, gen, c, dp_mul, nsmul_eq_mul]
    have he : p ^ i * d + p ^ i = p ^ i * (d + 1) := (Nat.mul_succ ..).symm
    rw [he, scaledChoose p (d+1) d i, Nat.choose_succ_self_right, Nat.factorial_succ]
    push_cast; ring

lemma gen_nil (i : ℕ) : gen p i ^ p = 0 := by
  rw [gen_pow]; have h : (p.factorial : F p) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr ((Fact.out : p.Prime).dvd_factorial.mpr le_rfl)
  have e := congrArg (algebraMap (F p) (D p)) h; simpa using congrArg (· * c p (p^i*p)) e

private lemma term_gen {r : ℕ} (hr : r < p) (i : ℕ) : digitTerm p (gen p i) r =
    c p (p ^ i * r) := by
  rw [digitTerm, gen_pow, ← mul_assoc]
  have h := congrArg (algebraMap (F p) (D p)) (inv_mul_cancel₀ (fac_ne p hr))
  simp only [map_one, map_mul, map_natCast] at h; rw [h, one_mul]

/-- **Each divided power is the factorial-normalized word in the prime-power generators.**
Write the index $n$ in base $p$. Its divided power is the product of the prime-power generators
raised to those digits, divided by the factorial of each digit. With the generators starting
at position $i$, the same monomial has index $p^i n$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.5, printed pp. 286–287. The normalized coefficient
and the shifted-index formula are derived here. -/
theorem word_gen (i n : ℕ) : word p (gen p) i n = c p (p ^ i * n) := by
  by_cases hn : n = 0
  · subst n; simp [word_zero, c, dp_zero]
  rw [word_step, term_gen p (Nat.mod_lt _ (Fact.out : p.Prime).pos), word_gen (i+1) (n/p)]
  rw [c, c, dp_mul, nsmul_eq_mul]
  have he : p^i * (n%p) + p^(i+1) * (n/p) = p^i * n := by
    rw [pow_succ, mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
  rw [he, scaledChoose]
  have q := lowChoose p (Nat.mod_lt n (Fact.out : p.Prime).pos) (n / p)
  rw [Nat.mod_add_div] at q
  rw [q, one_mul]
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Fact.out : p.Prime).one_lt

variable {A : Type*} [CommRing A] [Algebra (F p) A]

private def scaled (z : ℕ → A) (j : ℕ × F p) := j.2 ^ j.1 • word p z 0 j.1

private lemma scaled_mul (z : ℕ → A) (hz : ∀ i, z i ^ p = 0) (n m : ℕ) (a b : F p) :
    scaled p z (n,a) * scaled p z (m,b) = (n+m).choose n • ((a^n * b^m) • word p z 0 (n+m)) := by
  change (_ • _) * (_ • _) = _
  rw [smul_mul_smul_comm, word_mul p z hz, nsmul_eq_mul]
  simp only [Algebra.smul_def]; ring


private lemma scaled_add (z : ℕ → A) (hz : ∀ i, z i ^ p = 0) (n : ℕ) (u v : F p) :
    scaled p z (n,u+v) = ∑ j ∈ antidiagonal n, scaled p z (j.1,u) * scaled p z (j.2,v) := by
  change (u+v)^n • _ = _
  rw [(Commute.all u v).add_pow', Finset.sum_smul]; apply Finset.sum_congr rfl
  intro j hj; have h := Finset.mem_antidiagonal.mp hj
  rw [scaled_mul p z hz, h, smul_assoc]

@[no_expose] def extend (z : ℕ → A) (hz : ∀ i, z i ^ p = 0) : D p →ₐ[F p] A :=
  DividedPowerAlgebra.lift' (f := scaled p z)
    (fun _ => by simp [scaled, word_zero])
    (fun n a r => by simp [scaled, smul_eq_mul, mul_pow, mul_smul])
    (fun n m a => by rw [scaled_mul p z hz]; simp [scaled, pow_add]) (scaled_add p z hz)

lemma extend_c (z : ℕ → A) (hz) (n : ℕ) : extend p z hz (c p n) = word p z 0 n := by
  unfold extend c; erw [lift'_apply_dp]; simp [scaled]

end DividedPowerDigits
