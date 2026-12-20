/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Counting the lifts of one modular root

## References

* K. Conrad, *Hensel's lemma*, §2, equations (2.3) and (2.4).
-/

namespace Polynomial
open Finset

/-- **One-step Hensel root count.** Let $p$ be prime, $e\ge1$, and $p^e\mid f(a)$ for an
integer polynomial $f$. Among the $p$ lifts $a+p^e t$ modulo $p^{e+1}$, exactly one is a
root when $p\nmid f'(a)$. When $p\mid f'(a)$, all $p$ are roots if $p^{e+1}\mid f(a)$ and
none are roots otherwise.

Source: K. Conrad, [*Hensel's lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf), §2, (2.3)–(2.4), p. 2. The two singular counts are derived here by setting the linear coefficient in (2.4) to zero. -/
public theorem card_hensel_lift_digits {p : ℕ} [Fact p.Prime] (f : ℤ[X]) (a : ℤ) {e : ℕ}
    (he : 0 < e) (ha : (p : ℤ) ^ e ∣ f.eval a) :
    (univ.filter fun t : ZMod p => (p : ℤ)^(e+1) ∣ f.eval (a + (p : ℤ) ^ e * t.val)).card =
      if (p : ℤ) ∣ f.derivative.eval a then (if (p : ℤ)^(e+1) ∣ f.eval a then p else 0) else 1 := by
  obtain ⟨q, hq⟩ := ha
  let M := (p : ℤ) ^ e
  have hM : M ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hMd : (p : ℤ) ∣ M := dvd_pow_self _ he.ne'
  have hMq : (M : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd M p).mpr hMd
  have hiff (t : ZMod p) : (p : ℤ)^(e+1) ∣ f.eval (a+M*t.val) ↔
      (q : ZMod p) + ((f.derivative.eval a : ℤ) : ZMod p)*t = 0 := by
    obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a (M*t.val)
    rw [← hc, hq, show (p : ℤ)^(e+1) = M*p from pow_succ ..]
    change M * p ∣ c*(M*t.val)^2 + f.derivative.eval a*(M*t.val) + M*q ↔ _
    rw [show c*(M*t.val)^2 + f.derivative.eval a*(M*t.val) + M*q =
      M*(c*M*(t.val:ℤ)^2 + f.derivative.eval a*t.val + q) by ring, mul_dvd_mul_iff_left hM]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hMq, add_comm]
  have hsing : (p : ℤ)^(e+1) ∣ f.eval a ↔ (q : ZMod p) = 0 := by
    rw [hq, pow_succ, mul_dvd_mul_iff_left hM, ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (univ.filter (fun t : ZMod p => (p : ℤ)^(e+1) ∣ f.eval (a+M*t.val))).card = _
  simp only [hiff, hsing, ← ZMod.intCast_zmod_eq_zero_iff_dvd (f.derivative.eval a)]
  by_cases hd : ((f.derivative.eval a : ℤ) : ZMod p) = 0
  · by_cases hq' : (q : ZMod p) = 0 <;> simp [hd, hq', ZMod.card]
  · rw [ite_eq_right hd]
    have heq : (univ.filter fun t : ZMod p => ↑q + ((f.derivative.eval a : ℤ) : ZMod p)*t = 0) =
        {-(q : ZMod p)/((f.derivative.eval a : ℤ) : ZMod p)} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [eq_div_iff hd]; constructor <;> intro h <;> linear_combination h
    rw [heq, card_singleton]

end Polynomial
