/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

/-!
# Weighted sums of the middle binomial coefficients in a prime field

## References

* Z.-W. Sun, [*Binomial coefficients, Catalan numbers and Lucas quotients*](https://arxiv.org/abs/0909.5648v12),
  §1, (1.1) and (1.3), pp. 2–3.
-/

namespace MetaMathlibExt

open Finset

private lemma coefficient (p : ℕ) (hp : p.Prime) (ho : Odd p) (k : ℕ) (hk : k ≤ p / 2) :
    (k.centralBinom : ZMod p) = (-4 : ZMod p)^k * (p/2).choose k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hm : 2 * (p/2 : ℕ) + 1 = p := by have := Nat.odd_iff.mp ho; omega
  have hz : 2 * ((p/2 : ℕ) : ZMod p) + 1 = 0 := by
    simpa using (congrArg (Nat.cast : ℕ → ZMod p) hm).trans (ZMod.natCast_self p)
  induction k with
  | zero => simp
  | succ k ih =>
    have hkp : k+1 < p := by omega
    have hne : ((k+1 : ℕ) : ZMod p) ≠ 0 := fun h ↦
      Nat.not_dvd_of_pos_of_lt (by omega) hkp ((ZMod.natCast_eq_zero_iff ..).mp h)
    apply mul_left_cancel₀ hne
    have hB := congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ k)
    have hc := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq (p/2) k)
    push_cast [Nat.cast_sub (by omega : k ≤ p/2)] at hc
    push_cast at hB ⊢
    rw [hB, ih (by omega),pow_succ]
    linear_combination 4 * (-4 : ZMod p)^k * hc +
      2 * (-4 : ZMod p)^k * ((p/2).choose k : ZMod p) * hz

/-- **Weighted central binomial sum modulo a prime.** For an odd prime $p$ and any residue
$x$ modulo $p$, the sum of $\binom{2k}{k}x^k$ for $0\le k<p$ is $(1-4x)^{(p-1)/2}$.

Source: Z.-W. Sun, [*Binomial coefficients, Catalan numbers and Lucas quotients*](https://arxiv.org/abs/0909.5648v12),
§1, Theorem 1.1, (1.3), p. 3; the equivalent mod-$p$ expression in the weight $x$ is derived here,
including the zero weight. -/
public theorem weighted_central_binom_mod_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) (x : ZMod p) :
    (∑ k ∈ range p, (k.centralBinom : ZMod p) * x^k) = (1-4*x)^(p/2) := by
  have hp₂ := hp.two_le
  have hlo : range (p/2+1) ⊆ range p := range_mono (by omega)
  rw [← sum_subset hlo (by
    intro k hk hsmall
    have h₁ := mem_range.mp hk
    have h₂ : p/2 < k := by simp only [mem_range] at hsmall; omega
    have hd : p ∣ k.centralBinom := hp.dvd_choose h₁ (by omega : 2*k-k<p) (by omega)
    rw [(ZMod.natCast_eq_zero_iff ..).mpr hd,zero_mul])]
  rw [show 1-4*x = (-4)*x+1 by ring,add_pow]
  apply sum_congr rfl; intro k hk
  rw [coefficient p hp ho k (by have := mem_range.mp hk; omega),mul_pow,one_pow,mul_one]; ring

/-- **Unweighted sum of a prime block of central binomial coefficients.** For an odd prime $p$,
$\sum_{k=0}^{p-1}\binom{2k}{k}$ is congruent to the Legendre symbol $(-3/p)$ modulo $p$.

Source: Z.-W. Sun, [*Binomial coefficients, Catalan numbers and Lucas
quotients*](https://arxiv.org/abs/0909.5648v12), §1, pp. 2–3, (1.1) and (1.3); the mod-$p$ character
form $(-3/p)$ is derived here by taking unit weight (and $(p/3)=(-3/p)$ by reciprocity). -/
public theorem sum_central_binom_prime_block {p : ℕ} [Fact p.Prime] (ho : Odd p) :
    (∑ k ∈ range p, (k.centralBinom : ZMod p)) = (legendreSym p (-3) : ZMod p) := by
  rw [legendreSym.eq_pow]
  simpa [show (1 - 4 : ZMod p) = -3 by ring] using
    weighted_central_binom_mod_prime (Fact.out : p.Prime) ho (1 : ZMod p)

end MetaMathlibExt
