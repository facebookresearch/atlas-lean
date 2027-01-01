/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GobelSequence
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Lemmas

/-!
# The first non-integral term of the (2600725, 2)-Göbel sequence

To test integrality through index `N`, keep the term at index `n` modulo `N! / n!`.
Each exact division by `n + 1` consumes the same factor of the modulus. This avoids
computing even the second term in full.
-/

namespace MetaMathlibExt
namespace GobelIntegrality

/-- Starting at index `n` with residue `x` modulo `m`, check for `r` exact divisions
followed by one inexact division. -/
private def check (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, m, x => (n * x + Nat.powMod x k m) % m % (n + 1) != 0
  | r + 1, n, m, x =>
    let z := (n * x + Nat.powMod x k m) % m
    if z % (n + 1) == 0 then check k r (n + 1) (m / (n + 1)) (z / (n + 1)) else false

private theorem check_sound (k r n m x y : ℕ) (hn : 1 ≤ n)
    (hm : m * n.factorial = (n + r + 1).factorial)
    (hy : gobelSequence (k + 1) 2 n = y) (hx : x ≡ y [MOD m])
    (hc : check (k + 1) r n m x = true) :
    (¬∃ z : ℤ, gobelSequence (k + 1) 2 (n + r + 1) = z) ∧
    ∀ j, n ≤ j → j < n + r + 1 → ∃ z : ℤ, gobelSequence (k + 1) 2 j = z := by
  -- The remaining modulus contains the next divisor, even if it is composite.
  have hd : n + 1 ∣ m := by
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.factorial_pos n)
    rw [hm, ← Nat.factorial_succ]
    exact Nat.factorial_dvd_factorial (by omega)
  let u := n * y + y ^ (k + 1)
  let z := (n * x + Nat.powMod x (k + 1) m) % m
  have hz : z = u % m := by
    unfold z u
    rw [Nat.powMod_def, Nat.add_mod_mod]
    exact (hx.mul_left n).add (hx.pow _)
  have hrem : z % (n + 1) = u % (n + 1) := by rw [hz, Nat.mod_mod_of_dvd _ hd]
  have hnext : gobelSequence (k + 1) 2 (n + 1) = (u : ℚ) / ↑(n + 1 : ℕ) := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).2
    rw [mul_comm, Nat.cast_succ, gobelSequence_succ _ _ _ hn, hy, Nat.add_sub_cancel]
    unfold u
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, mul_add, mul_comm (y : ℚ), pow_succ']
  have hnow : ∃ z : ℤ, gobelSequence (k + 1) 2 n = z := ⟨y, by rw [Int.cast_natCast, hy]⟩
  match r with
  | 0 =>
    change (z % (n + 1) != 0) = true at hc
    rw [bne_iff_ne, hrem] at hc
    refine ⟨?_, fun j hj hj' => ?_⟩
    · rintro ⟨w, hw⟩
      apply hc
      apply Nat.mod_eq_zero_of_dvd
      apply (Rat.den_div_natCast_eq_one_iff u (n + 1) (Nat.succ_ne_zero n)).mp
      rw [← hnext, hw, Rat.den_intCast]
    · rwa [show j = n by omega]
  | r + 1 =>
    change (if z % (n + 1) == 0 then
      check (k + 1) r (n + 1) (m / (n + 1)) (z / (n + 1)) else false) = true at hc
    split at hc
    · rename_i hdiv
      rw [beq_iff_eq, hrem] at hdiv
      rw [← Rat.natCast_div _ _ (Nat.dvd_of_mod_eq_zero hdiv)] at hnext
      -- Dividing both the numerator and its modulus preserves the quotient residue.
      have hx' : z / (n + 1) ≡ u / (n + 1) [MOD m / (n + 1)] := by
        have h := Nat.mod_mul_left_div_self u (n + 1) (m / (n + 1))
        rw [Nat.div_mul_cancel hd] at h
        rw [hz, h]
        exact Nat.mod_modEq _ _
      rw [show n + r.succ = n + 1 + r by omega] at hm ⊢
      have hm' : m / (n + 1) * (n + 1).factorial = (n + 1 + r + 1).factorial := by
        rw [Nat.factorial_succ n, ← mul_assoc, Nat.div_mul_cancel hd, hm]
      have ih := check_sound k r (n + 1) _ _ _ (by omega) hm' hnext hx' hc
      refine ⟨ih.1, fun j hj hj' => ?_⟩
      rcases hj.eq_or_lt with rfl | h
      · exact hnow
      · exact ih.2 j h hj'
    · contradiction
termination_by structural r

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3000000 in
-- The kernel reduces 9010 modular powers with moduli starting at 9011! in one calculation.
private theorem check_9011 : check 2600725 9009 1 (Nat.factorial 9011) 2 = true := by
  decide +kernel

end GobelIntegrality

/-- **The first non-integral term of $g_{2600725,2}$ is at index $9011$.** Let $g_{k,l}$ denote
the $(k,l)$-Göbel sequence. The rational number $g_{2600725,2}(9011)$ is not an integer, while
$g_{2600725,2}(n)$ is an integer for every natural number $n$ with $1 \le n < 9011$. Writing
$N_k$ for the first index at which $g_{k,2}$ is not an integer, as in the paper, this says
$N_{2600725} = 9011$.

Source: Yuh Kobayashi and Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-Göbel
Sequences*, Journal of Integer Sequences 29 (2026), Article 26.3.8, Theorem 26. -/
public theorem gobelSequence_first_nonintegral_2600725 :
    (¬∃ z : ℤ, gobelSequence 2600725 2 9011 = z) ∧
    ∀ n, 1 ≤ n → n < 9011 → ∃ z : ℤ, gobelSequence 2600725 2 n = z := by
  exact GobelIntegrality.check_sound 2600724 9009 1 (Nat.factorial 9011) 2 2 le_rfl
    (by rw [Nat.factorial_one, Nat.mul_one]) (gobelSequence_one 2600725 2)
    (Nat.ModEq.refl 2) GobelIntegrality.check_9011

end MetaMathlibExt
