/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Parameters of the Nisan–Wigderson derandomization

Arithmetic behind the choice of parameters in the derandomization of BPP from a hard function in
E. Every quantity is a power of two in $L = \lfloor \log_2 n \rfloor + 1$, where $n$ is the input
length: a polynomial in $n$ is at most $2^{eL}$, and the hard function is evaluated at length
$\ell = AKL + AK_0$, which makes the generator fool circuits of size polynomial in $n$ with
seed length $O(L)$.

## References

* [S. Vadhan, *Pseudorandomness* (§7.4.2, Theorem 7.19)][vadhan2012pseudorandomness]
-/

public section

namespace Cslib.Complexity.NisanWigderson.Assembly

set_option autoImplicit false

/-- **Polynomials are at most exponential in the bit length.** For every polynomial $p$ with
natural-number coefficients there is a natural number $e$ such that
$p(n) \le 2^{e (\lfloor \log_2 n \rfloor + 1)}$ for every natural number $n$. -/
theorem exists_eval_le_two_pow (p : Polynomial ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, p.eval n ≤ 2 ^ (e * (Nat.log 2 n + 1)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨e₁, h₁⟩ := hp
    obtain ⟨e₂, h₂⟩ := hq
    refine ⟨e₁ + e₂ + 1, fun n => ?_⟩
    have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    have h₁ := h₁ n
    have h₂ := h₂ n
    generalize Nat.log 2 n + 1 = L at hL h₁ h₂ ⊢
    rw [Polynomial.eval_add]
    have e₁L : e₁ * L ≤ (e₁ + e₂) * L := Nat.mul_le_mul_right L (by omega)
    have e₂L : e₂ * L ≤ (e₁ + e₂) * L := Nat.mul_le_mul_right L (by omega)
    have hsum : (e₁ + e₂ + 1) * L = (e₁ + e₂) * L + L := by ring
    calc p.eval n + q.eval n ≤ 2 ^ ((e₁ + e₂) * L) + 2 ^ ((e₁ + e₂) * L) :=
          Nat.add_le_add (h₁.trans (Nat.pow_le_pow_right (by norm_num) e₁L))
            (h₂.trans (Nat.pow_le_pow_right (by norm_num) e₂L))
      _ = 2 ^ ((e₁ + e₂) * L + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ ((e₁ + e₂ + 1) * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  | monomial k a =>
    refine ⟨a + k, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    have hn : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    generalize Nat.log 2 n + 1 = L at hL hn ⊢
    have ha : a < 2 ^ a := Nat.lt_two_pow_self (n := a)
    have hexp : a + L * k ≤ (a + k) * L := by
      have : a ≤ a * L := Nat.le_mul_of_pos_right a hL
      have h2 : (a + k) * L = a * L + L * k := by ring
      omega
    calc a * n ^ k ≤ 2 ^ a * (2 ^ L) ^ k := Nat.mul_le_mul ha.le (Nat.pow_le_pow_left hn.le k)
      _ = 2 ^ (a + L * k) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ ((a + k) * L) := Nat.pow_le_pow_right (by norm_num) hexp

/-- **Parameters of the Nisan–Wigderson derandomization.** Let $e, e', c_0, A, \ell_0$ be natural
numbers with $A > 0$. There are natural numbers $\alpha, D, K, K_0$ such that for every $L \ge 1$,
writing $\ell = AKL + AK_0$, $\ell' = A(\ell + 1)$ and $a = \alpha L$: $\ell_0 \le \ell$,
$\ell / A = KL + K_0$, $0 < a < \ell'$ and $10 \ell'^2 < a \cdot DL$; and for all natural numbers
$m \le 2^{eL}$ and $s \le 2^{e'L}$: $m^{10} \le 2^a$, $s + c_0 m (2^a + 1) \le 2^{KL + K_0}$ and
$7m \le 2^{KL + K_0}$. -/
theorem exists_nw_constants (e e' c₀ A ℓ₀ : ℕ) (hA : 0 < A) :
    ∃ α D K K₀ : ℕ, ∀ L : ℕ, 0 < L →
      ℓ₀ ≤ A * K * L + A * K₀ ∧ (A * K * L + A * K₀) / A = K * L + K₀ ∧ 0 < α * L ∧
      α * L < A * (A * K * L + A * K₀ + 1) ∧
      10 * (A * (A * K * L + A * K₀ + 1)) ^ 2 < α * L * (D * L) ∧
      ∀ m s : ℕ, m ≤ 2 ^ (e * L) → s ≤ 2 ^ (e' * L) →
        m ^ 10 ≤ 2 ^ (α * L) ∧ s + c₀ * m * (2 ^ (α * L) + 1) ≤ 2 ^ (K * L + K₀) ∧
          7 * m ≤ 2 ^ (K * L + K₀) := by
  obtain ⟨α, hα⟩ : ∃ α, α = 10 * e + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = e' + e + α + 1 := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = c₀ + 3 + ℓ₀ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = A * (A * K + A * K₀ + 1) := ⟨_, rfl⟩
  refine ⟨α, 10 * B ^ 2 + 1, K, K₀, fun L hL => ?_⟩
  have hKL : K * L = e' * L + e * L + α * L + L := by rw [hK]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : K₀ ≤ A * K₀ := Nat.le_mul_of_pos_left K₀ hA
    omega
  · rw [show A * K * L + A * K₀ = A * (K * L + K₀) by ring, Nat.mul_div_cancel_left _ hA]
  · exact Nat.mul_pos (by omega) hL
  · have h1 : K * L ≤ A * K * L := Nat.mul_le_mul_right L (Nat.le_mul_of_pos_left K hA)
    have h2 : A * K * L + A * K₀ + 1 ≤ A * (A * K * L + A * K₀ + 1) :=
      Nat.le_mul_of_pos_left _ hA
    omega
  · have hℓ' : A * (A * K * L + A * K₀ + 1) ≤ B * L := by
      have h : A * K₀ + 1 ≤ (A * K₀ + 1) * L := Nat.le_mul_of_pos_right _ hL
      calc A * (A * K * L + A * K₀ + 1) = A * (A * K * L) + A * (A * K₀ + 1) := by ring
        _ ≤ A * (A * K * L) + A * ((A * K₀ + 1) * L) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left A h) _
        _ = B * L := by rw [hB]; ring
    have hLL : 0 < L * L := Nat.mul_pos hL hL
    calc 10 * (A * (A * K * L + A * K₀ + 1)) ^ 2 ≤ 10 * (B * L) ^ 2 := by gcongr
      _ = 10 * B ^ 2 * (L * L) := by ring
      _ < 10 * B ^ 2 * (L * L) + L * L := by omega
      _ = (10 * B ^ 2 + 1) * (L * L) := by ring
      _ ≤ α * ((10 * B ^ 2 + 1) * (L * L)) := Nat.le_mul_of_pos_left _ (by omega)
      _ = α * L * ((10 * B ^ 2 + 1) * L) := by ring
  · intro m s hm hs
    refine ⟨?_, ?_, ?_⟩
    · calc m ^ 10 ≤ (2 ^ (e * L)) ^ 10 := Nat.pow_le_pow_left hm 10
        _ = 2 ^ (10 * e * L) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (α * L) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L (by omega))
    · have hc : c₀ < 2 ^ c₀ := Nat.lt_two_pow_self (n := c₀)
      have h2 : 2 ^ (α * L) + 1 ≤ 2 ^ (α * L + 1) := by
        have := Nat.one_le_two_pow (n := α * L)
        rw [pow_succ]
        omega
      obtain ⟨X, hX⟩ : ∃ X, X = e' * L + e * L + α * L + c₀ + 1 := ⟨_, rfl⟩
      have hs' : s ≤ 2 ^ X := hs.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hm' : c₀ * m * (2 ^ (α * L) + 1) ≤ 2 ^ X := by
        calc c₀ * m * (2 ^ (α * L) + 1) ≤ 2 ^ c₀ * 2 ^ (e * L) * 2 ^ (α * L + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul hc.le hm) h2
          _ = 2 ^ (c₀ + e * L + (α * L + 1)) := by ring
          _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc s + c₀ * m * (2 ^ (α * L) + 1) ≤ 2 ^ X + 2 ^ X := Nat.add_le_add hs' hm'
        _ = 2 ^ (X + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (K * L + K₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · calc 7 * m ≤ 2 ^ 3 * 2 ^ (e * L) := by
            have : 7 * m ≤ 8 * 2 ^ (e * L) := by omega
            simpa using this
        _ = 2 ^ (3 + e * L) := by rw [pow_add]
        _ ≤ 2 ^ (K * L + K₀) := Nat.pow_le_pow_right (by norm_num) (by omega)

end Cslib.Complexity.NisanWigderson.Assembly
