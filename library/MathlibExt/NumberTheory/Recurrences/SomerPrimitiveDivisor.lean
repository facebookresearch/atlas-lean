/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorGrowth
import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorWeights
import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorInversion

/-!
# Somer's primitive divisor theorem

Let `P,Q` be integers with `Q ≠ 0`, and let the integer sequence `u` start at zero
and one and satisfy `u(n+2) = P u(n+1) - Q u(n)`. For every complex pair `α,β` with
sum `P`, product `Q`, and `β ≠ 0`, assume no positive power of `α/β` equals one.
Then for every sufficiently large `n` there exists a prime dividing `u(n)` and no
earlier positive-index term. The proof groups prime exponents by first appearance
and applies Möbius inversion to a logarithmic growth estimate.
-/

open scoped Filter

namespace MetaMathlibExt

open Real Filter Somer

/-- **Somer's primitive divisor theorem.** Let $P$ and $Q$ be integers with $Q \ne 0$, and let
$(u_n)_{n \ge 0}$ be the integer sequence with $u_0 = 0$, $u_1 = 1$ and
$u_{n+2} = Pu_{n+1} - Qu_n$ (the Lucas sequence of the first kind). Suppose the sequence is
nondegenerate: whenever complex numbers $\alpha$ and $\beta$ satisfy $\alpha + \beta = P$,
$\alpha\beta = Q$ and $\beta \ne 0$, no power $(\alpha / \beta)^k$ with $k \ge 1$ equals
$1$. Then for all sufficiently large $n$ the term $u_n$ has a primitive prime divisor: a
prime $p$ that divides $u_n$ but divides no $u_m$ with $0 < m < n$.

Nondegeneracy also excludes the double-root case $\alpha = \beta$.

Source: Chris Smyth, *The Terms in Lucas Sequences Divisible by Their
Indices*, Journal of Integer Sequences 13 (2010), Article 10.2.4, invoking
Somer's Theorem 1, lines 632–634,
<https://cs.uwaterloo.ca/journals/JIS/VOL13/Smyth/smyth2.tex>. -/
public theorem somer_eventually_has_primitive_prime_divisor
    (P Q : ℤ) (u : ℕ → ℤ)
    (hu0 : u 0 = 0)
    (hu1 : u 1 = 1)
    (huRec : ∀ n : ℕ, u (n + 2) = P * u (n + 1) - Q * u n)
    (hQ : Q ≠ 0)
    (hNondeg : ∀ α β : ℂ, α + β = (P : ℂ) → α * β = (Q : ℂ) → β ≠ 0 →
      ∀ k : ℕ, 0 < k → (α / β) ^ k ≠ 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) ∣ u n ∧
        ∀ m : ℕ, 0 < m → m < n → ¬ (p : ℤ) ∣ u m := by
  let L : LucasSequenceParams := ⟨P, Q, hQ⟩
  have hu : u = lucasU L := by
    funext n
    induction n using Nat.twoStepInduction with
    | zero => exact hu0
    | one => exact hu1
    | more n h₀ h₁ => rw [huRec, h₀, h₁, lucasU_add_two]
  rw [hu]
  obtain ⟨g, T, W, c, hg, hgq, hcop, hc, hD, hE, hw, hlog⟩ := normalized_growth L hNondeg
  obtain ⟨F, C, hF, hsum⟩ := first_appearance_sum hg hgq hcop hD hE hw
  suffices h : ∀ᶠ n : ℕ in atTop, 0 < F n from h.mono hF
  apply eventually_pos_of_divisor_sum F (A := |C| + 6) hc
  filter_upwards [hlog, eventually_gt_atTop (0 : ℕ)] with n h₁ hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs := one_le_sqrt.mpr hn1
  have h₂ := hsum n hn
  have h₃ := log_le_sub_one_of_pos (sqrt_pos_of_pos (by positivity : (0 : ℝ) < n))
  rw [log_sqrt (by positivity)] at h₃
  have h₄ := (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) hs)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end MetaMathlibExt
