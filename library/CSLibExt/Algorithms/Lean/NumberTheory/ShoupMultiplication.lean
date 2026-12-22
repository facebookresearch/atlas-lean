/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Int.ModEq

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shoup's modular multiplication with a precomputed quotient

Let `β` be the word base and `p` a modulus with `2 * p < β`, that is, less than half of `β`. To
multiply many word-size inputs `T < β` by one fixed residue `W` with `0 < W < p` modulo `p`, Shoup's
method precomputes the word `W' = ⌊W * β / p⌋`. The high word `Q = ⌊W' * T / β⌋` of the product
`W' * T` then estimates the quotient of `W * T` by `p` so closely that the remainder candidate
`W * T - Q * p` lies in `[0, 2 * p)`. As `2 * p < β`, it is less than `β`, so it can be computed
from the low words of `W * T` and `Q * p` alone, and one conditional subtraction of `p` turns it
into `W * T mod p`. The input `T` may be any word, not only a residue reduced modulo `p`.

The word base, the modulus, the factors and the quotients are natural numbers, and `/` and `%` on
them are division rounded down and the remainder. The remainder candidate is an integer, the bound
involving `T * p / β` is stated in `ℚ`, and the residue identities are stated in `ℤ`, where `%` is
the remainder in `[0, n)` for a positive modulus `n`.

## Main statements

* `Cslib.Algorithms.Lean.ShoupMultiplication.quotient_estimate`: for `0 < W < p`, `2 * p < β` and
  `T < β`, the remainder candidate `W * T - Q * p` is congruent to `W * T` modulo `p` and lies in
  `[0, 2 * p)`, hence in `[0, β)`, so it is recovered from the low words of `W * T` and `Q * p`,
  and one conditional subtraction of `p` gives `W * T mod p`.

## References

* David Harvey, *Faster arithmetic for number-theoretic transforms*, Journal of Symbolic
  Computation 60 (2014), 113–119 (arXiv:1205.2926v2): §2, Algorithm 2 (lines 5–7) and the proof of
  Theorem 1, and §3, first observation.
-/

set_option autoImplicit false

public section

namespace Cslib.Algorithms.Lean.ShoupMultiplication

/- For `0 < W < p` and `2 * p < β`, the precomputed word `W' = ⌊W * β / p⌋` satisfies
`0 < W' < β`. -/
private theorem precomputed_pos_and_lt {β p W W' : ℕ} (hpβ : 2 * p < β) (hW₀ : 0 < W)
    (hWp : W < p) (hW' : W' = W * β / p) : 0 < W' ∧ W' < β := by
  have hp : 0 < p := by omega
  subst hW'
  refine ⟨Nat.div_pos ?_ hp, (Nat.div_lt_iff_lt_mul hp).2 ?_⟩
  · nlinarith
  · nlinarith

/- For `0 < p` and `0 < β`, with `W' = ⌊W * β / p⌋` and `Q = ⌊W' * T / β⌋`, the two floor estimates,
combined and multiplied out over `ℕ`, give `Q * p ≤ W * T` and
`W * T * β < Q * p * β + T * p + p * β`. -/
private theorem floor_bounds {β p W W' T Q : ℕ} (hp : 0 < p) (hβ : 0 < β)
    (hW' : W' = W * β / p) (hQ : Q = W' * T / β) :
    Q * p ≤ W * T ∧ W * T * β < Q * p * β + T * p + p * β := by
  have h₁ : W' * p ≤ W * β := by rw [hW']; exact Nat.div_mul_le_self _ _
  have h₂ : W * β < p * (W' + 1) := by rw [hW']; exact Nat.lt_mul_div_succ _ hp
  have h₃ : Q * β ≤ W' * T := by rw [hQ]; exact Nat.div_mul_le_self _ _
  have h₄ : W' * T < β * (Q + 1) := by rw [hQ]; exact Nat.lt_mul_div_succ _ hβ
  constructor
  · refine Nat.le_of_mul_le_mul_right (c := β) ?_ hβ
    nlinarith [Nat.mul_le_mul_right p h₃, Nat.mul_le_mul_right T h₁]
  · nlinarith [Nat.mul_le_mul_right T h₂.le, Nat.mul_lt_mul_of_pos_right h₄ hp]

/-- **Shoup's modular multiplication by a fixed factor with a precomputed quotient.** Let $p$, $W$
and $\beta$ be natural numbers with $0 < W < p$ and $2p < \beta$, that is, $p < \beta/2$ (so $p > 1$
and $\beta \ge 2$), and put $W' = \lfloor W\beta/p \rfloor$. Let $T$ be a natural number with
$T < \beta$, not necessarily reduced modulo $p$, put $Q = \lfloor W'T/\beta \rfloor$, and let $r$ be
the integer $WT - Qp$. Then:

* $0 < W' < \beta$, and $Q < \beta$, so that $Q$ is the high word of the double-word product $W'T$;
* $r \equiv WT \pmod p$;
* $0 \le r < Tp/\beta + p < 2p < \beta$, as rational numbers;
* $r = ((WT \bmod \beta) - (Qp \bmod \beta)) \bmod \beta$, computed in the integers with the
  remainder taken in $[0, \beta)$, so that $r$ is obtained from the low words $WT \bmod \beta$ and
  $Qp \bmod \beta$ of the two products;
* one conditional subtraction of $p$ gives $WT \bmod p$: the integer that is $r - p$ if $p \le r$,
  and $r$ otherwise, equals $WT \bmod p$.

Source: D. Harvey, *Faster arithmetic for number-theoretic transforms*, J. Symbolic Comput. 60
(2014), 113–119 (arXiv:1205.2926v2): §2, Algorithm 2 (lines 5–7) and the proof of Theorem 1, and
§3, first observation. -/
theorem quotient_estimate {β p W W' T Q : ℕ} {r : ℤ} (hpβ : 2 * p < β) (hW₀ : 0 < W)
    (hWp : W < p) (hW' : W' = W * β / p) (hT : T < β) (hQ : Q = W' * T / β)
    (hr : r = W * T - Q * p) :
    0 < W' ∧ W' < β ∧ Q < β ∧ r ≡ W * T [ZMOD p] ∧
      (0 : ℚ) ≤ r ∧ (r : ℚ) < T * p / β + p ∧ (T * p / β + p : ℚ) < 2 * p ∧ (2 * p : ℚ) < β ∧
      r = (W * T % β - Q * p % β) % β ∧
      (if (p : ℤ) ≤ r then r - p else r) = W * T % p := by
  have hp : 0 < p := by omega
  have hβ : 0 < β := by omega
  obtain ⟨hW'₀, hW'β⟩ := precomputed_pos_and_lt hpβ hW₀ hWp hW'
  obtain ⟨hle, hlt⟩ := floor_bounds hp hβ hW' hQ
  have hQβ : Q < β := by
    rw [hQ, Nat.div_lt_iff_lt_mul hβ]
    exact Nat.mul_lt_mul'' hW'β hT
  have hTp : T * p < β * p := Nat.mul_lt_mul_of_pos_right hT hp
  -- The bounds over `ℤ`.
  have hle' : (Q * p : ℤ) ≤ W * T := by exact_mod_cast hle
  have hlt' : (W * T * β : ℤ) < Q * p * β + T * p + p * β := by exact_mod_cast hlt
  have hTp' : (T * p : ℤ) < β * p := by exact_mod_cast hTp
  have hpβ' : (2 * p : ℤ) < β := by exact_mod_cast hpβ
  have hr₀ : 0 ≤ r := by rw [hr]; linarith
  have hr₂ : r < 2 * p := by
    have h : r * β < 2 * p * β := by rw [hr]; nlinarith
    exact lt_of_mul_lt_mul_right h (by positivity)
  have hrβ : r < β := by linarith
  have hcong : r ≡ W * T [ZMOD p] := Int.modEq_iff_dvd.2 ⟨Q, by rw [hr]; ring⟩
  -- The bounds over `ℚ`.
  have hβq : (0 : ℚ) < β := by exact_mod_cast hβ
  have hrq : (r : ℚ) = W * T - Q * p := by rw [hr]; push_cast; ring
  have hltq : (W * T * β : ℚ) < Q * p * β + T * p + p * β := by exact_mod_cast hlt
  have hTpq : (T * p : ℚ) < β * p := by exact_mod_cast hTp
  refine ⟨hW'₀, hW'β, hQβ, hcong, by exact_mod_cast hr₀, ?_, ?_, by exact_mod_cast hpβ, ?_, ?_⟩
  · rw [div_add' _ _ _ hβq.ne', lt_div_iff₀ hβq, hrq]
    linarith
  · rw [div_add' _ _ _ hβq.ne', div_lt_iff₀ hβq]
    linarith
  · rw [← Int.sub_emod, ← hr]
    exact (Int.emod_eq_of_lt hr₀ hrβ).symm
  · -- A residue in `[0, p)` congruent to `W * T` is `W * T % p`.
    have key : ∀ x : ℤ, 0 ≤ x → x < p → x ≡ W * T [ZMOD p] → x = W * T % p :=
      fun x h₀ h₁ hx => (Int.emod_eq_of_lt h₀ h₁).symm.trans hx
    split_ifs with h
    · exact key _ (by linarith) (by linarith) (Int.modEq_iff_dvd.2 ⟨Q + 1, by rw [hr]; ring⟩)
    · exact key _ hr₀ (by linarith) hcong

end Cslib.Algorithms.Lean.ShoupMultiplication
