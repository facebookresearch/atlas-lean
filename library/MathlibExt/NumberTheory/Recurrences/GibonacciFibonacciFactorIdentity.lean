/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Fib.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.BinetClosedForm

/-!
# A two-sequence gibonacci identity with a Fibonacci factor

A gibonacci sequence is a function `G : ℤ → ℝ` with `G (j + 2) = G (j + 1) + G j` for every
integer `j`; its seeds `G 0` and `G 1` are arbitrary. Write `F_m` for the signed Fibonacci
number `Int.fib m`. For gibonacci sequences `G`, `H` and integers `r`, `s`, `k`,
`gibonacci_mul_add_neg_one_pow_eq_fib_mul` proves

`H_s G_(k+r) + (-1)^(r-1) H_(s-r) G_k = F_r (G_0 H_(k+s-1) + G_1 H_(k+s))`.

The four-index identity for the same sequences and integers `k`, `r`, `s`, `t` uses the shift `s`
and index `r + t` in this formula. Combining the forward and backward shift formulas for `H`
rewrites its sign-weighted term.

## Proof outline

* Two gibonacci sequences that agree at `0` and `1` agree everywhere, by induction upwards and
  downwards from `0`.
* Hence the addition formula `G_(m+n) = F_(n-1) G_m + F_n G_(m+1)` holds for all integers `m`,
  `n` (both sides are gibonacci sequences in `n`), and
  `(-1)^(r-1) H_(s-r) = F_r H_(s-1) - F_(r-1) H_s` holds for all integers `r`, `s` (both sides
  are gibonacci sequences in `r`).
* With `G_(k+r) = F_(r-1) G_k + F_r G_(k+1)`, the left side becomes
  `F_r (G_k H_(s-1) + G_(k+1) H_s)`. Expanding `H_(k+s-1)`, `H_(k+s)`, `G_k` and `G_(k+1)` by the
  addition formula shows that `G_0 H_(k+s-1) + G_1 H_(k+s)` is the same sum
  `G_k H_(s-1) + G_(k+1) H_s`.

The alternating binomial sum for four such sequences with arbitrary integer shifts uses a different
expansion. For a natural number `n`, after writing the shifted sequences in terms of the two
Fibonacci roots, each geometric term in the binomial sum through `4 * n + 1` is supported on one
of five bases. The binomial theorem reduces each term to `25 ^ n` times its difference between
indices `2 * n + 1` and `2 * n`. Zero sequences are also allowed, in which case both sides vanish.

The corresponding identity for `F_(j+k)^3 G_(j+r)`, with `G` a gibonacci sequence,
integer shifts `k`, `r` and `n : ℕ`, specializes the four-sequence formula to three
copies of Fibonacci with the same shift.

## References

* Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of Integer Sequences 27
  (2024), Article 24.6.2, Propositions 20 and 21 (p. 32), Proposition 31, equation (131)
  (p. 38), Proposition 32 (p. 39), and
  Propositions 35 and 36 (p. 41), https://cs.uwaterloo.ca/journals/JIS/VOL27/Adegoke/adegoke12.pdf.
* The expansion uses `binet_closed_form_second_order` from the ATLAS module
  `MathlibExt.NumberTheory.BinetClosedForm`. For the source of that formula, see Hongshen Chua,
  *A Study of Second-Order Linear Recurrence Sequences via Continuants*, Journal of Integer
  Sequences 26 (2023), Article 23.8.8, Theorem 14 (p. 6).
  https://cs.uwaterloo.ca/journals/JIS/VOL26/Chua2/chua13.pdf#page=6
-/

@[expose] public section

namespace MetaMathlibExt

namespace gibonacci_mul_add_neg_one_pow_eq_fib_mul

/-- Two sequences with the gibonacci recurrence that agree at `0` and `1` agree everywhere. -/
private theorem eq_of_eq_zero_of_eq_one {u v : ℤ → ℝ}
    (hu : ∀ j : ℤ, u (j + 2) = u (j + 1) + u j) (hv : ∀ j : ℤ, v (j + 2) = v (j + 1) + v j)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (n : ℤ) : u n = v n := by
  have key : ∀ n : ℤ, u n = v n ∧ u (n + 1) = v (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rw [show (i : ℤ) + 1 + 1 = i + 2 by ring, hu, hv, ih.1, ih.2]
    | pred i ih =>
      refine ⟨?_, by simpa using ih.1⟩
      have hu' := hu (-(i : ℤ) - 1)
      have hv' := hv (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 2 = -(i : ℤ) + 1 by ring,
        show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at hu' hv'
      linarith [ih.1, ih.2]
  exact (key n).1

/-- The recurrence `F_(n+1) = F_n + F_(n-1)`, written with the indices `n + 2 - 1` and
`n + 1 - 1` that occur when `n ↦ F_(n-1)` is shifted. -/
private theorem fib_add_two_sub_one (n : ℤ) :
    Int.fib (n + 2 - 1) = Int.fib (n + 1 - 1) + Int.fib (n - 1) := by
  have h := Int.fib_add_two (n - 1)
  rw [show n - 1 + 2 = n + 2 - 1 by ring, show n - 1 + 1 = n + 1 - 1 by ring] at h
  rw [h, add_comm]

/-- The addition formula `G_(m+n) = F_(n-1) G_m + F_n G_(m+1)` for a gibonacci sequence. -/
private theorem add_eq {G : ℤ → ℝ} (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (m n : ℤ) :
    G (m + n) = (Int.fib (n - 1) : ℝ) * G m + (Int.fib n : ℝ) * G (m + 1) := by
  refine eq_of_eq_zero_of_eq_one (u := fun n => G (m + n))
    (v := fun n => (Int.fib (n - 1) : ℝ) * G m + (Int.fib n : ℝ) * G (m + 1)) ?_ ?_ ?_ ?_ n
  · intro j
    rw [show m + (j + 2) = m + j + 2 by ring, show m + (j + 1) = m + j + 1 by ring]
    exact hG (m + j)
  · intro j
    rw [fib_add_two_sub_one, Int.fib_add_two]
    push_cast
    ring
  · simp
  · simp

/-- The negative shift `(-1)^(r-1) H_(s-r) = F_r H_(s-1) - F_(r-1) H_s` for a gibonacci
sequence. -/
private theorem neg_one_zpow_mul_sub {H : ℤ → ℝ} (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j)
    (s r : ℤ) :
    (-1 : ℝ) ^ (r - 1) * H (s - r) =
      (Int.fib r : ℝ) * H (s - 1) - (Int.fib (r - 1) : ℝ) * H s := by
  refine eq_of_eq_zero_of_eq_one (u := fun r => (-1 : ℝ) ^ (r - 1) * H (s - r))
    (v := fun r => (Int.fib r : ℝ) * H (s - 1) - (Int.fib (r - 1) : ℝ) * H s) ?_ ?_ ?_ ?_ r
  · intro j
    have hrec := hH (s - (j + 2))
    rw [show s - (j + 2) + 2 = s - j by ring, show s - (j + 2) + 1 = s - (j + 1) by ring]
      at hrec
    have e2 : (-1 : ℝ) ^ (j + 2 - 1) = (-1) ^ (j - 1) := by
      rw [show j + 2 - 1 = (j - 1) + 2 by ring, zpow_add₀ (by norm_num)]
      norm_num
    have e1 : (-1 : ℝ) ^ (j + 1 - 1) = -(-1) ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by ring, zpow_add_one₀ (by norm_num)]
      ring
    rw [e2, e1]
    linear_combination -((-1 : ℝ) ^ (j - 1)) * hrec
  · intro j
    rw [fib_add_two_sub_one, Int.fib_add_two]
    push_cast
    ring
  · simp
  · simp

end gibonacci_mul_add_neg_one_pow_eq_fib_mul

open gibonacci_mul_add_neg_one_pow_eq_fib_mul in
/-- **Addition formula for gibonacci sequences.** Let $F_m$ denote the Fibonacci numbers,
extended to all integers $m$ by $F_{-m} = (-1)^{m+1} F_m$. If $G : \mathbb{Z} \to \mathbb{R}$
satisfies $G_{j+2} = G_{j+1} + G_j$ for every integer $j$, then
$F_{k+1} G_{s+1} + F_k G_s = G_{k+s+1}$ for all integers $k$ and $s$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 20
(`jis-2024-24.6.2-prop-20`). -/
theorem fib_mul_gibonacci_add_eq_gibonacci
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (k s : ℤ) :
    (Int.fib (k + 1) : ℝ) * G (s + 1) + (Int.fib k : ℝ) * G s = G (k + s + 1) := by
  rw [add_comm (_ * _) (_ * _), ← add_comm s k, add_assoc]
  simpa using (add_eq hG s (k + 1)).symm

/-!
## Fibonacci-square denominators

For a real-valued sequence with the gibonacci recurrence at every integer index, the two
square-plus-one denominators at even indices factor by Cassini's identity. This gives the
ratio identity for all integer shifts, without a condition on the initial values.

## References

* Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of Integer Sequences
  27 (2024), Article 24.6.2, pp. 1–57, Proposition 46 (p. 47).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Adegoke/adegoke12.pdf
-/

/-- **Gibonacci identity with Fibonacci-square denominators.** Let $G : \mathbb{Z} \to \mathbb{R}$,
written $j \mapsto G_j$, satisfy $G_{j+2} = G_{j+1} + G_j$ for every integer $j$, and let $F_m$ be
the Fibonacci numbers, extended to negative indices by $F_{-m} = (-1)^{m+1} F_m$. Then for all
integers $r$ and $k$,
$$
\frac{G_{r+2}}{F_{2k}^2 + 1} - \frac{G_r}{F_{2k+2}^2 + 1} =
\frac{G_{2k+r+3} + G_{2k+r+1}}{F_{2k+1} (F_{2k+1}^2 + 1)} - \frac{G_{r+1}}{F_{2k+1}^2 + 1}.
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 46
(`jis-2024-24.6.2-prop-46`). -/
public theorem gibonacci_div_fib_sq_add_one_identity
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (r k : ℤ) :
    G (r + 2) / ((Int.fib (2 * k) : ℝ) ^ 2 + 1) - G r / ((Int.fib (2 * k + 2) : ℝ) ^ 2 + 1) =
      (G (2 * k + r + 3) + G (2 * k + r + 1)) /
          ((Int.fib (2 * k + 1) : ℝ) * ((Int.fib (2 * k + 1) : ℝ) ^ 2 + 1)) -
        G (r + 1) / ((Int.fib (2 * k + 1) : ℝ) ^ 2 + 1) := by
  let a : ℝ := Int.fib (2 * k)
  let b : ℝ := Int.fib (2 * k + 1)
  let c : ℝ := Int.fib (2 * k + 2)
  have hc : c = a + b := by
    dsimp [a, b, c]
    exact_mod_cast Int.fib_add_two (2 * k)
  have hnext : (Int.fib (2 * k + 2 + 1) : ℝ) = b + c := by
    dsimp [b, c]
    have h := Int.fib_add_two (2 * k + 1)
    rw [show 2 * k + 1 + 2 = 2 * k + 2 + 1 by omega,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h
    exact_mod_cast h
  have hb : b ≠ 0 := by
    dsimp [b]
    exact_mod_cast (Int.fib_eq_zero.not.mpr (show 2 * k + 1 ≠ 0 by omega))
  -- Cassini at an even index, which may be negative.
  have hsign : (-1 : ℤ) ^ (2 * k).natAbs = 1 := by
    simp [Int.natAbs_mul, pow_mul]
  have hCassini : Int.fib (2 * k + 1) ^ 2 - Int.fib (2 * k) * Int.fib (2 * k + 2) = 1 := by
    simpa only [one_mul, mul_one, Int.fib_one, one_pow, hsign] using
      Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (2 * k) 1
  have habc : b ^ 2 - a * c = 1 := by
    dsimp [a, b, c]
    exact_mod_cast hCassini
  have haFactor : a ^ 2 + 1 = b * (b - a) := by
    linear_combination -habc - a * hc
  have hcFactor : c ^ 2 + 1 = b * (b + c) := by
    linear_combination -habc + c * hc
  have hbFactor : b ^ 2 + 1 = (b - a) * (b + c) := by
    linear_combination -habc - b * hc
  have hFactors : (b - a) * (b + c) ≠ 0 := by
    rw [← hbFactor]
    exact ne_of_gt (by linarith only [sq_nonneg b])
  have hlo := fib_mul_gibonacci_add_eq_gibonacci G hG (2 * k) r
  have hhi := fib_mul_gibonacci_add_eq_gibonacci G hG (2 * k + 2) r
  rw [show 2 * k + 2 + r + 1 = 2 * k + r + 3 by omega, hnext] at hhi
  change b * G (r + 1) + a * G r = G (2 * k + r + 1) at hlo
  change (b + c) * G (r + 1) + c * G r = G (2 * k + r + 3) at hhi
  change G (r + 2) / (a ^ 2 + 1) - G r / (c ^ 2 + 1) =
    (G (2 * k + r + 3) + G (2 * k + r + 1)) / (b * (b ^ 2 + 1)) - G (r + 1) / (b ^ 2 + 1)
  rw [hG r, ← hhi, ← hlo, haFactor, hcFactor, hbFactor]
  field_simp [hb, (mul_ne_zero_iff.mp hFactors).1, (mul_ne_zero_iff.mp hFactors).2]
  ring

open gibonacci_mul_add_neg_one_pow_eq_fib_mul in
/-- **Two-sequence gibonacci identity with a Fibonacci factor.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$ and $j \mapsto H_j$, satisfy
$G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$, and let $F_m$ be
the Fibonacci numbers, extended to negative indices by $F_{-m} = (-1)^{m+1} F_m$. Then for all
integers $r$, $s$ and $k$,
$$
H_s G_{k+r} + (-1)^{r-1} H_{s-r} G_k = F_r (G_0 H_{k+s-1} + G_1 H_{k+s}).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 35
(`jis-2024-24.6.2-prop-35`). -/
theorem gibonacci_mul_add_neg_one_pow_eq_fib_mul
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (r s k : ℤ) :
    H s * G (k + r) + (-1 : ℝ) ^ (r - 1) * H (s - r) * G k =
      (Int.fib r : ℝ) * (G 0 * H (k + s - 1) + G 1 * H (k + s)) := by
  -- `G_(k+r) = F_(r-1) G_k + F_r G_(k+1)` and `(-1)^(r-1) H_(s-r) = F_r H_(s-1) - F_(r-1) H_s`.
  have hGkr := add_eq hG k r
  have hHsr := neg_one_zpow_mul_sub hH s r
  -- Expansions of `H_(k+s-1)`, `H_(k+s)`, `G_k` and `G_(k+1)` from the indices `s` and `0`.
  have hH1 : H (k + s - 1) = (Int.fib (k - 1) : ℝ) * H (s - 1) + (Int.fib k : ℝ) * H s := by
    have h := add_eq hH (s - 1) k
    rwa [show s - 1 + k = k + s - 1 by ring, sub_add_cancel] at h
  have hH2 : H (k + s) = (Int.fib (k - 1) : ℝ) * H s + (Int.fib k : ℝ) * H (s + 1) := by
    rw [add_comm]
    exact add_eq hH s k
  have hH3 : H (s + 1) = H s + H (s - 1) := by
    have h := hH (s - 1)
    rwa [show s - 1 + 2 = s + 1 by ring, sub_add_cancel] at h
  have hG1 : G k = (Int.fib (k - 1) : ℝ) * G 0 + (Int.fib k : ℝ) * G 1 := by
    have h := add_eq hG 0 k
    rwa [zero_add, zero_add] at h
  have hG2 := (fib_mul_gibonacci_add_eq_gibonacci G hG k 0).symm
  simp only [zero_add, add_zero] at hG2
  have hF : (Int.fib (k + 1) : ℝ) = Int.fib k + Int.fib (k - 1) := by
    have h := Int.fib_add_two (k - 1)
    rw [show k - 1 + 2 = k + 1 by ring, sub_add_cancel] at h
    rw [h]
    push_cast
    ring
  rw [hGkr, hH1, hH2]
  linear_combination G k * hHsr + H s * Int.fib r * hG2 + Int.fib r * H (s - 1) * hG1 -
    Int.fib r * G 1 * Int.fib k * hH3 + Int.fib r * G 1 * H s * hF

/-- **A sum of two gibonacci products in terms of the seeds.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$ and $j \mapsto H_j$, satisfy
$G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$. Then for all
integers $k$ and $s$,
$$
H_{k+1} G_{s+1} + H_k G_s = G_0 H_{k+s} + G_1 H_{k+s+1}.
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 21
(`jis-2024-24.6.2-prop-21`). -/
theorem gibonacci_mul_gibonacci_add_eq_seed_combination
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k s : ℤ) :
    H (k + 1) * G (s + 1) + H k * G s = G 0 * H (k + s) + G 1 * H (k + s + 1) := by
  simpa [show s + (k + 1) = k + s + 1 by ring] using
    gibonacci_mul_add_neg_one_pow_eq_fib_mul G H hG hH 1 (k + 1) s

open gibonacci_mul_add_neg_one_pow_eq_fib_mul in
/-- **Four-index product identity for two gibonacci sequences.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$ and $j \mapsto H_j$, satisfy
$G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$, and let $F_m$ be
the Fibonacci numbers, extended to negative indices by $F_{-m} = (-1)^{m+1} F_m$. Then for all
integers $k$, $r$, $s$ and $t$,
$$
F_s (G_0 H_{k+r+t-1} + G_1 H_{k+r+t}) - (-1)^r F_{s-r} G_k (H_{t+1} + H_{t-1}) +
(-1)^r G_k H_{s-r+t} = G_{k+s} H_{r+t}.
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 36
(`jis-2024-24.6.2-prop-36`). -/
theorem gibonacci_product_four_index_identity
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k r s t : ℤ) :
    (Int.fib s : ℝ) * (G 0 * H (k + r + t - 1) + G 1 * H (k + r + t)) -
        (-1 : ℝ) ^ r * (Int.fib (s - r) : ℝ) * G k * (H (t + 1) + H (t - 1)) +
        (-1 : ℝ) ^ r * G k * H (s - r + t) =
      G (k + s) * H (r + t) := by
  have h := gibonacci_mul_add_neg_one_pow_eq_fib_mul G H hG hH s (r + t) k
  rw [← add_assoc k r t] at h
  have hshift : H (s - r + t) - (Int.fib (s - r) : ℝ) * (H (t + 1) + H (t - 1)) =
      -((-1 : ℝ) ^ (s - r - 1) * H (r + t - s)) := by
    have hforward := fib_mul_gibonacci_add_eq_gibonacci H hH (s - r - 1) t
    rw [show s - r - 1 + 1 = s - r by omega,
      show s - r - 1 + t + 1 = s - r + t by omega] at hforward
    have hback := neg_one_zpow_mul_sub hH t (s - r)
    rw [show t - (s - r) = r + t - s by omega] at hback
    linear_combination hback - hforward
  have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (s - r - 1) = (-1 : ℝ) ^ (s - 1) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show r + (s - r - 1) = s - 1 by omega]
  rw [← hsign] at h
  linear_combination -h + (-1 : ℝ) ^ r * G k * hshift

open scoped goldenRatio

-- Binet's formula is applied after shifting the origin, so natural-index powers suffice.
private theorem exists_golden_pow_expansion (u : ℕ → ℝ)
    (hu : ∀ j : ℕ, u (j + 2) = u (j + 1) + u j) :
    ∃ a b : ℝ, ∀ m : ℕ, u m = a * φ ^ m + b * ψ ^ m := by
  have hne : φ - ψ ≠ 0 := by rw [Real.goldenRatio_sub_goldenConj]; positivity
  refine ⟨(u 1 - ψ * u 0) / (φ - ψ), -(u 1 - φ * u 0) / (φ - ψ), fun m => ?_⟩
  rw [binet_closed_form_second_order u 1 (-1) φ ψ
    (by rw [Real.goldenRatio_sq]; ring) (by rw [Real.goldenConj_sq]; ring)
    (sub_ne_zero.mp hne) (by simpa using hu) m]
  ring

private theorem signed_choose_geom (m : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (m + 1), -(-1 : ℝ) ^ j * (m.choose j : ℝ) * q ^ j =
      -(1 - q) ^ m := by
  rw [sub_eq_add_neg, add_comm (1 : ℝ), add_pow, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow, one_pow]
  ring

-- The nonunit bases are fourth powers and negative squares of the two Fibonacci roots.
private theorem fourth_power_difference_of_fibonacci_root (a : ℝ) (ha : a ^ 2 = a + 1) :
    (1 - a ^ 4) ^ 4 = 25 * (a ^ 4) ^ 2 ∧ (1 - (-a ^ 2)) ^ 4 = 25 * (-a ^ 2) ^ 2 := by
  have h4 : 1 - a ^ 4 = -(2 * a - 1) * a ^ 2 := by
    linear_combination -(1 + a * (a - 1)) * ha
  have hδ : (2 * a - 1) ^ 2 = 5 := by linear_combination 4 * ha
  have h1 : (1 - a ^ 4) ^ 2 = 5 * a ^ 4 := by
    rw [h4, mul_pow, neg_sq, hδ]
    ring
  have h2 : (1 - (-a ^ 2)) ^ 2 = -5 * (-a ^ 2) := by
    linear_combination (a ^ 2 + a - 1) * ha
  constructor
  · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h1, mul_pow]
    norm_num
  · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h2, mul_pow]
    norm_num

private theorem signed_choose_golden_modes (n d : ℕ) (hd : d ≤ 4) :
    let q := φ ^ d * ψ ^ (4 - d)
    ∑ j ∈ Finset.range (4 * n + 2), -(-1 : ℝ) ^ j * ((4 * n + 1).choose j : ℝ) * q ^ j =
      (25 : ℝ) ^ n * (q ^ (2 * n + 1) - q ^ (2 * n)) := by
  intro q
  rw [show 4 * n + 2 = (4 * n + 1) + 1 by omega, signed_choose_geom]
  have hφ := fourth_power_difference_of_fibonacci_root φ Real.goldenRatio_sq
  have hψ := fourth_power_difference_of_fibonacci_root ψ Real.goldenConj_sq
  have hpair := Real.goldenRatio_mul_goldenConj
  have hmode1 : φ * ψ ^ 3 = -ψ ^ 2 := by linear_combination ψ ^ 2 * hpair
  have hmode2 : φ ^ 2 * ψ ^ 2 = 1 := by rw [← mul_pow, hpair]; norm_num
  have hmode3 : φ ^ 3 * ψ = -φ ^ 2 := by linear_combination φ ^ 2 * hpair
  have hq : q = 1 ∨ (1 - q) ^ 4 = 25 * q ^ 2 := by
    dsimp [q]
    interval_cases d
    · exact Or.inr (by simpa only [pow_zero, one_mul] using hψ.1)
    · exact Or.inr (by simpa only [Nat.reduceSub, pow_one, hmode1] using hψ.2)
    · exact Or.inl hmode2
    · exact Or.inr (by simpa only [Nat.reduceSub, pow_one, hmode3] using hφ.2)
    · exact Or.inr (by simpa only [Nat.sub_self, pow_zero, mul_one] using hφ.1)
  rcases hq with h | h
  · simp [h]
  · rw [pow_add (1 - q), pow_mul (1 - q), h, mul_pow, ← pow_mul, pow_one, pow_add q, pow_one]
    ring

open Finset in
private theorem signed_choose_prod_golden (a b : Fin 4 → ℝ) (n : ℕ) :
    ∑ j ∈ range (4 * n + 2),
        -(-1 : ℝ) ^ j * ((4 * n + 1).choose j : ℝ) * ∏ i, (a i * φ ^ j + b i * ψ ^ j) =
      (25 : ℝ) ^ n *
        ((∏ i, (a i * φ ^ (2 * n + 1) + b i * ψ ^ (2 * n + 1))) -
          (∏ i, (a i * φ ^ (2 * n) + b i * ψ ^ (2 * n)))) := by
  let c (S : Finset (Fin 4)) := (∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i
  let q (S : Finset (Fin 4)) := φ ^ S.card * ψ ^ (4 - S.card)
  have hexpand (m : ℕ) : ∏ i, (a i * φ ^ m + b i * ψ ^ m) = ∑ S, c S * q S ^ m := by
    rw [Fintype.prod_add]
    apply sum_congr rfl
    intro S _
    simp only [c, q, prod_mul_distrib, prod_const, card_compl, Fintype.card_fin, mul_pow]
    ring
  simp_rw [hexpand, mul_sum]
  rw [sum_comm, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro S _
  calc
    _ = c S * (∑ j ∈ range (4 * n + 2),
        -(-1 : ℝ) ^ j * ((4 * n + 1).choose j : ℝ) * q S ^ j) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = c S * ((25 : ℝ) ^ n * (q S ^ (2 * n + 1) - q S ^ (2 * n))) := by
      exact congrArg (c S * ·) (signed_choose_golden_modes n S.card (by simpa using S.card_le_univ))
    _ = _ := by ring

/-- **Hoggatt–Bicknell-type binomial sum of four gibonacci sequences.** Let
$E, G, H, I : \mathbb{Z} \to \mathbb{R}$ satisfy $E_{j+2} = E_{j+1} + E_j$ for every integer $j$,
and likewise $G$, $H$ and $I$. Then for every natural number $n$ and all integers $k$, $r$, $s$
and $t$,
$$
\sum_{j=0}^{4n+1} (-1)^{j+1} \binom{4n+1}{j} E_{j+k} G_{j+r} H_{j+s} I_{j+t}
= 25^n \left(E_{2n+k+1} G_{2n+r+1} H_{2n+s+1} I_{2n+t+1} -
E_{2n+k} G_{2n+r} H_{2n+s} I_{2n+t}\right).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 32
(`jis-2024-24.6.2-prop-32`). -/
public theorem alternating_binomial_sum_four_gibonacci_product
    (E G H I : ℤ → ℝ) (hE : ∀ j : ℤ, E (j + 2) = E (j + 1) + E j)
    (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j)
    (hI : ∀ j : ℤ, I (j + 2) = I (j + 1) + I j) (n : ℕ) (k r s t : ℤ) :
    ∑ j ∈ Finset.range (4 * n + 2), -(-1 : ℝ) ^ j * ((4 * n + 1).choose j : ℝ) *
        E (j + k) * G (j + r) * H (j + s) * I (j + t) =
      (25 : ℝ) ^ n *
        (E (2 * n + k + 1) * G (2 * n + r + 1) * H (2 * n + s + 1) * I (2 * n + t + 1) -
          E (2 * n + k) * G (2 * n + r) * H (2 * n + s) * I (2 * n + t)) := by
  let u : Fin 4 → ℤ → ℝ := ![E, G, H, I]
  let d : Fin 4 → ℤ := ![k, r, s, t]
  have hu (i : Fin 4) (j : ℤ) : u i (j + 2) = u i (j + 1) + u i j := by
    fin_cases i <;> first | exact hE j | exact hG j | exact hH j | exact hI j
  have hshift (i : Fin 4) (j : ℕ) :
      u i (↑(j + 2) + d i) = u i (↑(j + 1) + d i) + u i (j + d i) := by
    push_cast
    simpa only [add_right_comm (j : ℤ)] using hu i (j + d i)
  choose a b hab using fun i => exists_golden_pow_expansion (fun j => u i (j + d i)) (hshift i)
  have hprod (m : ℕ) : (∏ i, (a i * φ ^ m + b i * ψ ^ m)) =
      E (m + k) * G (m + r) * H (m + s) * I (m + t) := by
    simp only [← hab, Fin.prod_univ_four, u, d]
    rfl
  have hsucc (x : ℤ) : (↑(2 * n + 1) : ℤ) + x = 2 * n + x + 1 := by push_cast; ring
  simpa only [hprod, hsucc, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
    signed_choose_prod_golden a b n

/-- **Hoggatt–Bicknell-type binomial sum with Fibonacci cubes.** Let $F_m$ denote the Fibonacci
numbers, extended to all integers $m$ by $F_{-m} = (-1)^{m+1} F_m$. If
$G : \mathbb{Z} \to \mathbb{R}$ satisfies $G_{j+2} = G_{j+1} + G_j$ for every integer $j$, then
for every natural number $n$ and all integers $k$ and $r$,
$$
\sum_{j=0}^{4n+1} (-1)^{j+1} \binom{4n+1}{j} F_{j+k}^3 G_{j+r}
= 25^n \left(F_{2n+k+1}^3 G_{2n+r+1} - F_{2n+k}^3 G_{2n+r}\right).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 31
(`jis-2024-24.6.2-prop-31`). -/
theorem alternating_binomial_sum_fib_cube_mul_gibonacci
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (n : ℕ) (k r : ℤ) :
    ∑ j ∈ Finset.range (4 * n + 2), -(-1 : ℝ) ^ j * ((4 * n + 1).choose j : ℝ) *
        (Int.fib (j + k) : ℝ) ^ 3 * G (j + r) =
      (25 : ℝ) ^ n * ((Int.fib (2 * n + k + 1) : ℝ) ^ 3 * G (2 * n + r + 1) -
        (Int.fib (2 * n + k) : ℝ) ^ 3 * G (2 * n + r)) := by
  let F (j : ℤ) : ℝ := Int.fib j
  have hF (j : ℤ) : F (j + 2) = F (j + 1) + F j := by
    simpa only [F, Int.cast_add] using
      congrArg (fun z : ℤ => (z : ℝ)) ((Int.fib_add_two j).trans (add_comm _ _))
  simpa only [F, pow_three, mul_assoc] using
    alternating_binomial_sum_four_gibonacci_product F F F G hF hF hF hG n k k k r

end MetaMathlibExt
