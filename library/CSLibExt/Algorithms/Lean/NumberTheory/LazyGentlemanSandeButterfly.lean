/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq

import CSLibExt.Algorithms.Lean.NumberTheory.ShoupMultiplication
import Mathlib.Tactic.Ring

/-!
# The lazy Gentleman–Sande butterfly

Harvey's modified Shoup butterfly performs a decimation-in-frequency step. The two input
and the two output words represent residues modulo `p` in the redundant range `[0, 2p)`.
Division and remainder by the word base `β` select words of the double-word products.

## References

* David Harvey, *Faster arithmetic for number-theoretic transforms*,
  Journal of Symbolic Computation 60 (2014), 113–119, §3, Algorithm 3 and Theorem 2.
  <https://arxiv.org/abs/1205.2926v2>
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LazyGentlemanSandeButterfly

/-- The difference word, high quotient word, and sum and twiddled-difference outputs. -/
structure Registers where
  difference : ℕ
  quotient : ℕ
  sum : ℕ
  twiddled : ℕ
  deriving DecidableEq

/-- Harvey's modified Shoup butterfly on natural-number inputs `X` and `Y`, with word base `β`,
modulus `p`, twiddle factor `W`, and supplied precomputed word `W'`. The returned registers are:

* `difference`: `t = (X + 2p) - Y`, with truncated subtraction in `ℕ`;
* `quotient`: the high word `q = ⌊W' * t / β⌋`;
* `sum`: `X + Y - 2p` if `2p ≤ X + Y`, and `X + Y` otherwise;
* `twiddled`: `((W * t) % β - (q * p) % β) % β`, computed in `ℤ` and converted to `ℕ`.
  For positive `β`, the final remainder wraps the difference of the low words into `[0, β)`.

Under the hypotheses of `butterfly_correct`, the difference is positive and both outputs are
redundant residues in `[0, 2p)`. -/
def butterfly (β p W W' X Y : ℕ) : Registers :=
  let s := X + Y
  let x := if 2 * p ≤ s then s - 2 * p else s
  let t := X + 2 * p - Y
  let q := W' * t / β
  let y := (((W : ℤ) * t % β - (q : ℤ) * p % β) % β).toNat
  ⟨t, q, x, y⟩

/-- **Correctness of the lazy Gentleman–Sande butterfly.** Under `4p < β`, `0 < W < p`, and
`W' = ⌊W * β / p⌋`, inputs `X, Y < 2p` give output words in `[0, 2p)`. They represent
`X + Y` and `W * (X - Y)` modulo `p`, with the difference interpreted in the integers.
The difference word lies in `(0, 4p)`. The precomputed word `W'` is positive. The unadjusted sum,
`X + 2p`, the difference word, the precomputed and high quotient words, and both low words fit
below `β`. The three full products fit below `β²`. This arithmetic step does not need primality
or a root of unity.

Source: D. Harvey, *Faster arithmetic for number-theoretic transforms*, §3, Algorithm 3 and
Theorem 2. -/
theorem butterfly_correct {β p W W' X Y : ℕ} (hpβ : 4 * p < β) (hW₀ : 0 < W)
    (hWp : W < p) (hW' : W' = W * β / p) (hX : X < 2 * p) (hY : Y < 2 * p) :
    let w := butterfly β p W W' X Y
    (0 < W' ∧ W' < β) ∧
      (X + Y < β ∧ X + 2 * p < β ∧ 0 < w.difference ∧ w.difference < 4 * p ∧
        w.difference < β ∧ w.quotient < β ∧
        (W : ℤ) * w.difference % β < β ∧ (w.quotient : ℤ) * p % β < β) ∧
      (W' * w.difference < β * β ∧ W * w.difference < β * β ∧ w.quotient * p < β * β) ∧
      (w.sum < 2 * p ∧ w.twiddled < 2 * p) ∧
      Int.ModEq p (w.sum : ℤ) ((X : ℤ) + Y) ∧
      Int.ModEq p (w.twiddled : ℤ) ((W : ℤ) * ((X : ℤ) - Y)) := by
  let s := X + Y
  let x := if 2 * p ≤ s then s - 2 * p else s
  let t := X + 2 * p - Y
  let q := W' * t / β
  let y := (((W : ℤ) * t % β - (q : ℤ) * p % β) % β).toNat
  let r : ℤ := (W : ℤ) * t - (q : ℤ) * p
  have hβ : 0 < β := by omega
  have h2pβ : 2 * p < β := by omega
  have hsβ : X + Y < β := by omega
  have hshiftβ : X + 2 * p < β := by omega
  have ht₀ : 0 < t := by dsimp [t]; omega
  have ht4p : t < 4 * p := by dsimp [t]; omega
  have htβ : t < β := ht4p.trans hpβ
  have hx2p : x < 2 * p := by
    dsimp [x, s]
    split <;> omega
  have hxmod : Int.ModEq p (x : ℤ) ((X : ℤ) + Y) := by
    dsimp [x, s]
    split
    · rename_i hs
      refine Int.modEq_iff_dvd.2 ⟨2, ?_⟩
      rw [Nat.cast_sub hs]
      push_cast
      ring
    · simpa only [Nat.cast_add] using Int.ModEq.refl ((X : ℤ) + Y)
  have htmod : Int.ModEq p (t : ℤ) ((X : ℤ) - Y) := by
    have hsub : Y ≤ X + 2 * p := by omega
    refine Int.modEq_iff_dvd.2 ⟨-2, ?_⟩
    change (X : ℤ) - Y - (↑(X + 2 * p - Y : ℕ) : ℤ) = (p : ℤ) * (-2)
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  obtain ⟨hW'₀, hW'β, hqβ, hrmod, hr₀, hrlt, hlt2p, _, hremainder, _⟩ :=
    ShoupMultiplication.quotient_estimate (r := r) h2pβ hW₀ hWp hW' htβ (rfl : q = _) rfl
  have hrnonneg : 0 ≤ r := by exact_mod_cast hr₀
  have hr2p : r < 2 * (p : ℤ) := by exact_mod_cast hrlt.trans hlt2p
  have hy : (y : ℤ) = r := by
    change (↑((((W : ℤ) * t % β - (q : ℤ) * p % β) % β).toNat) : ℤ) = r
    rw [← hremainder, Int.toNat_of_nonneg hrnonneg]
  have hy2p : y < 2 * p := by
    rw [← hy] at hr2p
    exact_mod_cast hr2p
  have hymod : Int.ModEq p (y : ℤ) ((W : ℤ) * ((X : ℤ) - Y)) := by
    rw [hy]
    exact hrmod.trans ((Int.ModEq.refl (W : ℤ)).mul htmod)
  have hβz : (0 : ℤ) < β := by exact_mod_cast hβ
  have hpword : p < β := by omega
  have hWword : W < β := hWp.trans hpword
  dsimp only [butterfly]
  exact ⟨⟨hW'₀, hW'β⟩,
    ⟨hsβ, hshiftβ, ht₀, ht4p, htβ, hqβ, Int.emod_lt_of_pos _ hβz, Int.emod_lt_of_pos _ hβz⟩,
    ⟨Nat.mul_lt_mul'' hW'β htβ, Nat.mul_lt_mul'' hWword htβ, Nat.mul_lt_mul'' hqβ hpword⟩,
    ⟨hx2p, hy2p⟩, hxmod, hymod⟩

end Cslib.Algorithms.Lean.LazyGentlemanSandeButterfly
