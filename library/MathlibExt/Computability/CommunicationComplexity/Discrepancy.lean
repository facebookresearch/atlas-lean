/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Randomized
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Discrepancy lower bounds for communication protocols

For uniform inputs, the discrepancy of a set is its absolute signed mass. A protocol partitions
the input space into rectangles indexed by its transcripts. The signed correlation between a
protocol and the target function is at most the sum of the discrepancies of those rectangles.

## References

* Anup Rao and Amir Yehudayoff, *Communication Complexity*, early draft, Chapter 5,
  <https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf#page=63>.
-/

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity
namespace Discrepancy

open Finset

variable {X Y R : Type*} [Fintype X] [Fintype Y]

/-- The sign `(-1)^b` of a Boolean output. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- The absolute signed mass of a set of pairs, with respect to uniform inputs. The
denominator is the size of the entire input space, not the size of the set. -/
noncomputable def uniformDiscrepancy (g : X → Y → Bool) (S : Finset (X × Y)) : ℝ :=
  |∑ z ∈ S, bitSign (g z.1 z.2)| / Fintype.card (X × Y)

/-- The fraction of input pairs on which the protocol disagrees with the target function. -/
noncomputable def uniformError (p : Protocol X Y) (g : X → Y → Bool) : ℝ :=
  (∑ z : X × Y, if p.eval z.1 z.2 = g z.1 z.2 then (0 : ℝ) else 1) /
    Fintype.card (X × Y)

private theorem abs_bitSign (b : Bool) : |bitSign b| = 1 := by cases b <;> simp [bitSign]

private theorem sign_mul_sign (b c : Bool) :
    bitSign b * bitSign c = 1 - 2 * (if b = c then 0 else 1) := by
  cases b <;> cases c <;> norm_num [bitSign]

private theorem abs_signed_transcript_le [Nonempty X] [Nonempty Y]
    (p : Protocol X Y) (g : X → Y → Bool) {γ : ℝ}
    (hb : ∀ A B, uniformDiscrepancy g (A ×ˢ B) ≤ γ) (π : List Bool) :
    (∑ z ∈ univ.filter (fun z : X × Y => p.transcript z.1 z.2 = π),
        bitSign (p.eval z.1 z.2) * bitSign (g z.1 z.2)) ≤
      γ * Fintype.card (X × Y) := by
  classical
  let A : Finset X := univ.filter fun x => ∃ y, p.transcript x y = π
  let B : Finset Y := univ.filter fun y => ∃ x, p.transcript x y = π
  have hrect : univ.filter (fun z : X × Y => p.transcript z.1 z.2 = π) = A ×ˢ B := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_product, A, B]
    exact p.transcript_eq_iff π z.1 z.2
  rw [hrect]
  have hN : 0 < (Fintype.card (X × Y) : ℝ) := by positivity
  have hγ : 0 ≤ γ := (by simp [uniformDiscrepancy] :
    (0 : ℝ) ≤ uniformDiscrepancy g ((∅ : Finset X) ×ˢ (∅ : Finset Y))).trans (hb _ _)
  by_cases h : (A ×ˢ B).Nonempty
  · obtain ⟨w, hw⟩ := h
    have he (z : X × Y) (hz : z ∈ A ×ˢ B) : p.eval z.1 z.2 = p.eval w.1 w.2 := by
      rw [← hrect, mem_filter] at hz hw
      exact p.eval_eq_of_transcript_eq (hz.2.trans hw.2.symm)
    calc
      _ = bitSign (p.eval w.1 w.2) * ∑ z ∈ A ×ˢ B, bitSign (g z.1 z.2) := by
        rw [mul_sum]
        exact sum_congr rfl fun z hz => by rw [he z hz]
      _ ≤ |bitSign (p.eval w.1 w.2) * ∑ z ∈ A ×ˢ B, bitSign (g z.1 z.2)| := le_abs_self _
      _ = |∑ z ∈ A ×ˢ B, bitSign (g z.1 z.2)| := by rw [abs_mul, abs_bitSign, one_mul]
      _ ≤ _ := (div_le_iff₀ hN).mp (hb A B)
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    positivity

/-- The discrepancy bound in exponential form: a depth-`d` protocol with uniform error at
most `ε` has `1 - 2 * ε ≤ 2^d * γ` when every rectangle has discrepancy at most `γ`. -/
theorem one_sub_two_mul_le_pow_depth [Nonempty X] [Nonempty Y] (p : Protocol X Y)
    (g : X → Y → Bool) {ε γ : ℝ} (hε : uniformError p g ≤ ε)
    (hb : ∀ A B, uniformDiscrepancy g (A ×ˢ B) ≤ γ) :
    1 - 2 * ε ≤ 2 ^ p.depth * γ := by
  classical
  let N : ℝ := Fintype.card (X × Y)
  have hN : 0 < N := by dsimp [N]; positivity
  have hγ : 0 ≤ γ := (by simp [uniformDiscrepancy] :
    (0 : ℝ) ≤ uniformDiscrepancy g ((∅ : Finset X) ×ˢ (∅ : Finset Y))).trans (hb _ _)
  have hcount : (p.leaves.card : ℝ) ≤ (2 : ℝ) ^ p.depth := by
    exact_mod_cast p.card_leaves_le
  have hpart : (∑ z : X × Y, bitSign (p.eval z.1 z.2) * bitSign (g z.1 z.2)) ≤
      (p.leaves.card : ℝ) * (γ * N) := by
    rw [← sum_fiberwise_of_maps_to (g := fun z : X × Y => p.transcript z.1 z.2)
      (t := p.leaves) (fun z _ => p.transcript_mem_leaves z.1 z.2)]
    simpa [N] using sum_le_sum (s := p.leaves) fun π _ => abs_signed_transcript_le p g hb π
  have hsign := hpart
  simp_rw [sign_mul_sign] at hsign
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one] at hsign
  have he : (∑ z : X × Y, if p.eval z.1 z.2 = g z.1 z.2 then (0 : ℝ) else 1) ≤ ε * N :=
    (div_le_iff₀ hN).mp hε
  apply (mul_le_mul_iff_right₀ hN).mp
  have hl := mul_le_mul_of_nonneg_right hcount (mul_nonneg hγ hN.le)
  change N - 2 * _ ≤ (p.leaves.card : ℝ) * (γ * N) at hsign
  nlinarith [hsign, he, hl]

/-- Let `X` and `Y` be nonempty finite input types. If every rectangle has uniform
discrepancy at most $\gamma > 0$ with respect to `g`, then a deterministic protocol
with uniform error at most $\varepsilon < 1/2$ has depth at least
$\log_2((1 - 2\varepsilon)/\gamma)$. This is the uniform two-party rectangle case of
Rao and Yehudayoff, Theorem 5.2. -/
theorem logb_discrepancy_le_depth [Nonempty X] [Nonempty Y] (p : Protocol X Y)
    (g : X → Y → Bool) {ε γ : ℝ} (hγ : 0 < γ) (hε : ε < 1 / 2)
    (herr : uniformError p g ≤ ε) (hb : ∀ A B, uniformDiscrepancy g (A ×ˢ B) ≤ γ) :
    Real.logb 2 ((1 - 2 * ε) / γ) ≤ p.depth := by
  have hp : 0 < (1 - 2 * ε) / γ := div_pos (by linarith) hγ
  apply (Real.logb_le_iff_le_rpow (by norm_num) hp).2
  rw [Real.rpow_natCast]
  exact (div_le_iff₀ hγ).2 (one_sub_two_mul_le_pow_depth p g herr hb)

private theorem exists_good_seed [Nonempty X] [Nonempty Y] [Fintype R] [Nonempty R]
    (P : PublicCoinProtocol X Y R) (g : X → Y → Bool) (ε : ℝ)
    (herr : ∀ x y, (P.errorProb g x y : ℝ) ≤ ε) :
    ∃ r, uniformError (P.run r) g ≤ ε := by
  classical
  let N : ℝ := Fintype.card (X × Y)
  let K : ℝ := Fintype.card R
  have hN : 0 < N := by dsimp [N]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  let bad (r : R) (z : X × Y) : ℝ :=
    if (P.run r).eval z.1 z.2 = g z.1 z.2 then 0 else 1
  have hrow (z : X × Y) : (∑ r, bad r z) ≤ ε * K := by
    have h := herr z.1 z.2
    rw [PublicCoinProtocol.errorProb, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at h
    apply (div_le_iff₀ hK).mp at h
    have hc : (∑ r, bad r z) =
        ((univ.filter fun r => (P.run r).eval z.1 z.2 ≠ g z.1 z.2).card : ℝ) := by
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_congr rfl fun r _ => ?_
      simp only [bad, ite_not, Nat.cast_one]
    rw [hc]
    exact h
  have hsum : (∑ r, ∑ z, bad r z) ≤ N * (ε * K) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _z : X × Y, ε * K := sum_le_sum fun z _ => hrow z
      _ = _ := by simp [N, nsmul_eq_mul]
  by_contra! h
  have hcol (r : R) : ε * N < ∑ z, bad r z := by
    exact (lt_div_iff₀ hN).mp (h r)
  have hl : (∑ _r : R, ε * N) < ∑ r, ∑ z, bad r z :=
    sum_lt_sum_of_nonempty univ_nonempty fun r _ => hcol r
  rw [sum_const, card_univ, nsmul_eq_mul] at hl
  change K * (ε * N) < _ at hl
  linarith only [hl, hsum, show K * (ε * N) = N * (ε * K) by ring]

/-- Let `X` and `Y` be nonempty finite input types and let the set of public coin strings
be finite and nonempty. If every rectangle has uniform discrepancy at most $\gamma > 0$
with respect to `g` and the protocol errs with probability at most $\varepsilon < 1/2$
on each input, then its cost is at least $\log_2((1 - 2\varepsilon)/\gamma)$. -/
theorem logb_discrepancy_le_cost [Nonempty X] [Nonempty Y] [Fintype R] [Nonempty R]
    (P : PublicCoinProtocol X Y R) (g : X → Y → Bool) {ε γ : ℝ}
    (hγ : 0 < γ) (hε : ε < 1 / 2) (herr : ∀ x y, (P.errorProb g x y : ℝ) ≤ ε)
    (hb : ∀ A B, uniformDiscrepancy g (A ×ˢ B) ≤ γ) :
    Real.logb 2 ((1 - 2 * ε) / γ) ≤ P.cost := by
  obtain ⟨r, hr⟩ := exists_good_seed P g ε herr
  exact (logb_discrepancy_le_depth (P.run r) g hγ hε hr hb).trans
    (by exact_mod_cast P.depth_le_cost r)

open Matrix

/-- A bit vector of length `n`, with coordinates in the field of two elements. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- The Boolean value of the inner product modulo two. -/
def innerProduct (n : ℕ) (x y : Bits n) : Bool := decide (x ⬝ᵥ y = 1)

private theorem char_add (a b : ZMod 2) :
    bitSign (decide (a + b = 1)) = bitSign (decide (a = 1)) * bitSign (decide (b = 1)) := by
  have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases₂ a with rfl | rfl <;> rcases cases₂ b with rfl | rfl <;>
    norm_num [bitSign, show (1 : ZMod 2) + 1 = 0 by decide]
  case inr.inr => decide

private theorem sum_innerProduct_zero {n : ℕ} {v : Bits n} (hv : v ≠ 0) :
    (∑ x : Bits n, bitSign (innerProduct n x v)) = 0 := by
  classical
  have hex : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨j, hj⟩ := hex
  have hbit : v j = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hj
  let d : Bits n := Pi.single j 1
  have hd : d ⬝ᵥ v = 1 := by simp [d, single_dotProduct, hbit]
  have ht : (∑ x : Bits n, bitSign (innerProduct n (x + d) v)) =
      ∑ x : Bits n, bitSign (innerProduct n x v) :=
    Equiv.sum_comp (Equiv.addRight d) (fun x : Bits n => bitSign (innerProduct n x v))
  simp_rw [innerProduct, add_dotProduct, hd, char_add] at ht
  simp only [decide_true, bitSign, ite_true, mul_neg, mul_one, sum_neg_distrib] at ht
  change -(∑ x : Bits n, bitSign (innerProduct n x v)) =
    (∑ x : Bits n, bitSign (innerProduct n x v)) at ht
  linarith

private theorem signed_columns_orthogonal {n : ℕ} (y z : Bits n) :
    (∑ x : Bits n, bitSign (innerProduct n x y) * bitSign (innerProduct n x z)) =
      if y = z then (Fintype.card (Bits n) : ℝ) else 0 := by
  classical
  by_cases h : y = z
  · subst z
    simp [sign_mul_sign, nsmul_eq_mul]
  · have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
    have hne : y + z ≠ 0 := by
      intro hz
      apply h
      funext i
      have hi := congrFun hz i
      change y i + z i = 0 at hi
      calc
        y i = (y i + z i) + z i := by rw [add_assoc, htwo, add_zero]
        _ = z i := by rw [hi, zero_add]
    rw [ite_eq_right h, ← sum_innerProduct_zero hne]
    exact sum_congr rfl fun x _ => by simp only [innerProduct, dotProduct_add, char_add]

/-- Every rectangle has inner-product discrepancy at most `2^(-n/2)`.
This uses Cauchy–Schwarz and cancellation of the two distinct signed columns
(Rao and Yehudayoff, Lemma 5.5). -/
theorem uniformDiscrepancy_innerProduct_le (n : ℕ) (A B : Finset (Bits n)) :
    uniformDiscrepancy (innerProduct n) (A ×ˢ B) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  classical
  let N : ℝ := Fintype.card (Bits n)
  have hN : 0 < N := by dsimp [N]; positivity
  let s (x : Bits n) := ∑ y ∈ B, bitSign (innerProduct n x y)
  have hs : (∑ x : Bits n, s x ^ 2) = (B.card : ℝ) * N := by
    simp only [s, sq, sum_mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ y ∈ B, ∑ z ∈ B,
          ∑ x : Bits n, bitSign (innerProduct n x y) * bitSign (innerProduct n x z) := by
        refine sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        simp_rw [signed_columns_orthogonal]
        simp [N, Finset.sum_ite_eq, nsmul_eq_mul]
  have hA : (A.card : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast card_le_univ A
  have hB : (B.card : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast card_le_univ B
  have hsq : (∑ x ∈ A, s x) ^ 2 ≤ N ^ 3 := by
    have h := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) s
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    have hm : (∑ x ∈ A, s x ^ 2) ≤ ∑ x : Bits n, s x ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    rw [hs] at hm
    calc
      _ ≤ (A.card : ℝ) * ∑ x ∈ A, s x ^ 2 := h
      _ ≤ N * ((B.card : ℝ) * N) :=
        mul_le_mul hA hm (sum_nonneg fun _ _ => sq_nonneg _) hN.le
      _ ≤ N ^ 3 := by
        simpa [pow_succ, mul_assoc] using
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hN.le) hN.le
  have hcard : N = (2 : ℝ) ^ n := by simp [N, Bits, ZMod.card]
  have hc : ((2 : ℝ) ^ (-(n : ℝ) / 2) * (N * N)) ^ 2 = N ^ 3 := by
    have hb : (0 : ℝ) < 2 := by norm_num
    rw [hcard, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add hb, ← Real.rpow_add hb]
    rw [← Real.rpow_natCast (2 ^ _) 2, ← Real.rpow_natCast (2 ^ _) 3,
      ← Real.rpow_mul hb.le, ← Real.rpow_mul hb.le]
    congr 1
    ring
  rw [uniformDiscrepancy, sum_product, Fintype.card_prod, Nat.cast_mul]
  change |∑ x ∈ A, s x| / (N * N) ≤ _
  apply (div_le_iff₀ (mul_pos hN hN)).2
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
  rw [sq_abs, hc]
  exact hsq

/-- At pointwise error at most one third, public-coin inner-product protocols of input
length `n` communicate at least `n / 2 - log₂ 3` bits. -/
theorem innerProduct_publicCoin_lower_bound (n : ℕ) [Fintype R] [Nonempty R]
    (P : PublicCoinProtocol (Bits n) (Bits n) R)
    (h : ∀ x y, (P.errorProb (innerProduct n) x y : ℝ) ≤ 1 / 3) :
    (n : ℝ) / 2 - Real.logb 2 3 ≤ P.cost := by
  have hγ : 0 < (2 : ℝ) ^ (-(n : ℝ) / 2) := by positivity
  have hl := logb_discrepancy_le_cost P (innerProduct n) hγ (by norm_num) h
    (uniformDiscrepancy_innerProduct_le n)
  rw [Real.logb_div (by norm_num) hγ.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hl
  norm_num at hl
  rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_one] at hl
  linarith

/-- At error at most one third, `n / 4` is a linear lower bound for `n ≥ 8`. -/
theorem innerProduct_publicCoin_linear_lower_bound (n : ℕ) [Fintype R] [Nonempty R]
    (P : PublicCoinProtocol (Bits n) (Bits n) R) (hn : 8 ≤ n)
    (h : ∀ x y, (P.errorProb (innerProduct n) x y : ℝ) ≤ 1 / 3) :
    (n : ℝ) / 4 ≤ P.cost := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.logb 2 3 ≤ 2 :=
    (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).2 (by norm_num)
  linarith [innerProduct_publicCoin_lower_bound n P h]

end Discrepancy
end MathlibExt.Computability.CommunicationComplexity
