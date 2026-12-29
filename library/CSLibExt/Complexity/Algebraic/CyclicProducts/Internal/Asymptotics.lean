/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Selection
public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Physical
import Mathlib.NumberTheory.Bertrand
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic.Linarith

/-!
# Making the selection losses small

For `k²` repetitions with `k > 0`, choose a prime modulus `M` at least
`6 * 2^(2*k) * exp (allowance (k²))`. For the progression-free set `B`,
`log (2 * M²) - log |B|` is at most `226234000000000 * k² + 1000000000 * k`.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal.Network

open Finset

noncomputable section

private theorem log_two : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private theorem upper_allowance (k : ℕ) :
    allowance (k ^ 2) ≤ 226234000000000 * (k : ℝ) ^ 2 := by
  have h : (costCeiling : ℝ) / unitCost ≤ 226234000000000 := by
    norm_num [costCeiling, unitCost]
  rw [allowance, Nat.cast_pow, mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

private theorem modulus {k : ℕ} (hk : 0 < k) :
    ∃ (M : ℕ) (B : Finset (ZMod M)), M.Prime ∧ ThreeAPFree (B : Set (ZMod M)) ∧
      0 < B.card ∧ 8 < M ∧
      6 * ((2 ^ (2 * k) : ℕ) : ℝ) * Real.exp (allowance (k ^ 2)) ≤ M ∧
      Real.log (2 * M ^ 2 : ℕ) - Real.log B.card ≤
        226234000000000 * (k : ℝ) ^ 2 + 1000000000 * k := by
  let x := 6 * ((2 ^ (2 * k) : ℕ) : ℝ) * Real.exp (allowance (k ^ 2))
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 1 ≤ x := by
    have he := Real.one_le_exp_iff.mpr (show 0 ≤ allowance (k ^ 2) by unfold allowance; positivity)
    have hb : (1 : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast (by positivity : 0 < 2 ^ (2 * k))
    exact one_le_mul_of_one_le_of_one_le (by linarith) he
  have xp : 0 < x := by linarith
  let N := ⌈x⌉₊ + 8
  obtain ⟨M, prime, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul N (by unfold N; omega)
  have hM : 8 < M := by unfold N at hl; omega
  obtain ⟨L, rfl⟩ : ∃ L, M = 2 * L + 1 := by
    rcases prime.eq_two_or_odd' with h | h
    · omega
    · exact h
  obtain ⟨B, hb, hc⟩ : ∃ B : Finset (ZMod (2 * L + 1)),
      ThreeAPFree (B : Set (ZMod (2 * L + 1))) ∧ B.card = rothNumberNat L := by
    obtain ⟨B, -, hc, hb⟩ := addRothNumber_spec (Iio (⟨L, by omega⟩ : Fin (2 * L).succ))
    exact ⟨B, hb, hc.trans (Fin.addRothNumber_eq_rothNumberNat (by simp))⟩
  have lp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have roth := Behrend.roth_lower_bound (N := L)
  rw [← hc] at roth
  have bp : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) roth
  refine ⟨_, B, prime, hb, by exact_mod_cast bp, hM, ?_, ?_⟩
  · exact (Nat.le_ceil x).trans (Nat.cast_le.mpr (by unfold N at hl; omega))
  have mx : ((2 * L + 1 : ℕ) : ℝ) ≤ 20 * x := by
    have h := Nat.cast_le (α := ℝ) |>.mpr hu
    unfold N at h
    push_cast at h ⊢
    linarith [Nat.ceil_lt_add_one xp.le]
  have bound : Real.log (2 * L + 1 : ℕ) ≤
      226234000000000 * (k : ℝ) ^ 2 + 30 * k := by
    refine (Real.log_le_log (by positivity) mx).trans ?_
    rw [Real.log_mul (by norm_num) xp.ne']
    unfold x
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Nat.cast_pow, Real.log_pow]
    push_cast
    linarith [Real.log_le_self (show (0 : ℝ) ≤ 20 by norm_num),
      Real.log_le_self (show (0 : ℝ) ≤ 6 by norm_num), upper_allowance k,
      mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg k)]
  have small : Real.log L ≤ 10 ^ 16 * (k : ℝ) ^ 2 := by
    have low : Real.log L ≤ Real.log (2 * L + 1 : ℕ) := Real.log_le_log lp
      (Nat.cast_le.mpr (by omega))
    nlinarith
  have sq : Real.sqrt (Real.log L) ≤ 10 ^ 8 * (k : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith
  have ratio : Real.log (2 * L + 1 : ℕ) ≤ Real.log 3 + Real.log L := by
    rw [← Real.log_mul (by norm_num) lp.ne']
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2 * L + 1 ≤ 3 * L by omega)
  have hbnd := Real.log_le_log (by positivity) roth
  rw [Real.log_mul lp.ne' (by positivity), Real.log_exp] at hbnd
  rw [Nat.cast_mul 2, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  push_cast at bound ratio ⊢
  linarith [log_two, Real.log_le_self (show (0 : ℝ) ≤ 3 by norm_num)]

variable (D : Network) {d k : ℕ}

private theorem lower_dimensions (hk : 0 < k) (herr : D.dimError ≤ k) (d : ℕ) :
    627615999999999 * ((d : ℝ) * k ^ 2) ≤
      Real.log ((D.A (k ^ 2) * D.B (k ^ 2) * D.C (k ^ 2)) ^ d : ℕ) := by
  have h := D.dim_lower hk
  have e : (627616000000000 : ℝ) ≤ (totalVolume : ℝ) / unitCost := by
    norm_num [totalVolume, unitCost]
  rw [mul_div_assoc] at h
  have v := (mul_le_mul_of_nonneg_left e (sq_nonneg (k : ℝ))).trans h
  rw [Nat.cast_pow, Real.log_pow]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg k)]

private theorem lower_batch {M t Q : ℕ} (hk : 0 < k) (herr : D.deckError ≤ k)
    (ht : 0 < t) (hm : 8 < M) (hq : 0 < Q)
    (hcost : Real.log (2 * M ^ 2 : ℕ) - Real.log Q ≤
      226234000000000 * (k : ℝ) ^ 2 + 1000000000 * k)
    (hl : (Fintype.card (D.Deck (k ^ 2)) * Q) ^ d ≤ (2 * M ^ 2) ^ d * t) :
    282161999999998 * ((d : ℝ) * k ^ 2) ≤ Real.log t := by
  let E := Fintype.card (D.Deck (k ^ 2))
  have hp : 0 < E := D.deck_pos _
  have hp' : 0 < M := by omega
  have l := Real.log_le_log (Nat.cast_pos.mpr (pow_pos (Nat.mul_pos hp hq) d)) (Nat.cast_le.mpr hl)
  rw [Nat.cast_mul ((2 * M ^ 2) ^ d), Nat.cast_pow, Nat.cast_pow,
    Nat.cast_mul E, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at l
  have h := D.deck_lower hk
  have e : (508397000000000 : ℝ) ≤ (totalEntropy : ℝ) / unitCost := by
    norm_num [totalEntropy, unitCost]
  rw [mul_div_assoc] at h
  have v := (mul_le_mul_of_nonneg_left e (sq_nonneg (k : ℝ))).trans h
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have single : 282161999999998 * (k : ℝ) ^ 2 ≤
      Real.log E + Real.log Q - Real.log (2 * M ^ 2 : ℕ) := by
    unfold E
    nlinarith [mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg k)]
  linarith [mul_le_mul_of_nonneg_left single (Nat.cast_nonneg d)]

private def reps (D : Network) (d k : ℕ) := (D.shell + 1) * d * k

private theorem cover {P g : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d ≤ k) (hp : 0 < P)
    (hu : P ≤ (D.shell ^ (k ^ 2)) ^ d)
    (hg : 2 ^ (2 * k) * g ≤ d * P) : P * g ^ D.reps d k < P ^ D.reps d k := by
  have h2 : d * 2 ^ k ≤ (2 : ℕ) ^ (2 * k) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (hdk.trans (Nat.lt_two_pow_self).le)
  have low : 2 ^ k * g ≤ P := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ h2).trans hg
  have high : P < (2 ^ k) ^ D.reps d k := by
    apply lt_of_le_of_lt hu
    have s : D.shell < 2 ^ (D.shell + 1) :=
      (Nat.lt_succ_self _).trans (Nat.lt_two_pow_self)
    refine (Nat.pow_lt_pow_left
      (Nat.pow_lt_pow_left s (by positivity : k ^ 2 ≠ 0)) hd.ne').trans_eq ?_
    unfold reps
    simp only [← pow_mul]; congr 1; ring
  have hr : 0 < D.reps d k := by unfold reps; positivity
  by_cases hz : g = 0
  · rw [hz, zero_pow hr.ne', mul_zero]; exact pow_pos hp _
  refine (Nat.mul_lt_mul_of_pos_right high (pow_pos (Nat.pos_of_ne_zero hz) _)).trans_le ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left low _

private theorem upper_log_cost (hk : 0 < k) (hd : 0 < d)
    (hi : 4 * D.initialCost ≤ d) (hr : (D.shell + 1) * d ≤ k)
    (hp : 7 * ((D.initialCost + d * freeSlots) * 4) + 1 ≤ k) :
    Real.log (2 ^ D.reps d k * ((7 * D.length (k ^ 2) d + 1) * 7 ^ D.length (k ^ 2) d) : ℕ) ≤
      778365000000000 * ((d : ℝ) * k ^ 2) := by
  let N := D.length (k ^ 2) d
  have hl : N ≤ 400000000000001 * (d * k ^ 2) := by
    have p : (D.initialCost + d * freeSlots) * 4 ≤ 400000000000001 * d := by
      unfold freeSlots; omega
    calc
      N = (D.initialCost + d * freeSlots) * 4 * k ^ 2 := by unfold N length; ring
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ p
  have hP : 7 * N + 1 ≤ k ^ 3 := by
    have p := Nat.mul_le_mul_right (k ^ 2) hp
    change 7 * ((D.initialCost + d * freeSlots) * k ^ 2 * 4) + 1 ≤ k ^ 3
    nlinarith [show 1 ≤ k ^ 2 from Nat.one_le_pow _ _ hk]
  have hpoly : Real.log (7 * N + 1 : ℕ) ≤ 3 * k := by
    have h := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hP)
    rw [Nat.cast_pow, Real.log_pow] at h
    push_cast at h
    push_cast
    linarith [Real.log_le_self (show 0 ≤ (k : ℝ) from by positivity)]
  have hR : D.reps d k ≤ k ^ 2 := by
    rw [reps, sq]
    exact Nat.mul_le_mul_right k hr
  have hN : (N : ℝ) * Real.log 7 ≤ (400000000000001 * ((d : ℝ) * k ^ 2)) *
      (1945910200 / 1000000000) := by
    exact mul_le_mul (by exact_mod_cast hl) (by simpa [logSeven, unitCost] using seven_bound)
      (Real.log_nonneg (by norm_num)) (by positivity)
  have htwo : (D.reps d k : ℝ) * Real.log 2 ≤ (k : ℝ) ^ 2 := by
    refine (mul_le_of_le_one_right (by positivity) log_two).trans ?_
    exact_mod_cast hR
  have hsmall : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
  have hd1 : (k : ℝ) ^ 2 ≤ (d : ℝ) * k ^ 2 := le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast hd)
  change Real.log (2 ^ D.reps d k * ((7 * N + 1) * 7 ^ N) : ℕ) ≤ _
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_mul (7 * N + 1),
    Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Real.log_pow, Nat.cast_pow,
    Real.log_pow]
  push_cast at hpoly ⊢
  linarith

private theorem finish_cost {C t V : ℕ} {x : ℝ} (hx : 1 ≤ x) (hc : 0 < C) (ht : 0 < t)
    (hv : 0 < V) (hC : Real.log C ≤ 778365000000000 * x)
    (hT : 282161999999998 * x ≤ Real.log t) (hV : 627615999999999 * x ≤ Real.log V) :
    (C : ℝ) ^ 3 + (t : ℝ) ^ 3 < (t : ℝ) ^ 3 * (V : ℝ) ^ ((2371866 : ℝ) / 1000000) := by
  have m : Real.log (max (C : ℝ) t) ≤ Real.log t + 496203000000002 * x := by
    rcases le_total (C : ℝ) t with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h : 2 * (max (C : ℝ) t) ^ 3 < (t : ℝ) ^ 3 * (V : ℝ) ^ ((2371866 : ℝ) / 1000000) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_rpow (by positivity)]
    push_cast
    linarith [log_two]
  apply lt_of_le_of_lt _ h
  rw [two_mul]
  exact add_le_add (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _)
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)

/-- Each network admits a batch with positive count and dimension product at least two for which
some `r` satisfies both the strict gap-cover inequality and the strict cubed cost bound at
exponent `2371866 / 1000000`. -/
public theorem efficient_stream (D : Network) :
    ∃ n d t r : ℕ, 0 < t ∧ 2 ≤ (D.A n ^ d) * (D.B n ^ d) * (D.C n ^ d) ∧
      ∃ S : D.Batch n d t (D.A n ^ d) (D.B n ^ d) (D.C n ^ d),
        let size := t * D.A n ^ d * D.B n ^ d * D.C n ^ d
        size * gaps S.u S.v ^ r < size ^ r ∧
          (((2 ^ r * ((7 * D.length n d + 1) * 7 ^ D.length n d) : ℕ) : ℝ) ^ 3 + (t : ℝ) ^ 3 <
           (t : ℝ) ^ 3 * (((D.A n ^ d * D.B n ^ d * D.C n ^ d : ℕ) : ℝ)) ^
            ((2371866 : ℝ) / 1000000)) := by
  let d := 4 * D.initialCost + 1
  have hd : 0 < d := Nat.succ_pos _
  let W := 7 * ((D.initialCost + d * freeSlots) * 4) + 1
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max D.deckError D.dimError)
    (max (W : ℝ) (((D.shell + 1) * d : ℕ) : ℝ)))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at hk
  have hr : (D.shell + 1) * d ≤ k := by exact_mod_cast hk.2.2.le
  have hw : W ≤ k := by exact_mod_cast hk.2.1.le
  have hdk := (Nat.le_mul_of_pos_left d (show 0 < D.shell + 1 by omega)).trans hr
  have hpos := hd.trans_le hdk
  obtain ⟨M, B', prime, ap, bp, hm, hg, loss⟩ := modulus hpos
  have : Fact M.Prime := ⟨prime⟩
  obtain ⟨t, ht, hu, hl, S, hs⟩ := D.many_steps (k ^ 2) d B' ap bp hm
    (show 1 < 2 ^ (2 * k) by exact Nat.one_lt_pow (by positivity) (by decide)) hg
  have x : (1 : ℝ) ≤ (d : ℝ) * k ^ 2 := by
    exact_mod_cast (show 1 ≤ d * k ^ 2 from Nat.mul_pos hd (pow_pos hpos _))
  have vl := D.lower_dimensions hpos hk.1.2.le d
  have vol : 2 ≤ (D.A (k ^ 2) * D.B (k ^ 2) * D.C (k ^ 2)) ^ d := by
    by_contra! h
    have low : 0 < (D.A (k ^ 2) * D.B (k ^ 2) * D.C (k ^ 2)) ^ d := pow_pos (D.volume_pos _) _
    rw [show (D.A (k ^ 2) * D.B (k ^ 2) * D.C (k ^ 2)) ^ d = 1 by omega,
      Nat.cast_one, Real.log_one] at vl
    linarith
  have rate := D.lower_batch hpos hk.1.1.le ht hm bp loss hl
  refine ⟨k ^ 2, d, t, D.reps d k, ht, by rwa [← mul_pow, ← mul_pow], S, ?_, ?_⟩
  · apply D.cover hd hpos hdk _ _ hs
    · rw [mul_assoc t, mul_assoc t, ← mul_pow, ← mul_pow]
      exact Nat.mul_pos ht (by omega)
    · rw [mul_assoc t, mul_assoc t, ← mul_pow, ← mul_pow]
      refine (Nat.mul_le_mul_right _ hu).trans ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (D.size_limit _) _
  · rw [← mul_pow (D.A _) (D.B _) d, ← mul_pow (D.A _ * D.B _) (D.C _) d]
    exact finish_cost x (by positivity) ht (by omega) (D.upper_log_cost hpos hd
      (Nat.le_succ _) hr hw) rate vl

end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal.Network
