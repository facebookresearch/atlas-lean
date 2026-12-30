/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.IntegralModel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-width, mutually pure blockades

For each fixed neighborhood VC-dimension the reciprocal target accuracy controls both the
length of a blockade and the polynomial loss in its width. The blocks have exactly equal size.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- For a symmetric Boolean relation of neighborhood VC-dimension at most `d`, let
`e = labelExponent d + 7`. On `n ≥ k^e` points, `k ≥ 2`, there are `k` pairwise disjoint
blocks of one size `u`, with `n ≤ u k^e` and `k²u ≤ n`. Every pair is mutually pure at scale
`1/k`.

Source: [T. Nguyen, A. Scott and P. Seymour, *Induced subgraph density. VI. Bounded VC-dimension*
(Theorem 2.4)][nguyenScottSeymour2025boundedVC]. -/
public theorem blockade_of_vcDim {V : Type*} [Fintype V] [DecidableEq V] (R : V → V → Bool)
    (hsym : ∀ x y, R x y = R y x) {d k : ℕ} (hd : (univ.image (row R)).vcDim ≤ d)
    (hk : 2 ≤ k) (hn : k ^ (labelExponent d + 7) ≤ Fintype.card V) :
    ∃ (B : Fin k → Finset V) (u : ℕ), Fintype.card V ≤ u * k ^ (labelExponent d + 7) ∧
      k ^ 2 * u ≤ Fintype.card V ∧ (∀ i, (B i).card = u) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i j, i ≠ j → ReciprocalPure R k (B i) (B j) := by
  classical
  let a := labelExponent d
  let b := k ^ (a + 2)
  let n := Fintype.card V
  let den := 4 * k * b
  let w := n / den
  have kp : 0 < k := by omega
  have bp : 0 < b := Nat.pow_pos kp
  have big : 16 * k * b ≤ k ^ (a + 7) := calc
    _ ≤ k ^ 4 * k * b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k
      (show 2 ^ 4 ≤ k ^ 4 from Nat.pow_le_pow_left hk _))
    _ = _ := by
      dsimp [b]
      rw [show a + 7 = 5 + (a + 2) by omega, pow_add k 5 (a + 2), pow_succ k 4]
  have dp : 0 < den := by dsimp [den]; positivity
  have denle : den ≤ n :=
    (Nat.mul_le_mul_right b (Nat.mul_le_mul_right k (by decide : 4 ≤ 16))).trans (big.trans hn)
  have wp : 0 < w := Nat.div_pos denle dp
  have wn : den * w ≤ n := Nat.mul_div_le n den
  have rem := Nat.div_add_mod n den
  have modlt := Nat.mod_lt n dp
  change den * w + n % den = n at rem
  have denw : den ≤ den * w := Nat.le_mul_of_pos_right den wp
  have upper : n ≤ 8 * k * b * w := by
    have h : n ≤ 2 * (den * w) := by omega
    simpa [den, Nat.mul_assoc, ← Nat.mul_assoc 2 4] using h
  have dn : 0 < n := dp.trans_le denle
  have inh : Nonempty V := Fintype.card_pos_iff.mp dn
  obtain ⟨f, p, E, hc, he, hr⟩ := integral_row_model R hsym hd hk
  have lbl : (univ.image f).card ≤ b := hc.trans
    (Nat.pow_le_pow_right kp (by omega : a ≤ a + 2))
  have kb : k ≤ b := by simpa [b] using (Nat.pow_le_pow_right kp (by omega : 1 ≤ a + 2))
  have hsize : (k * (b + 1) + (univ.image f).card) * w ≤ n := by
    apply (Nat.mul_le_mul_right w ?_).trans wn
    dsimp [den]
    have le₁ := Nat.le_mul_of_pos_right k bp
    have le₂ := Nat.le_mul_of_pos_left b kp
    rw [Nat.mul_add, Nat.mul_one]
    nlinarith
  have dfit : 4 * k ^ 2 * (n / (64 * k ^ 3)) ≤ b * w := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 8) kp)
    calc
      _ = (32 * k ^ 3) * (n / (64 * k ^ 3)) := by ring
      _ ≤ (64 * k ^ 3) * (n / (64 * k ^ 3)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := Nat.mul_div_le ..
      _ ≤ _ := by simpa only [Nat.mul_assoc] using upper
  obtain ⟨B, hnum, hdis, hp⟩ := blockade_of_row_errors R hsym f p wp hsize dfit E he hr
  refine ⟨B, (w + 1) / 2, upper.trans ?_, ?_, hnum, hdis, hp⟩
  · calc
      _ ≤ 8 * k * b * (2 * ((w + 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = ((w + 1) / 2) * (16 * k * b) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ big
  · apply (Nat.mul_le_mul_left _ (by omega : (w + 1) / 2 ≤ w)).trans
    exact (Nat.mul_le_mul_right w (by dsimp [den]; nlinarith [Nat.mul_le_mul_left k kb])).trans wn

end MathlibExt.Combinatorics.PureBlocks
