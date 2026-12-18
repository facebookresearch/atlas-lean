/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Costs

/-!
# A bounded potential for the envelope

On each grid cell, a constant rate bounds the envelope divided by the right endpoint
of any admissible step that crosses the cell. The potential sums the rates against
clipped lengths. Its total increase is bounded by an integer computation.
-/

namespace Nat.SquareInterval

open Finset

noncomputable section

/-- The grid runs from \(78/600\) to \(582/600\). -/
private def node (i : ℕ) : ℝ := ((78 + i : ℕ) : ℝ) / 600

private theorem node_succ (i : ℕ) : node (i + 1) = node i + 1 / 600 := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

private theorem node_le_succ (i : ℕ) : node i ≤ node (i + 1) := by
  rw [node_succ]
  linarith

/-- The length of the part of cell \(i\) at or below \(u\). -/
private def clipped (i : ℕ) (u : ℝ) : ℝ :=
  min u (node (i + 1)) - min u (node i)

private theorem clipped_eq (i : ℕ) (u : ℝ) :
    clipped i u = max (min u (node (i + 1)) - node i) 0 := by
  by_cases h : u ≤ node i
  · rw [clipped, min_eq_left (h.trans (node_le_succ i)), min_eq_left h, sub_self,
      max_eq_right (sub_nonpos.mpr h)]
  · have hu := le_of_not_ge h
    rw [clipped, min_eq_right hu, max_eq_left (sub_nonneg.mpr (le_min hu (node_le_succ i)))]

private theorem clipped_mono (i : ℕ) : Monotone (clipped i) := by
  intro x y hxy
  rw [clipped_eq, clipped_eq]
  exact max_le_max (sub_le_sub_right (min_le_min hxy le_rfl) _) le_rfl

private theorem clipped_le (i : ℕ) (u : ℝ) : clipped i u ≤ 1 / 600 := by
  rw [clipped_eq, max_le_iff]
  refine ⟨?_, by norm_num⟩
  calc
    min u (node (i + 1)) - node i ≤ node (i + 1) - node i :=
      sub_le_sub_right (min_le_right _ _) _
    _ = 1 / 600 := by rw [node_succ, add_sub_cancel_left]

private theorem sum_clipped (u : ℝ) (hlo : 0.13 ≤ u) (hhi : u ≤ 0.97) :
    (∑ i ∈ range 504, clipped i u) = u - 0.13 := by
  rw [show (∑ i ∈ range 504, clipped i u) = min u (node 504) - min u (node 0) from
    sum_range_sub (fun i ↦ min u (node i)) 504]
  rw [show node 0 = 0.13 by norm_num [node], show node 504 = 0.97 by norm_num [node],
    min_eq_left hhi, min_eq_right hlo]

/-- A strict upper rounding of a rational rate in units of \(10^{-7}\). -/
private def roundRate (n d : ℕ) : ℕ := n * 10000000 / d + 1

private theorem le_roundRate (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (roundRate n d : ℝ) / 10000000 := by
  have h : n * 10000000 < d * roundRate n d := by
    exact Nat.lt_mul_div_succ _ hd
  have hc : (n : ℝ) * 10000000 < (d : ℝ) * (roundRate n d : ℝ) := by
    exact_mod_cast h
  exact (div_le_div_iff₀ (by exact_mod_cast hd) (by norm_num)).2 (by linarith)

private def leftEnvelope (s t : ℝ) : ℝ :=
  (1 - s / 0.95) * (1 + 104 * (0.132 / (1 - t)) ^ 4)

private def rightEnvelope (s : ℝ) : ℝ :=
  (0.7524 / 0.95) * (1 - 0.05 / (1 - s))

private theorem env_le_left {s t x : ℝ} (hs : s ≤ x) (hxt : x ≤ t)
    (hx : x < 0.45) (ht : t ≤ 0.45) : env x ≤ leftEnvelope s t := by
  have hdiv : 0.132 / (1 - x) ≤ 0.132 / (1 - t) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hn : 0 ≤ 0.132 / (1 - x) := div_nonneg (by norm_num) (by linarith)
  have hpow := pow_le_pow_left₀ hn hdiv 4
  rw [env, ite_eq_left hx, leftEnvelope]
  refine mul_le_mul (sub_le_sub_left (div_le_div_of_nonneg_right hs (by norm_num)) _)
    (by linarith) (by positivity) (sub_nonneg.mpr ?_)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.95)).2
  rw [one_mul]
  exact hs.trans (hx.le.trans (by norm_num))

private theorem env_le_right {s x : ℝ} (hs : s ≤ x)
    (hxlo : 0.45 ≤ x) (hxhi : x < 0.95) : env x ≤ rightEnvelope s := by
  have hdiv : 0.05 / (1 - s) ≤ 0.05 / (1 - x) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  rw [env, ite_eq_right (not_lt.mpr hxlo), rightEnvelope]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv _) (by norm_num)

/-- Rounded rate for the branch below \(0.45\), with \(k/600\) the cell's left endpoint. -/
private def leftRate (k : ℕ) : ℕ :=
  if 88 * k ≤ 24030 then
    let q := (5 * (600 - min (k + 1) 270)) ^ 4
    roundRate (600 * (50730 - 88 * k) * (q + 104 * 396 ^ 4)) (k * 50730 * q)
  else 0

/-- Rounded rate for the branch from \(0.45\) to \(0.95\). -/
private def rightRate (k : ℕ) : ℕ :=
  if 270 ≤ k + 1 ∧ 88 * k < 50730 then
    roundRate (600 * 1881 * (50730 - 88 * k)) (k * 2375 * (53400 - 88 * k))
  else 0

private theorem le_leftRate (k : ℕ) (hk : 0 < k) (hcut : 88 * k ≤ 24030) :
    leftEnvelope ((k : ℝ) * 88 / 53400) ((↑(min (k + 1) 270) : ℝ) / 600) /
        ((k : ℝ) / 600) ≤ (leftRate k : ℝ) / 10000000 := by
  have hm : min (k + 1) 270 ≤ 270 := min_le_right _ _
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsub : 88 * k ≤ 50730 := hcut.trans (by decide)
  rw [leftRate, ite_eq_left hcut]
  refine le_of_eq_of_le ?_ (le_roundRate _ _ ?_)
  · generalize min (k + 1) 270 = m at hm ⊢
    have hm' : (m : ℝ) ≤ 270 := by exact_mod_cast hm
    have hd : 1 - (m : ℝ) / 600 ≠ 0 := by linarith
    have hd' : 600 - (m : ℝ) ≠ 0 := by linarith
    unfold leftEnvelope
    push_cast [Nat.cast_sub (hm.trans (by decide : 270 ≤ 600)), Nat.cast_sub hsub]
    field_simp [hk'.ne', hd, hd']
    ring
  · have : 0 < 600 - min (k + 1) 270 := by omega
    positivity

private theorem le_rightRate (k : ℕ) (hk : 0 < k) (hcut : 270 ≤ k + 1 ∧ 88 * k < 50730) :
    rightEnvelope ((k : ℝ) * 88 / 53400) / ((k : ℝ) / 600) ≤ (rightRate k : ℝ) / 10000000 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : (88 : ℝ) * k < 50730 := by exact_mod_cast hcut.2
  have hd : 1 - (k : ℝ) * 88 / 53400 ≠ 0 := by linarith
  have hd' : 53400 - (k : ℝ) * 88 ≠ 0 := by linarith
  rw [rightRate, ite_eq_left hcut]
  refine le_of_eq_of_le ?_ (le_roundRate _ _ ?_)
  · unfold rightEnvelope
    push_cast [Nat.cast_sub hcut.2.le, Nat.cast_sub (hcut.2.le.trans (by decide : 50730 ≤ 53400))]
    rw [mul_comm (88 : ℝ) (k : ℝ)]
    field_simp [hk'.ne', hd, hd']
    ring
  · have : 0 < 53400 - 88 * k := by omega
    positivity

private def rateUnits (i : ℕ) : ℕ := max (leftRate (78 + i)) (rightRate (78 + i))

private def cellRate (i : ℕ) : ℝ := (rateUnits i : ℝ) / 10000000

private theorem cellRate_nonneg (i : ℕ) : 0 ≤ cellRate i := by
  unfold cellRate
  positivity

private theorem env_div_le_cellRate {i : ℕ} {x y : ℝ} (hx : x < 0.95)
    (hy : y ≤ x * 89 / 88) (ha : node i < y) (hb : x < node (i + 1)) :
    env x / y ≤ cellRate i := by
  let k := 78 + i
  have hk : 0 < k := by
    dsimp [k]
    omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hnode : node i = (k : ℝ) / 600 := rfl
  have hnext : node (i + 1) = ((k + 1 : ℕ) : ℝ) / 600 := by
    simp only [node, k, Nat.add_assoc]
  rw [hnode] at ha
  rw [hnext] at hb
  have hp : 0 < (k : ℝ) / 600 := by positivity
  have hs : (k : ℝ) * 88 / 53400 ≤ x := by linarith
  have hrate : env x / ((k : ℝ) / 600) ≤ cellRate i := by
    by_cases hxl : x < 0.45
    · have hcut : 88 * k ≤ 24030 := by
        have : (88 : ℝ) * k ≤ 24030 := by linarith
        exact_mod_cast this
      have hxt : x ≤ (↑(min (k + 1) 270) : ℝ) / 600 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 600), Nat.cast_min, le_min_iff]
        constructor
        · linarith
        · have hx270 : x * 600 ≤ (270 : ℝ) := by linarith
          simpa only [Nat.cast_ofNat] using hx270
      have ht : (↑(min (k + 1) 270) : ℝ) / 600 ≤ 0.45 := by
        have : (↑(min (k + 1) 270) : ℝ) ≤ 270 := by
          exact_mod_cast (min_le_right (k + 1) 270)
        linarith
      refine (div_le_div_of_nonneg_right (env_le_left hs hxt hxl ht) hp.le).trans
        ((le_leftRate k hk hcut).trans ?_)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (le_max_left (leftRate k) (rightRate k))
    · have hxl' : 0.45 ≤ x := le_of_not_gt hxl
      have hcut : 270 ≤ k + 1 ∧ 88 * k < 50730 := by
        constructor
        · have : (270 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by linarith
          exact_mod_cast this
        · have : (88 : ℝ) * k < 50730 := by linarith
          exact_mod_cast this
      refine (div_le_div_of_nonneg_right (env_le_right hs hxl' hx) hp.le).trans
        ((le_rightRate k hk hcut).trans ?_)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (le_max_right (leftRate k) (rightRate k))
  exact (div_le_iff₀ (hp.trans ha)).2 <|
    ((div_le_iff₀ hp).1 hrate).trans (mul_le_mul_of_nonneg_left ha.le (cellRate_nonneg i))

/-- A recursive natural-number sum for kernel evaluation of the total rate. -/
private def totalUnits : ℕ → ℕ
  | 0 => 0
  | n + 1 => totalUnits n + rateUnits n

private theorem sum_rateUnits (n : ℕ) : (∑ i ∈ range n, rateUnits i) = totalUnits n := by
  induction n with
  | zero => simp [totalUnits]
  | succ n ih => simp only [sum_range_succ, ih, totalUnits]

-- The kernel evaluates all 504 integer cell rates.
private theorem totalUnits_eq : totalUnits 504 = 8970837754 := by
  decide +kernel

private def potential (u : ℝ) : ℝ := ∑ i ∈ range 504, cellRate i * clipped i u

private theorem potential_mono : Monotone potential := by
  intro x y hxy
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (clipped_mono i hxy) (cellRate_nonneg i)

private theorem potential_nonneg (u : ℝ) : 0 ≤ potential u := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (cellRate_nonneg i) (sub_nonneg.mpr (min_le_min le_rfl (node_le_succ i)))

private theorem potential_le (u : ℝ) : potential u ≤ 1.498 := by
  calc
    potential u ≤ ∑ i ∈ range 504, cellRate i * (1 / 600) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (clipped_le i u) (cellRate_nonneg i)
    _ = ∑ i ∈ range 504, (rateUnits i : ℝ) / (600 * 10000000) := by
      apply sum_congr rfl
      intro i _
      unfold cellRate
      ring
    _ = (totalUnits 504 : ℝ) / (600 * 10000000) := by
      rw [← sum_div, ← Nat.cast_sum, sum_rateUnits]
    _ ≤ 1.498 := by norm_num [totalUnits_eq]

private theorem cell_increment (i : ℕ) {x y : ℝ} (hx : x < 0.95)
    (hxy : x ≤ y) (hy : y ≤ x * 89 / 88) :
    (env x / y) * (clipped i y - clipped i x) ≤ cellRate i * (clipped i y - clipped i x) := by
  by_cases h : clipped i y = clipped i x
  · simp [h]
  have hnode := node_le_succ i
  have ha : node i < y := by
    by_contra! hn
    apply h
    simp only [clipped, min_eq_left hn, min_eq_left (hn.trans hnode),
      min_eq_left (hxy.trans hn), min_eq_left ((hxy.trans hn).trans hnode), sub_self]
  have hb : x < node (i + 1) := by
    by_contra! hn
    apply h
    simp only [clipped, min_eq_right hn, min_eq_right (hn.trans hxy),
      min_eq_right (hnode.trans hn), min_eq_right ((hnode.trans hn).trans hxy)]
  exact mul_le_mul_of_nonneg_right (env_div_le_cellRate hx hy ha hb)
    (sub_nonneg.mpr (clipped_mono i hxy))

/-- A nonnegative monotone potential of size at most \(1.498\) pays the envelope cost
of each step starting in \([0.13,0.95)\) and increasing by a factor of at most \(89/88\). -/
public theorem envelope_potential : ∃ F : ℝ → ℝ, Monotone F ∧
    (∀ x, 0 ≤ F x) ∧ (∀ x, F x ≤ 1.498) ∧ ∀ x y : ℝ,
      0.13 ≤ x → x < 0.95 → x ≤ y → y ≤ x * 89 / 88 →
        env x * ((y - x) / y) ≤ F y - F x := by
  refine ⟨potential, potential_mono, potential_nonneg, potential_le, ?_⟩
  intro x y hxlo hxhi hxy hy
  have hyhi : y ≤ 0.97 := by linarith
  have hspan : (∑ i ∈ range 504, (clipped i y - clipped i x)) = y - x := by
    rw [sum_sub_distrib, sum_clipped y (hxlo.trans hxy) hyhi,
      sum_clipped x hxlo (hxy.trans hyhi)]
    ring
  calc
    env x * ((y - x) / y) = (env x / y) * (y - x) := by ring
    _ = ∑ i ∈ range 504, (env x / y) * (clipped i y - clipped i x) := by
      rw [← mul_sum, hspan]
    _ ≤ ∑ i ∈ range 504, cellRate i * (clipped i y - clipped i x) :=
      sum_le_sum fun i _ ↦ cell_increment i hxhi hxy hy
    _ = potential y - potential x := by simp only [potential, mul_sub, sum_sub_distrib]

end

end Nat.SquareInterval
