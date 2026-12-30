/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Linarith

/-!
# Supporting lines of a cup

A slope strictly between the slopes of two consecutive edges exposes their common vertex.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

private theorem lt_ends_of_steps (f : ℕ → ℝ) {a b : ℕ} (hab : a < b)
    (hstep : ∀ i, a ≤ i → i < b → f i < f (i + 1)) : f a < f b :=
  strictMonoOn_of_lt_succ (f := f) (s := Set.Icc a b) Set.ordConnected_Icc
    (fun i _ hi hj ↦ hstep i hi.1 hj.2) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- **Supporting slope at an interior vertex of a cup.** Suppose $x_0<\cdots<x_{n+1}$ and for
$0\le j\le n$ we have $y_{j+1}-y_j=s_j(x_{j+1}-x_j)$, with the slopes $s_j$ strictly
increasing. For $i<n$, any $s_i<u<s_{i+1}$ makes $y_j-ux_j$ attain its strict minimum over
$0\le j\le n+1$ at $j=i+1$. -/
public theorem cup_strict_min {n : ℕ} (x y s : ℕ → ℝ) (hx : ∀ j ≤ n, x j < x (j + 1))
    (hs : ∀ j < n, s j < s (j + 1)) (he : ∀ j ≤ n, y (j + 1) - y j = s j * (x (j + 1) - x j))
    {i : ℕ} (hi : i < n) {u : ℝ} (hlo : s i < u) (hhi : u < s (i + 1)) :
    ∀ j ≤ n + 1, j ≠ i + 1 → y (i + 1) - u * x (i + 1) < y j - u * x j := by
  have hmono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : s a ≤ s b := by
    rcases hab.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (lt_ends_of_steps s h (fun j _ hj ↦ hs j (hj.trans_le hb))).le
  intro j hj hne
  obtain h | h := lt_or_gt_of_ne hne
  · have hh := lt_ends_of_steps (fun j ↦ -(y j - u * x j)) h (by
      intro k _ hk
      have hkn : k ≤ n := by omega
      have hks := (hmono (by omega : k ≤ i) hi.le).trans_lt hlo
      have hprod := mul_lt_mul_of_pos_right hks (sub_pos.mpr (hx k hkn))
      linarith only [he k hkn, hprod])
    exact neg_lt_neg_iff.mp hh
  · apply lt_ends_of_steps (fun j ↦ y j - u * x j) h
    intro k hk hkj
    have hkn : k ≤ n := by omega
    have hks := hhi.trans_le (hmono hk hkn)
    have hprod := mul_lt_mul_of_pos_right hks (sub_pos.mpr (hx k hkn))
    linarith only [he k hkn, hprod]

end MathlibExt.Combinatorics.ConvexPosition3D
