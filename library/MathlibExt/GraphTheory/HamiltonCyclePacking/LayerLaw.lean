/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Layers
public import MathlibExt.GraphTheory.HamiltonCyclePacking.DenseRange

import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import MathlibExt.GraphTheory.HamiltonCyclePacking.Thinning
import MathlibExt.GraphTheory.HamiltonCyclePacking.MidPieces
import Mathlib.Tactic

/-!
# The probability of obtaining a sequence of layers
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- The supplementary inequalities for choosing the first layer. -/
structure LayerProb (n m A M κ : ℕ) (l p : ℝ) : Prop where
  hn : 100 ≤ n
  a : 1 / 10 ^ 5 * l ≤ A
  M1 : (M : ℝ) ≤ l ^ 45
  D1 : l ^ 390 ≤ p / 4 * n
  D2 : p / 4 * n ≤ l ^ 401
  h1 : 400 * (n : ℝ) ≤ p / 8 * (κ : ℝ) ^ 2
  h2 : 400 * l ≤ p / 8 * n
  m1 : m ≤ n

/-- Probability bound common to all the layer sequences. -/
noncomputable def layerError (n : ℕ) : ℝ :=
  n * (50 / (n : ℝ) ^ 3) + (30 / (n : ℝ) ^ 3 + Real.exp (-(n : ℝ)) +
    (n + 1) * (1 / (n : ℝ) ^ 3 + (1 / (n : ℝ) ^ 4 + Real.exp (-(n : ℝ)))) + 20 / (n : ℝ) ^ 3)

/-- For all sufficiently large `n`, under `LayerSize` and `LayerProb`, a random board subset of
density `p` fails adaptability with probability at most `layerError n`. -/
theorem pr_not_adaptable_of_size : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ {m A M κ : ℕ} {l p : ℝ} {c : ℕ → ℕ}, LayerSize n m A M κ l p c →
      LayerProb n m A M κ l p →
      pr (completeBoard n) p (fun S => ¬ Adaptable S l p) ≤ layerError n := by
  classical
  filter_upwards [layers_adapt, pr_no_piece_le,
    pr_not_ready (by norm_num : (0 : ℝ) < 1 / 10 ^ 5)] with n had hp hr m A M κ l p c hs h
  obtain rfl := hs.hl
  let l := Real.log n
  have hn := h.hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp0 := hs.p0
  have hp1 := hs.p1
  have hD : p / 4 * n / n = p / 4 := by field_simp
  have hj := hr A M (p / 4 * n) h.a h.M1 h.D1 h.D2
  rw [hD] at hj
  have hc := pr_not_corrector_le (q := p / 8) (by omega) (by positivity) (by linarith)
    hs.k4 h.h1 h.h2 (β := p) (by linarith) (τ := 48 * l) le_rfl
  rw [show 2 * (p / 8) = p / 4 by ring] at hc
  let First := fun T : Finset (Sym2 (Fin n)) => ∃ J ⊆ T, Ready J A M (l ^ 402) ∧
    IsCorrector n (T \ J) (p / 8) p (48 * l) κ
  have hfirst : pr (completeBoard n) (p / 2) (fun T => ¬ First T) ≤
      30 / (n : ℝ) ^ 3 + Real.exp (-(n : ℝ)) +
        (n + 1) * (1 / (n : ℝ) ^ 3 + (1 / (n : ℝ) ^ 4 + Real.exp (-(n : ℝ)))) +
          20 / (n : ℝ) ^ 3 := by
    have h1 := pr_no_split_le (ρ := p / 2) (q := 1 / 2) (by positivity) (by linarith)
      (by norm_num) (by norm_num) (completeBoard n) (fun J => ¬ Ready J A M (l ^ 402))
      (fun C => ¬ IsCorrector n C (p / 8) p (48 * l) κ)
    rw [show p / 2 * (1 / 2) = p / 4 by ring, show p / 2 * (1 - 1 / 2) = p / 4 by ring] at h1
    simp only [not_not] at h1
    exact h1.trans (add_le_add hj hc)
  let Bad : ℕ → Finset (Sym2 (Fin n)) → Prop
    | 0 => fun T => ¬ First T
    | i + 1 => fun T => ¬ Piece n T (p / 2 ^ (i + 2) * n) (c i)
  have h1 := pr_no_chain_le (completeBoard n) (fun _ => False) (m + 1) Bad p hp0.le hp1
  have h2 : pr (completeBoard n) (p / 2 ^ (m + 1)) (fun _ => False) = 0 := by simp [pr]
  rw [h2, add_zero, sum_range_succ'] at h1
  have h3 : ∑ i ∈ range m, pr (completeBoard n) (p / 2 ^ (i + 1 + 1)) (Bad (i + 1)) ≤
      n * (50 / (n : ℝ) ^ 3) := by
    calc _ ≤ ∑ _i ∈ range m, 50 / (n : ℝ) ^ 3 := by
            refine sum_le_sum fun i hi => ?_
            obtain ⟨a, b, c', -⟩ := hs.piece i (mem_range.mp hi)
            refine hp _ _ ?_ a c'
            exact (div_le_self hp0.le (one_le_pow₀ (by norm_num))).trans hp1
      _ ≤ _ := by rw [sum_const, card_range, nsmul_eq_mul]; gcongr; exact h.m1
  have h4 := h1.trans (add_le_add h3 (by simpa [Bad] using hfirst :
    pr (completeBoard n) (p / 2 ^ (0 + 1 : ℕ)) (Bad 0) ≤
      30 / (n : ℝ) ^ 3 + Real.exp (-(n : ℝ)) +
        (n + 1) * (1 / (n : ℝ) ^ 3 + (1 / (n : ℝ) ^ 4 + Real.exp (-(n : ℝ)))) + 20 / (n : ℝ) ^ 3))
  refine le_trans (pr_mono hp0.le hp1 ?_) h4
  rintro S _ hno ⟨U, hU, hu, -⟩
  have hfst : First (U 0 \ U 1) := not_not.mp (hu 0 (by omega)).2
  obtain ⟨J, j1, j2, j3⟩ := hfst
  exact hno (had hs ⟨U, J, hU, fun i hi => (hu i hi).1, j1, j2, j3,
    fun i hi => not_not.mp (hu (i + 1) (by omega)).2⟩)

end MathlibExt.GraphTheory.HamiltonCyclePacking
