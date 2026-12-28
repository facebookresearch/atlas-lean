/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ProfileExposure
import Mathlib.Tactic.Linarith

/-!
# From a centered two-sided estimate to a tracked event
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Two-sided failure mass around a prescribed trajectory.** Under a finite nonnegative
measure, let $X$ have upper and lower tails at distance $u$ from $\mu$ bounded by $B$.
If $\mu$ is within $a$ of $y$, and on event $L$ the statistic $Y$ equals $X$, the mass
of $L$ and $|Y-y|>a+u$ is at most $2B$. No conditioning on $L$ is necessary.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; event transfer)][glockKuhnLoOsthus2023]. -/
public theorem transfer_exposure_tails {Ω : Type*} [Fintype Ω] (w X Y : Ω → ℝ) (nn : ∀ b, 0 ≤ w b)
    (live : Ω → Prop) [DecidablePred live] (same : ∀ b, live b → Y b = X b) (μ y a u B : ℝ)
    (near : |μ - y| ≤ a) (up : (∑ b, if μ + u ≤ X b then w b else 0) ≤ B)
    (lo : (∑ b, if X b ≤ μ - u then w b else 0) ≤ B) :
    (∑ b, if live b ∧ a + u < |Y b - y| then w b else 0) ≤ 2 * B := by
  classical
  have pos (b) (P : Prop) [Decidable P] : 0 ≤ (if P then w b else 0) := by split_ifs <;> simp [nn]
  have inc (b) : (if live b ∧ a + u < |Y b - y| then w b else 0) ≤
      (if μ + u ≤ X b then w b else 0) + (if X b ≤ μ - u then w b else 0) := by
    by_cases bad : live b ∧ a + u < |Y b - y|
    · rw [ite_eq_left bad]; have far := bad.2; rw [same b bad.1] at far
      have h := abs_le.mp near
      by_cases upper : μ + u ≤ X b
      · rw [ite_eq_left upper]; linarith [pos b (X b ≤ μ - u)]
      · have lower : X b ≤ μ - u := by
          by_contra! no; apply far.not_ge; apply abs_le.mpr; constructor <;> linarith
        rw [ite_eq_left lower]; linarith [pos b (μ + u ≤ X b)]
    · rw [ite_eq_right bad]; exact add_nonneg (pos ..) (pos ..)
  have le := Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ inc b)
  rw [Finset.sum_add_distrib] at le; linarith

end MathlibExt.Combinatorics.UniversalCycles
