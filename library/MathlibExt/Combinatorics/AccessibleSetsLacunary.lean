/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AccessibleSets
import MathlibExt.Combinatorics.FibonacciGapTwoColoring
import MathlibExt.NumberTheory.LacunaryIrrationalAvoidance
import Mathlib.Data.Finset.Max

/-!
# Finite unions of lacunary sets are not 2-large

Use the smallest of the finitely many growth factors to find one multiplier that separates
all the gaps from the integers. The half-interval coloring then excludes sufficiently long
monochromatic progressions, regardless of which set supplies the gap.
-/

namespace MetaMathlibExt

/-- **Finite unions of lacunary sets are not 2-large.** For every $n \ge 1$ and all lacunary sets
$D_1, \dots, D_n$, the union $D_1 \cup \dots \cup D_n$ is not 2-large.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 8. -/
public theorem finite_union_lacunary_not_two_large (n : ℕ) (hn : 0 < n)
    (D : Fin n → Set ℕ) (hD : ∀ i, IsLacunarySet (D i)) :
    ¬ IsRLarge 2 (⋃ i, D i) := by
  choose a ha hrange using fun i ↦ (isLacunarySet_iff _).mp (hD i)
  choose q hq hg using fun i ↦ ((isLacunary_iff _).mp (ha i)).2
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ q ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have growth (i : Fin n) (k : ℕ) : (1 + (q j - 1)) * a i k ≤ a i (k + 1) := by
    rw [add_comm (1 : ℝ), sub_add_cancel]
    exact (mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ _)) (Nat.cast_nonneg _)).trans
      (hg i k)
  obtain ⟨θ, δ, _, hδ, hsep⟩ := MathlibExt.NumberTheory.exists_irrational_mul_separated_of_lacunary
    a (fun i ↦ (ha i).1) (sub_pos.mpr (hq j)) growth
  obtain ⟨c, hc⟩ := two_coloring_avoids_long_DAP (⋃ i, D i) θ δ hδ (by
    intro d hd
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hd
    rw [hrange i] at hi
    obtain ⟨k, rfl⟩ := hi
    exact hsep i k)
  intro hlarge
  exact hc (((isRLarge_iff _ _).mp hlarge).2.2 c _ (Nat.succ_pos _))

end MetaMathlibExt
