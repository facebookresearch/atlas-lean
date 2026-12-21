/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Infinite

/-!
# Breakdown of the classical balanced state

For a connectivity matrix `W` and stimulus `X`, the classical balance equation predicts
population rates `-(W⁻¹ *ᵥ X)`. With Dale's law and at least one excitatory population,
a nonsingular network admits infinitely many strictly positive stimuli for which this
prediction has a negative coordinate.

## References

* [C. Baker, V. Zhu and R. Rosenbaum, *Nonlinear stimulus representations in neural circuits
  with approximate excitatory-inhibitory balance* (Methods, Theorem 1 and the remark after
  its proof)][baker2020nonlinear]
-/

namespace WantedExt.Biology.Neuroscience.BalancedStateBreakdownWanted

open Matrix

@[expose] public section

/-- **Dale's law**: each column of a real square matrix `W` is entrywise nonnegative
(excitatory) or entrywise nonpositive (inhibitory). -/
def DalesLaw {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ b, (∀ a, 0 ≤ W a b) ∨ (∀ a, W a b ≤ 0)

end

-- Pick a nonzero entry in each column to give the vector that column's sign.
private theorem exists_pos_mulVec {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hdet : W.det ≠ 0) (hdale : DalesLaw W) (hcol : ∀ b, ∃ a, W a b ≠ 0)
    (hpos : ∃ a b, 0 < W a b) :
    ∃ v : Fin n → ℝ, (∀ i, 0 < (W *ᵥ v) i) ∧ ∃ b, 0 < v b := by
  choose k hk using hcol
  let v (b : Fin n) := W (k b) b
  have hprod (i b : Fin n) : 0 ≤ W i b * v b := by
    rcases hdale b with h | h
    · exact mul_nonneg (h i) (h (k b))
    · exact mul_nonneg_of_nonpos_of_nonpos (h i) (h (k b))
  refine ⟨v, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ : ∃ j, W i j ≠ 0 := by
      by_contra! h
      exact hdet (det_eq_zero_of_row_eq_zero i h)
    exact Finset.sum_pos' (fun b _ => hprod i b)
      ⟨j, Finset.mem_univ j, (hprod i j).lt_of_ne (mul_ne_zero hj (hk j)).symm⟩
  · obtain ⟨i, b, hib⟩ := hpos
    have h := (hdale b).resolve_right fun h => hib.not_ge (h i)
    exact ⟨b, (h (k b)).lt_of_ne (hk b).symm⟩

/-- **Breakdown of the classical balanced state** (Baker, Zhu and Rosenbaum 2020,
Methods, Theorem 1 and the remark after its proof). Let `W` be a real nonsingular
`n × n` matrix satisfying Dale's law, with every column nonzero and at least one
positive entry. Then the
set of purely excitatory stimuli `X` (all entries strictly positive) for which
the balanced rate vector `r = -W⁻¹ X` has a negative entry is infinite (hence
nonempty).

The positive-entry hypothesis forces `n ≥ 1` and guarantees an excitatory
column; nonsingularity gives every row a nonzero entry, which is what makes
each constructed `X` strictly positive.

Sources: C. Baker, V. Zhu, R. Rosenbaum, "Nonlinear stimulus representations
in neural circuits with approximate excitatory-inhibitory balance", PLoS
Computational Biology 16 (2020) e1008192, Methods (Theorem 1 and the remark after its
proof), https://doi.org/10.1371/journal.pcbi.1008192. -/
public theorem infinite_pos_stimulus_neg_rate
    (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (hdet : W.det ≠ 0)
    (hdale : DalesLaw W)
    (hcol : ∀ b, ∃ a, W a b ≠ 0)
    (hpos : ∃ a b, 0 < W a b) :
    Set.Infinite {X : Fin n → ℝ | (∀ a, 0 < X a) ∧ ∃ a, (-(W⁻¹ *ᵥ X)) a < 0} := by
  obtain ⟨v, hv, b, hb⟩ := exists_pos_mulVec hdet hdale hcol hpos
  refine Set.infinite_of_injOn_mapsTo (f := fun t : ℝ => t • (W *ᵥ v)) ?_ ?_ (Set.Ioi_infinite 0)
  · intro s _ t _ h
    exact mul_right_cancel₀ (hv b).ne' (congrFun h b)
  · intro t ht
    refine ⟨fun i => mul_pos ht (hv i), b, ?_⟩
    rw [mulVec_smul, mulVec_mulVec, W.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
    exact neg_lt_zero.mpr (mul_pos ht hb)

end WantedExt.Biology.Neuroscience.BalancedStateBreakdownWanted
