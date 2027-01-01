/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
public import MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator
import Mathlib.Topology.Instances.Int

/-!
# Compactness of a bilateral weighted shift

The forward weighted shift on `ℓ²(ℤ, ℂ)` with bounded weights `w`, the bilateral forward shift
composed with diagonal multiplication by `w`, is compact if and only if both tails of the weights
tend to zero.
-/

public section

namespace MathlibExt.Analysis.InnerProductSpace.BilateralWeightedShiftCompact

open Filter Topology Set
open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
open MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator

/-- **Compactness of a bilateral weighted shift.** Let $(w_j)_{j \in \mathbb{Z}}$ be a bounded
sequence of complex numbers and let $T$ be the forward weighted shift on
$\ell^2(\mathbb{Z}; \mathbb{C})$, given by $(Tx)_{j+1} = w_j x_j$ for every $j \in \mathbb{Z}$: the
bilateral forward shift (`bilateralShiftCLM`) composed with diagonal multiplication by $w$
(`diagonalCLM`). Then $T$ is a compact operator (`IsCompactOperator`, which for a linear map
between normed spaces says that the image of the unit ball has compact closure, by
`isCompactOperator_iff_isCompact_closure_image_ball`) if and only if both tails of the weights
tend to zero, $\lim_{n \to \infty} w_{-n} = 0$ and $\lim_{n \to \infty} w_n = 0$;
equivalently, for each $\varepsilon > 0$ only finitely many integers $j$ satisfy
$|w_j| \ge \varepsilon$.

Derived from main's `bilateralBackward_comp_bilateralShift` and `isCompactOperator_diagonalCLM_iff`
and Mathlib's `Int.cofinite_eq`.

Source: as stated on the repository page `graph/roadmap/Analysis/operator-theory/`
`shift-toeplitz-hankel/bilateral-shift/compactness-of-a-bilateral-weighted-shift.md`, which credits
[Emma D’Aniello and Martina Maiuriello, *On the spectrum of weighted shifts* (Definition 2.2.1,
pp. 4–5, and Proposition 2.2.7, p. 7, bilateral case with $p=2$)][daniello2023weightedshifts]
(not read; unverified). -/
theorem isCompactOperator_bilateralShiftCLM_comp_diagonalCLM_iff {w : ℤ → ℂ}
    (hw : ∃ C, ∀ j, ‖w j‖ ≤ C) :
    (IsCompactOperator (bilateralShiftCLM ∘L diagonalCLM w hw) ↔
      Tendsto (fun n : ℕ => w (-(n : ℤ))) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => w (n : ℤ)) atTop (𝓝 0)) ∧
    (IsCompactOperator (bilateralShiftCLM ∘L diagonalCLM w hw) ↔
      ∀ ε > 0, {j : ℤ | ε ≤ ‖w j‖}.Finite) := by
  have hT : IsCompactOperator (bilateralShiftCLM ∘L diagonalCLM w hw) ↔
      Tendsto w cofinite (𝓝 0) := by
    rw [← isCompactOperator_diagonalCLM_iff hw]
    refine ⟨fun h => ?_, fun h => h.clm_comp bilateralShiftCLM⟩
    have hc := h.clm_comp (bilateralBackwardCLM (𝕜 := ℂ))
    rwa [← ContinuousLinearMap.coe_comp, ← ContinuousLinearMap.comp_assoc,
      bilateralBackward_comp_bilateralShift, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp] at hc
  have hfin : Tendsto w cofinite (𝓝 0) ↔ ∀ ε > 0, {j : ℤ | ε ≤ ‖w j‖}.Finite := by
    simp only [Metric.tendsto_nhds, dist_zero_right, eventually_cofinite, not_lt]
  have htails : Tendsto w cofinite (𝓝 0) ↔
      Tendsto (fun n : ℕ => w (-(n : ℤ))) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => w (n : ℤ)) atTop (𝓝 0) := by
    rw [Int.cofinite_eq, tendsto_sup, ← map_neg_atTop, ← Nat.map_cast_int_atTop, map_map,
      tendsto_map'_iff, tendsto_map'_iff]
    rfl
  exact ⟨hT.trans htails, hT.trans hfin⟩

end MathlibExt.Analysis.InnerProductSpace.BilateralWeightedShiftCompact
