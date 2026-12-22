/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import MathlibExt.Analysis.Complex.HartogsExtension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The reciprocal on a punctured coordinate axis has no holomorphic extension

On $U = \mathbb{C}^2 \setminus \{(0, 0)\}$ there is no holomorphic function $g$ with
$g(0, w) = -1/w$ for every $w \ne 0$.

## Main results

* `MathlibExt.SeveralComplexVariables.not_exists_differentiableAt_eq_neg_inv`: the
  obstruction.

## Implementation notes

The space $\mathbb{C}^2$ is `EuclideanSpace ℂ (Fin 2)`, with the Euclidean norm, and a point
$(z, w)$ is `!₂[z, w]`. A function on $U$ is a function on `EuclideanSpace ℂ (Fin 2)` whose value at
`0` is not used.

The proof applies Hartogs' extension theorem
(`MathlibExt.Analysis.Complex.HartogsWanted.hartogs_extension`) with the compact set `{0}`: such a
`g` would extend to a holomorphic, so continuous, function on $\mathbb{C}^2$, whereas
$w \cdot g(0, w) = -1$ for every $w \ne 0$.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§4.4, Example 4.4.3, p. 140; §4.3,
  Theorem 4.3.1, pp. 135–136) (not read; unverified)][lebl2026scv]
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.SeveralComplexVariables

/-- **The reciprocal on a punctured coordinate axis has no holomorphic extension to punctured
complex two-space.** Let $U = \mathbb{C}^2 \setminus \{(0, 0)\}$ with coordinates $(z, w)$.
There is no holomorphic function $g : U \to \mathbb{C}$ such that $g(0, w) = -1/w$ for every
$w \in \mathbb{C} \setminus \{0\}$. Here holomorphic means that at each $p \in U$ there is a
complex-linear map $L_p : \mathbb{C}^2 \to \mathbb{C}$ with
$g(p + h) - g(p) - L_p(h) = o(\lVert h \rVert)$ as $h \to 0$, where $\lVert \cdot \rVert$ is the
Euclidean norm.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§4.4, Example 4.4.3, the final step
of the proof, p. 140; §4.3, Theorem 4.3.1, pp. 135–136) (not read; unverified)][lebl2026scv]. -/
theorem not_exists_differentiableAt_eq_neg_inv :
    ¬ ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ,
      (∀ p : EuclideanSpace ℂ (Fin 2), p ≠ 0 → DifferentiableAt ℂ g p) ∧
      ∀ w : ℂ, w ≠ 0 → g !₂[0, w] = -1 / w := by
  rintro ⟨g, hg, hgw⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℂ (Fin 2)) := by
    rw [rank_real_of_complex, ← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have hconn : IsConnected ((Set.univ : Set (EuclideanSpace ℂ (Fin 2))) \ {0}) := by
    rw [← Set.compl_eq_univ_sdiff]
    exact isConnected_compl_singleton_of_one_lt_rank hrank 0
  obtain ⟨F, hF, hFg⟩ := MathlibExt.Analysis.Complex.HartogsWanted.hartogs_extension le_rfl
    isOpen_univ isConnected_univ isCompact_singleton (Set.subset_univ _) hconn
    (fun p hp ↦ (hg p hp.2).differentiableWithinAt)
  have hFc : Continuous F := (differentiableOn_univ.1 hF).continuous
  have hline : Continuous fun w : ℂ ↦ (!₂[0, w] : EuclideanSpace ℂ (Fin 2)) := by
    fun_prop
  have hne : ∀ w : ℂ, w ≠ 0 → (!₂[0, w] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := fun w hw h ↦
    hw (by simpa using congrArg (fun p : EuclideanSpace ℂ (Fin 2) ↦ p 1) h)
  have hc : Continuous fun w : ℂ ↦ w * F !₂[0, w] := by fun_prop
  have h0 : Tendsto (fun w : ℂ ↦ w * F !₂[0, w]) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h1 : Tendsto (fun w : ℂ ↦ w * F !₂[0, w]) (𝓝[≠] 0) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hFg ⟨Set.mem_univ _, hne w hw⟩, hgw w hw, mul_div_assoc', mul_neg_one, neg_div,
      div_self hw]
  exact one_ne_zero (neg_eq_zero.1 (tendsto_nhds_unique h1 h0))

end MathlibExt.SeveralComplexVariables
