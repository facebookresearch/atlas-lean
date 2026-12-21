/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Orthonormal Hamel bases and the converse of Parseval's identity

Two facts about orthonormal families in a Hilbert space.

* An infinite-dimensional Hilbert space has no algebraic (Hamel) basis that is orthonormal: the
  sum $\sum_n 2^{-n}e_{k_n}$ over infinitely many basis vectors has infinitely many nonzero
  coordinates.
* An orthonormal family for which Parseval's identity holds for every vector is an orthonormal
  basis, since only the zero vector is orthogonal to all of its members.
-/

public section

open RCLike Submodule

namespace OrthonormalHamelBasis

variable {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- **An infinite-dimensional Hilbert space has no orthonormal Hamel basis.** Let $V$ be an
infinite-dimensional Hilbert space over $\mathbb R$ or $\mathbb C$. Then no basis of $V$ in the
sense of linear algebra is an orthonormal family.

Source: posed as Exercise 9 in Section 8C of Sheldon Axler, *Measure, Integration & Real Analysis*,
GTM 282, 2020 edition, p. 251 (not read; unverified). The proof is derived here. -/
theorem not_orthonormal_basis [CompleteSpace V] (hV : ¬ FiniteDimensional 𝕜 V)
    (b : Module.Basis ι 𝕜 V) : ¬ Orthonormal 𝕜 b := by
  classical
  intro hb
  have hinf : Infinite ι := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hV (Module.Finite.of_basis b)
  let g := Infinite.natEmbedding ι
  let c : ℕ → 𝕜 := fun n ↦ (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜)
  have hs : Summable fun n ↦ c n • b (g n) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num))
      fun n ↦ ?_
    rw [norm_smul, hb.1, mul_one, norm_ofReal, abs_of_nonneg (by positivity)]
  set f := ∑' n, c n • b (g n) with hf
  -- every coordinate `⟪b (g m), f⟫` is `2⁻ᵐ`
  have hcoord : ∀ m, ⟪b (g m), f⟫ = c m := by
    intro m
    have h := (innerSL 𝕜 (b (g m))).hasSum hs.hasSum
    simp only [innerSL_apply_apply, inner_smul_right] at h
    have h' : HasSum (fun n ↦ c n * ⟪b (g m), b (g n)⟫) (c m) := by
      convert hasSum_ite_eq m (c m) using 1
      funext n
      rw [orthonormal_iff_ite.mp hb]
      by_cases hnm : n = m
      · subst hnm; simp
      · have : g m ≠ g n := fun h ↦ hnm (g.injective h).symm
        simp [this, hnm]
    exact h.unique h'
  -- but `f` has finitely many nonzero coordinates in the basis `b`
  have hrepr : ∀ i, ⟪b i, f⟫ = b.repr f i := by
    intro i
    conv_lhs => rw [← b.linearCombination_repr f]
    exact hb.inner_right_finsupp _ i
  have hsupp : ∀ m, g m ∈ (b.repr f).support := by
    intro m
    rw [Finsupp.mem_support_iff, ← hrepr, hcoord]
    exact ofReal_ne_zero.mpr (by positivity)
  exact Set.infinite_range_of_injective g.injective
    ((b.repr f).support.finite_toSet.subset (Set.range_subset_iff.mpr hsupp))

/-- **The converse of Parseval's identity.** Let $(e_k)_{k\in\Gamma}$ be an orthonormal family in
a Hilbert space $V$ over $\mathbb R$ or $\mathbb C$ such that
$\|f\|^2=\sum_{k\in\Gamma}|\langle f,e_k\rangle|^2$ for every $f\in V$. Then $(e_k)$ is an
orthonormal basis of $V$: there is a Hilbert basis of $V$ whose vectors are the $e_k$.

Source: posed as Exercise 12 in Section 8C of Sheldon Axler, *Measure, Integration & Real Analysis*,
GTM 282, 2020 edition, p. 252 (not read; unverified). The proof is derived here. -/
theorem exists_hilbertBasis_of_parseval [CompleteSpace V] {e : ι → V} (he : Orthonormal 𝕜 e)
    (hpar : ∀ f : V, ‖f‖ ^ 2 = ∑' k, ‖⟪f, e k⟫‖ ^ 2) :
    ∃ b : HilbertBasis ι 𝕜 V, ⇑b = e := by
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot he ?_, HilbertBasis.coe_mkOfOrthogonalEqBot he _⟩
  rw [eq_bot_iff]
  intro f hf
  rw [mem_orthogonal'] at hf
  have h0 : ∀ k, ⟪f, e k⟫ = 0 := fun k ↦ hf (e k) (subset_span (Set.mem_range_self k))
  have := hpar f
  simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero] at this
  exact (mem_bot 𝕜).mpr (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))

end OrthonormalHamelBasis
