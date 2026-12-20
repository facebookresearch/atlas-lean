/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Constructing a Schmidt expansion from a chosen Gram eigenbasis

The positive eigenvalue slots of the supplied basis determine the output vectors: apply the
operator and divide by the positive square roots. Kernel directions contribute no terms.
-/

@[expose] public section

namespace LinearMap

/-- **Schmidt expansion from a prescribed Gram eigenbasis.** Let $T:E\to F$ be a linear map
between finite-dimensional real or complex inner product spaces. Suppose an orthonormal basis
$(b_i)$ of $E$ satisfies $T^*T b_i=s_i^2 b_i$ for nonnegative real numbers $s_i$.
For $s_i>0$ put $w_i=T b_i/s_i$. These $w_i$ form an orthonormal family in $F$, and
$Tx=\sum_{i:s_i>0}s_i\langle b_i,x\rangle w_i$ for every $x$, with the inner product linear
in its second argument.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024), §7E, proof of 7.70,
(7.71)–(7.73), p. 273 (https://linear.axler.net/LADR4e.pdf#page=287), constructs the orthonormal
image vectors and the expansion from a Gram eigenbasis with positive slots listed first. The
formulation for an arbitrary prescribed finite labeling, selecting positive slots, is derived
here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §3.3. -/
theorem schmidt_expansion_of_gram_eigenbasis {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [Fintype ι]
    (T : E →ₗ[𝕜] F) (b : OrthonormalBasis ι 𝕜 E) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hG : ∀ i, T.adjoint (T (b i)) = (s i : 𝕜) ^ 2 • b i) :
    let w (i : {i // 0 < s i}) := (s i : 𝕜)⁻¹ • T (b i)
    Orthonormal 𝕜 w ∧ ∀ x, T x = ∑ i : {i // 0 < s i}, ((s i : 𝕜) * inner 𝕜 (b i) x) • w i := by
  classical
  intro w
  have hgram (i j : ι) : inner 𝕜 (T (b i)) (T (b j)) = (s j : 𝕜) ^ 2 * inner 𝕜 (b i) (b j) := by
    rw [← adjoint_inner_right, hG, inner_smul_right]
  constructor
  · rw [orthonormal_iff_ite]
    intro i j
    simp only [w, inner_smul_left, inner_smul_right, hgram, map_inv₀, RCLike.conj_ofReal]
    by_cases hij : i = j
    · subst j
      have hi : (s i : 𝕜) ≠ 0 := by exact_mod_cast i.property.ne'
      simp [hi, pow_two]
    · simp [b.inner_eq_ite, hij, show (i : ι) ≠ j from fun h ↦ hij (Subtype.ext h)]
  · intro x
    let a (i : ι) := ((s i : 𝕜) * inner 𝕜 (b i) x) • ((s i : 𝕜)⁻¹ • T (b i))
    change T x = ∑ i : {i // 0 < s i}, a i
    rw [← Finset.sum_subtype (Finset.univ.filter fun i ↦ 0 < s i) (by simp) a, Finset.sum_filter]
    conv_lhs => rw [← b.sum_repr' x, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    by_cases hi : 0 < s i
    · have hne : (s i : 𝕜) ≠ 0 := by exact_mod_cast hi.ne'
      simp only [a, ite_eq_left hi, smul_smul]
      congr 1
      field_simp
    · have hz : s i = 0 := le_antisymm (le_of_not_gt hi) (hs i)
      have hzero : T (b i) = 0 := by simpa [hz] using hgram i i
      simp [hi, hzero]

end LinearMap
