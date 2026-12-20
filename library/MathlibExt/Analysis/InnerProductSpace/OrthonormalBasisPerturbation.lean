/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import MathlibExt.Analysis.InnerProductSpace.RieszBasisStability

/-!
# Orthonormal families close to a Hilbert basis

In a Hilbert space, an orthonormal family whose squared distances from a Hilbert basis are
summable with sum less than one is itself a Hilbert basis.
The same conclusion holds if the distances between corresponding vectors are summable with sum
less than one (`OrthonormalBasisPerturbation.exists_hilbertBasis_of_tsum_norm_sub_lt_one`).
-/

public section

open scoped InnerProductSpace

namespace OrthonormalBasisPerturbation

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- **An orthonormal family square-close to a Hilbert basis is a Hilbert basis.** Let $(e_i)$ be
a Hilbert basis of a Hilbert space and $(f_i)$ an orthonormal family with
$\sum_i\|e_i-f_i\|^2<1$. Then $(f_i)$ is a Hilbert basis.

Source: proved here, as a corollary of Paley–Wiener stability
(`isRieszBasis_of_tsum_norm_sq_lt_one`). See also R. F. Bass, *Real Analysis for Graduate Students*,
v5.0, Exercise 19.11, p. 216, hint p. 453 (not read; unverified). -/
theorem exists_hilbertBasis_of_tsum_norm_sub_sq_lt_one (e : HilbertBasis ι 𝕜 E) {f : ι → E}
    (hf : Orthonormal 𝕜 f) (hs : Summable fun i ↦ ‖e i - f i‖ ^ 2)
    (hlt : ∑' i, ‖e i - f i‖ ^ 2 < 1) : ∃ b : HilbertBasis ι 𝕜 E, ⇑b = f := by
  have hr :=
    MathlibExt.Analysis.InnerProductSpace.RieszBasisStability.isRieszBasis_of_tsum_norm_sq_lt_one
      e f (by simpa only [norm_sub_rev (f _) (e _)] using hs)
      (by simpa only [norm_sub_rev (f _) (e _)] using hlt)
  exact ⟨HilbertBasis.mk hf hr.dense_span.ge, HilbertBasis.coe_mk hf _⟩

/-- **An orthonormal family close to a Hilbert basis is a Hilbert basis.** Let $(e_i)$ be a
Hilbert basis of a Hilbert space and $(f_i)$ an orthonormal family with $\sum_i\|e_i-f_i\|<1$.
Then $(f_i)$ is a Hilbert basis.

Source: proved here, from the square-sum version. See also R. F. Bass, *Real Analysis for Graduate
Students*, v5.0, Exercise 19.11, p. 216, hint p. 453 (not read; unverified). -/
theorem exists_hilbertBasis_of_tsum_norm_sub_lt_one (e : HilbertBasis ι 𝕜 E) {f : ι → E}
    (hf : Orthonormal 𝕜 f) (hs : Summable fun i ↦ ‖e i - f i‖)
    (hlt : ∑' i, ‖e i - f i‖ < 1) : ∃ b : HilbertBasis ι 𝕜 E, ⇑b = f := by
  have hle1 : ∀ i, ‖e i - f i‖ ≤ 1 := fun i ↦
    (hs.le_tsum i fun j _ ↦ norm_nonneg _).trans hlt.le
  have hsq : ∀ i, ‖e i - f i‖ ^ 2 ≤ ‖e i - f i‖ := fun i ↦ by
    rw [sq]; exact mul_le_of_le_one_left (norm_nonneg _) (hle1 i)
  have hs2 : Summable fun i ↦ ‖e i - f i‖ ^ 2 :=
    hs.of_nonneg_of_le (fun _ ↦ by positivity) hsq
  exact exists_hilbertBasis_of_tsum_norm_sub_sq_lt_one e hf hs2
    ((hs2.tsum_le_tsum hsq hs).trans_lt hlt)

end OrthonormalBasisPerturbation
