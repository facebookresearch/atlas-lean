/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A late increase in nullity bounds the number of distinct eigenvalues -/

open Module LinearMap

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma nullity_ge_of_kernel_growth (T : End K V) (k : ℕ)
    (hg : ker (T ^ k) ≠ ker (T ^ (k + 1))) : k + 1 ≤ finrank K (ker (T ^ (k + 1))) := by
  have strict (j : ℕ) (hj : j ≤ k) : ker (T ^ j) < ker (T ^ (j + 1)) := by
    apply lt_of_le_of_ne
    · rw [pow_succ']; exact ker_le_ker_comp _ _
    · intro he
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact hg ((ker_pow_constant he a).symm.trans
        (by simpa [Nat.add_assoc] using ker_pow_constant he (a + 1)))
  have bound (j : ℕ) (hj : j ≤ k + 1) : j ≤ finrank K (ker (T ^ j)) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (strict j (by omega)))
  exact bound _ le_rfl

private lemma card_nonzero_eigenvalues_le_range (T : End K V) (k : ℕ) :
    Nat.card {μ : T.Eigenvalues // μ.val ≠ 0} ≤ finrank K (range (T ^ k)) := by
  classical
  let J := {μ : T.Eigenvalues // μ.val ≠ 0}
  choose v hv using fun i : J =>
    HasEigenvalue.exists_hasEigenvector (f := T) (μ := i.val.val) i.val.property
  have hm (i : J) : v i ∈ range (T ^ k) := by
    refine ⟨(i.val.val ^ k)⁻¹ • v i, ?_⟩
    rw [map_smul, (hv i).pow_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ i.property), one_smul]
  let u (i : J) : range (T ^ k) := ⟨v i, hm i⟩
  have hu : LinearIndependent K u := LinearIndependent.of_comp (range (T ^ k)).subtype <|
    T.eigenvectors_linearIndependent' (fun i : J => i.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) v hv
  simpa only [Nat.card_eq_fintype_card] using hu.fintype_card_le_finrank

/-- **Late kernel growth leaves at most two distinct eigenvalues.**
Let $T$ act on an $n$-dimensional vector space over a field, with $n\ge 2$. If the kernels of
$T^{n-2}$ and $T^{n-1}$ differ, then $T$ has at most two distinct eigenvalues in the field.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§8B, Exercise 4, p. 316](https://linear.axler.net/LADR4e.pdf#page=330), for real or complex
spaces of dimension at least two. The extension to arbitrary fields is derived here. -/
public theorem card_eigenvalues_le_two_of_kernel_growth (T : End K V) (hn : 2 ≤ finrank K V)
    (hg : ker (T ^ (finrank K V - 2)) ≠ ker (T ^ (finrank K V - 1))) :
    Fintype.card T.Eigenvalues ≤ 2 := by
  classical
  let k := finrank K V - 2
  have hk : finrank K V - 1 = k + 1 := by dsimp [k]; omega
  rw [hk] at hg
  have lower := nullity_ge_of_kernel_growth T k hg
  have dimsum := finrank_range_add_finrank_ker (T ^ (k + 1))
  have hdim : finrank K V = k + 2 := by dsimp [k]; omega
  have bound := card_nonzero_eigenvalues_le_range T (k + 1)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl] at bound
  have hz : Fintype.card {μ : T.Eigenvalues // μ.val = 0} ≤ 1 := by
    apply Fintype.card_le_one_iff_subsingleton.mpr
    exact ⟨fun a b => Subtype.ext (Subtype.ext (a.property.trans b.property.symm))⟩
  omega

end Module.End
