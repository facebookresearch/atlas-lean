/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Recognizing a Schmidt decomposition

Given a finite rank-one expansion with positive coefficients and orthonormal families on both
sides, the coefficients are all the positive singular values, with their multiplicities.
The families need not be complete bases, and no ordering of the terms is assumed.
-/

@[expose] public section

namespace LinearMap

open Module

/-- **Recognition of a Schmidt decomposition.** Let $T:E\to F$ be a linear map between
finite-dimensional real or complex inner product spaces. Suppose that for every $v$ one has
$Tv=\sum_i s_i\langle e_i,v\rangle f_i$, where $i$ ranges over a finite index set, both families
$(e_i)$ and $(f_i)$ are orthonormal, each $s_i$ is positive, and the inner product is linear in
the second argument.
Then $e_i$ is an eigenvector of $T^*T$ for $s_i^2$. Every positive real number occurs equally
often among the $s_i$ and among the singular values of $T$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024),
§7E, Exercise 8(c)–(d), p. 278 (https://linear.axler.net/LADR4e.pdf#page=292), for a decreasing
list of positive coefficients in an orthonormal expansion. The count for each positive value
with arbitrary finite labels and no prescribed ordering is derived here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §3.3. -/
theorem hasEigenvector_and_card_singularValues_of_schmidt_expansion {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [Fintype ι]
    (T : E →ₗ[𝕜] F) {s : ι → ℝ} (hs : ∀ i, 0 < s i) {e : ι → E} {f : ι → F}
    (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f)
    (hT : ∀ v, T v = ∑ i, ((s i : 𝕜) * inner 𝕜 (e i) v) • f i) :
    (∀ i, End.HasEigenvector (T.adjoint ∘ₗ T) ((s i : 𝕜) ^ 2) (e i)) ∧
    ∀ t : ℝ, 0 < t → (Finset.univ.filter fun i ↦ s i = t).card =
      (Finset.univ.filter fun j : Fin (finrank 𝕜 E) ↦ T.singularValues j = t).card := by
  classical
  let G : End 𝕜 E := T.adjoint ∘ₗ T
  have ha (i : ι) : T.adjoint (f i) = (s i : 𝕜) • e i := by
    apply ext_inner_right 𝕜
    intro x
    rw [adjoint_inner_left, hT, hf.inner_right_fintype, inner_smul_left, RCLike.conj_ofReal]
  have hg (x : E) : G x = ∑ i, ((s i : 𝕜) ^ 2 * inner 𝕜 (e i) x) • e i := by
    change T.adjoint (T x) = _
    rw [hT, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, ha, smul_smul, pow_two, mul_right_comm, mul_assoc]
  have hvec (i : ι) : G.HasEigenvector ((s i : 𝕜) ^ 2) (e i) := by
    refine ⟨End.mem_eigenspace_iff.mpr ?_, he.ne_zero i⟩
    simp [hg, orthonormal_iff_ite.mp he]
  refine ⟨hvec, fun t ht ↦ ?_⟩
  let J := Finset.univ.filter fun i ↦ s i = t
  have hspace : G.eigenspace ((t : 𝕜) ^ 2) = Submodule.span 𝕜 (Set.range fun i : J ↦ e i) := by
    apply le_antisymm
    · intro x hx
      have hx' := End.mem_eigenspace_iff.mp hx
      have hn : (t : 𝕜) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht.ne')
      apply (Submodule.smul_mem_iff _ hn).mp
      rw [← hx', hg]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : s i = t
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, by simp [J, hi]⟩, rfl⟩)
      · have hc := congrArg (inner 𝕜 (e i)) hx'
        rw [hg, he.inner_right_fintype, inner_smul_right] at hc
        have hne : (s i : 𝕜) ^ 2 ≠ (t : 𝕜) ^ 2 := by
          exact_mod_cast fun h ↦ hi ((sq_eq_sq₀ (hs i).le ht.le).mp h)
        have hz := (mul_eq_mul_right_iff.mp hc).resolve_left hne
        simp [hz]
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hi : s i = t := (Finset.mem_filter.mp i.property).2
      rw [← hi]
      exact (hvec i).1
  have hind : LinearIndependent 𝕜 (fun i : J ↦ e i) :=
    he.linearIndependent.comp (fun i : J ↦ (i : ι)) Subtype.val_injective
  have hcount := T.isSymmetric_adjoint_comp_self.card_filter_eigenvalues_eq rfl ((t : 𝕜) ^ 2)
  change _ = finrank 𝕜 (G.eigenspace ((t : 𝕜) ^ 2)) at hcount
  rw [hspace, finrank_span_eq_card hind, Fintype.card_coe] at hcount
  refine hcount.symm.trans (congrArg Finset.card ?_)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← T.sq_singularValues_fin]
  norm_cast
  exact sq_eq_sq₀ (T.singularValues_nonneg _) ht.le

end LinearMap
