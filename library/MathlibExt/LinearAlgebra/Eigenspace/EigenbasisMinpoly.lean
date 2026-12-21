/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.Basic
import MathlibExt.LinearAlgebra.KernelsLemma

/-!
# The minimal polynomial criterion for diagonalizability

An eigenbasis supplies an annihilating polynomial with distinct linear factors. Conversely,
the kernels lemma applied to these factors writes the whole space as a sum of eigenspaces.
-/

@[expose] public section

open Polynomial MathlibExt.LinearAlgebra.KernelsLemmaWanted
namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Minimal polynomial criterion for an eigenbasis.** An endomorphism $T$ of a finite-dimensional
vector space $V$ over a field $K$ has a basis of eigenvectors if and only if there is a finite
set $s$ of scalars for which its minimal polynomial is $\prod_{a\in s}(X-a)$. The empty product
is $1$.

Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, 5.62, p. 169](https://linear.axler.net/LADR4e.pdf#page=183), with diagonalizability in the
form of a basis of eigenvectors from
[5.55(a)–(b), p. 165](https://linear.axler.net/LADR4e.pdf#page=179), for finite-dimensional real
or complex vector spaces. The extension to arbitrary fields is derived here. -/
theorem exists_eigenbasis_iff_minpoly_eq_prod_X_sub_C (T : End K V) :
    (∃ (b : Basis (Fin (finrank K V)) K V) (μ : Fin (finrank K V) → K),
      ∀ i, T.HasEigenvector (μ i) (b i)) ↔
    ∃ s : Finset K, minpoly K T = ∏ a ∈ s, (X - C a) := by
  classical
  constructor
  · rintro ⟨b, μ, hb⟩
    let s := Finset.univ.image μ
    refine ⟨s, eq_of_monic_of_associated (minpoly.monic (LinearMap.isIntegral T))
      (monic_prod_X_sub_C id s) (associated_of_dvd_dvd (minpoly.dvd K T ?_) ?_)⟩
    · apply b.ext
      intro i
      rw [aeval_apply_of_hasEigenvector (hb i), eval_prod]
      have hmem : μ i ∈ s := Finset.mem_image_of_mem μ (Finset.mem_univ i)
      rw [Finset.prod_eq_zero hmem (by simp), zero_smul, LinearMap.zero_apply]
    · refine Finset.prod_dvd_of_coprime
        ((pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _) (fun a ha ↦ ?_)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact dvd_iff_isRoot.mpr (isRoot_of_hasEigenvalue (hasEigenvalue_of_hasEigenvector (hb i)))
  · rintro ⟨s, hs⟩
    have hsum := iSup_ker_aeval_eq_ker_aeval_prod_of_pairwise_isCoprime
      T (fun a : K ↦ X - C a) (pairwise_coprime_X_sub_C Function.injective_id) s
    rw [← hs, minpoly.aeval, LinearMap.ker_zero] at hsum
    have htop : ⨆ a : K, T.eigenspace a = ⊤ := by
      apply top_unique
      rw [← hsum]
      refine iSup_le fun a ↦ iSup_le fun _ ↦ ?_
      apply le_trans _ (le_iSup T.eigenspace a)
      simp [eigenspace_def, Algebra.algebraMap_eq_smul_one]
    have hI := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      T.eigenspaces_iSupIndep htop
    let bs := fun a : K ↦ Module.Free.chooseBasis K (T.eigenspace a)
    let b := hI.collectedBasis bs
    let e := b.indexEquiv (finBasis K V)
    refine ⟨b.reindex e, fun i ↦ (e.symm i).1, fun i ↦ ⟨?_, (b.reindex e).ne_zero i⟩⟩
    rw [Basis.reindex_apply]
    exact hI.collectedBasis_mem bs (e.symm i)

end Module.End
