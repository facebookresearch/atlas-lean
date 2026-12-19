/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Polynomial mapping of eigenvalues

Over an algebraically closed field, factor the polynomial minus a scalar into linear factors.
If its value at an operator kills a nonzero vector, not all the corresponding linear factors can
act injectively. This works without any dimension bound.

## Main results

* `Module.End.hasEigenvalue_aeval_iff`: the eigenvalues of a nonconstant polynomial in an operator
  are precisely the polynomial values at the eigenvalues of the operator.
-/

public section

open Polynomial

namespace Module.End

/-- **Eigenvalues of a polynomial in an operator.** Let $T$ be an endomorphism of a vector space
over an algebraically closed field $K$, and let $p$ be a nonconstant polynomial over $K$. A scalar
$a$ is an eigenvalue of $p(T)$ if and only if $p(r)=a$ for some eigenvalue $r$ of $T$. There is
no finite-dimensionality assumption.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5B, Exercise 4, p. 151](https://linear.axler.net/LADR4e.pdf#page=165), for complex vector spaces.
The extension to other algebraically closed fields is derived here. -/
theorem hasEigenvalue_aeval_iff {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V]
    [Module K V] (T : End K V) (p : K[X]) (hp : 0 < p.degree) (a : K) :
    HasEigenvalue (aeval T p) a ↔ ∃ r : K, T.HasEigenvalue r ∧ p.eval r = a := by
  constructor
  · intro ha
    by_contra! h
    let q := p - C a
    have hq : q ≠ 0 := sub_ne_zero.mpr fun he ↦ (not_lt_of_ge (he ▸ degree_C_le)) hp
    have hinj : Function.Injective (aeval T q) := by
      rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul]
      apply Function.Injective.comp (g := aeval T (C q.leadingCoeff))
      · rw [aeval_C]
        intro x y hxy
        apply smul_right_injective V (leadingCoeff_ne_zero.mpr hq)
        simpa only [Module.algebraMap_end_apply] using hxy
      · apply Multiset.prod_induction (fun f : K[X] ↦ Function.Injective (aeval T f))
        · intro f g hf hg
          rw [map_mul]
          exact hf.comp hg
        · intro x y hxy
          simpa only [map_one, one_apply_eq_self] using hxy
        · intro f hf
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hf
          have her : p.eval r = a := by
            simpa [q, IsRoot.def, sub_eq_zero] using (mem_roots hq).mp hr
          have hne : ¬ T.HasEigenvalue r := fun hr' ↦ h r hr' her
          rw [hasEigenvalue_iff, eigenspace_def, not_ne_iff] at hne
          rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
          exact LinearMap.ker_eq_bot.mp hne
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    apply hv.2
    apply hinj
    simp [q, Algebra.algebraMap_eq_smul_one, hv.apply_eq_smul]
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
    exact hasEigenvalue_of_hasEigenvector
      ⟨mem_eigenspace_iff.mpr (aeval_apply_of_hasEigenvector hv), hv.2⟩

end Module.End
