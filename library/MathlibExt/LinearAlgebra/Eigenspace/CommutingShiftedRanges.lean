/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathlibExt.LinearAlgebra.Eigenspace.CommonEigenvector

/-!
# Two shifted ranges with proper sum

A common eigenfunctional of commuting operators on the dual annihilates both ranges after
subtracting the corresponding scalar operators.

## Main results

* `Commute.exists_sup_range_sub_smul_ne_top`: for commuting operators on a nonzero
  finite-dimensional vector space over an algebraically closed field, two scalar shifts have
  ranges whose sum is a proper subspace.
-/

public section

open Module

namespace Commute

/-- **Scalar shifts of commuting operators with nonspanning ranges.** Let $S$ and $T$ commute on
a nonzero finite-dimensional vector space $V$ over an algebraically closed field $K$. There are
scalars $a,b\in K$ such that the sum of the ranges of $S-aI$ and $T-bI$, where $I$ is the
identity of $V$, is a proper subspace of $V$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5E, Exercise 6, p. 180](https://linear.axler.net/LADR4e.pdf#page=194), for complex vector spaces.
The extension to other algebraically closed fields is derived here. -/
theorem exists_sup_range_sub_smul_ne_top {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    {S T : End K V} (h : Commute S T) :
    ∃ a b : K, LinearMap.range (S - a • 1) ⊔ LinearMap.range (T - b • 1) ≠ ⊤ := by
  have hd : Commute S.dualMap T.dualMap := congrArg LinearMap.dualMap h.symm.eq
  let F : Bool → End K (Dual K V) := fun i ↦ if i then T.dualMap else S.dualMap
  have hc (i j : Bool) : Commute (F i) (F j) := by
    cases i <;> cases j <;> first | exact Commute.refl _ | exact hd | exact hd.symm
  obtain ⟨χ, f, hf, hχ⟩ := End.exists_common_eigenvector_of_commute F hc
  have hker (A : End K V) (a : K) (ha : A.dualMap f = a • f) :
      LinearMap.range (A - a • 1) ≤ f.ker := by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    simpa [sub_eq_zero] using LinearMap.congr_fun ha x
  refine ⟨χ false, χ true, ne_top_of_le_ne_top (LinearMap.ker_eq_top.not.mpr hf) ?_⟩
  exact sup_le (hker S _ (hχ false)) (hker T _ (hχ true))

end Commute
