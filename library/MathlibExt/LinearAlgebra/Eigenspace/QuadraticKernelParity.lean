/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic.Linarith

/-!
# Parity of the kernel of a quadratic in a real operator

The kernel is invariant under the operator. If its dimension were odd, the restriction would
have a real eigenvalue, which would give a real root of the quadratic.

## Main results

* `Module.End.even_finrank_ker_quadratic_of_discrim_neg`: the kernel dimension is even when the
  discriminant of the monic quadratic is negative.
-/

public section

namespace Module.End

/-- **Even kernel dimension for a quadratic with negative discriminant.** For an endomorphism $T$
of a finite-dimensional real vector space and real scalars $b,c$ with $b^2<4c$, the kernel of
$T^2+bT+cI$ has even dimension over the reals.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5B, 5.33, p. 149](https://linear.axler.net/LADR4e.pdf#page=163). -/
theorem even_finrank_ker_quadratic_of_discrim_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (T : End ℝ V) (b c : ℝ) (h : b ^ 2 < 4 * c) :
    Even (finrank ℝ (LinearMap.ker (T ^ 2 + b • T + c • (1 : End ℝ V)))) := by
  let A := T ^ 2 + b • T + c • (1 : End ℝ V)
  have hc : Commute T A := ((Commute.self_pow T 2).add_right
    ((Commute.refl T).smul_right b)).add_right ((Commute.one_right T).smul_right c)
  have hker : A.ker ≤ A.ker.comap T := by
    intro x hx
    change A (T x) = 0
    calc
      A (T x) = T (A x) := LinearMap.congr_fun hc.symm.eq x
      _ = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero]
  let S : End ℝ A.ker := T.restrict hker
  by_contra hn
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := S.charpoly)
    (S.charpoly_natDegree.symm ▸ Nat.not_even_iff_odd.mp hn)
  obtain ⟨v, hv⟩ := ((S.hasEigenvalue_iff_isRoot_charpoly r).mpr hr).exists_hasEigenvector
  have he : T (v : V) = r • (v : V) := congrArg Subtype.val hv.apply_eq_smul
  have hv0 : (v : V) ≠ 0 := fun hz ↦ hv.2 (Subtype.ext hz)
  have hz : (r ^ 2 + b * r + c) • (v : V) = 0 := by
    simpa only [A, LinearMap.add_apply, LinearMap.smul_apply, pow_two, mul_apply_eq_comp,
      he, map_smul, smul_smul, add_smul, one_apply_eq_self] using LinearMap.mem_ker.mp v.property
  have hr0 := (smul_eq_zero.mp hz).resolve_right hv0
  nlinarith [sq_nonneg (2 * r + b)]

end Module.End
