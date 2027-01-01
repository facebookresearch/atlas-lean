/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import MathlibExt.GroupTheory.KourovkaNotebookShared

/-!
# Right-iterated restricted wreath products

For groups `A₁, …, A_k` with `k ≥ 2`, the right-iterated restricted wreath product
`IWP_R(A_k, …, A₁)` is `A₂ ≀ A₁` for two groups and `A_k ≀ IWP_R(A_{k-1}, …, A₁)` for more, where
`B ≀ A` is the restricted wreath product with base group the finitely supported functions
`A → B` and acting group `A`.

## Main definitions

* `MathlibExt.GroupTheory.rightIteratedRestrictedWreath`: the right-iterated restricted wreath
  product of a family of `k + 2` groups.

## References

* O. Kharlampovich and A. Miasnikov, *The Diophantine problem in iterated wreath products of free
  abelian groups is undecidable*, International Journal of Algebra and Computation (2026)
  (not read; unverified); read in arXiv:2502.09442v1, whose numbering and pages are cited.
-/

public section

namespace MathlibExt.GroupTheory

open CategoryTheory MathlibExt.GroupTheory.KourovkaNotebookShared

universe u

/-- **Right-iterated restricted wreath product (Kharlampovich and Miasnikov).** For a family of
`k + 2` groups `A 0, …, A (k + 1)`, standing for `A₁, …, A_{k+2}`, the right-iterated restricted
wreath product `IWP_R(A_{k+2}, …, A₁)` is defined by induction on `k`: for `k = 0` it is the
restricted wreath product `A 1 ≀ A 0`, with base group the finitely supported functions from
`A 0` to `A 1`; and for `k + 1` it is the restricted wreath product of `A (k + 2)` with the
right-iterated restricted wreath product of `A 0, …, A (k + 1)`, the latter as acting group.

Source: O. Kharlampovich and A. Miasnikov, *The Diophantine problem in iterated wreath products
of free abelian groups is undecidable*, International Journal of Algebra and Computation (2026)
(not read; unverified); read in arXiv:2502.09442v1, §4.3, the definition before Theorem 4.3,
p. 13. -/
def rightIteratedRestrictedWreath : (k : ℕ) → (Fin (k + 2) → GrpCat.{u}) → GrpCat.{u}
  | 0, A => GrpCat.of (restrictedWreath (A 1) (A 0))
  | k + 1, A => GrpCat.of (restrictedWreath (A (Fin.last (k + 2)))
      (rightIteratedRestrictedWreath k fun i => A i.castSucc))

/-- **Right-iterated restricted wreath product of two groups.** For a family `A` of two groups,
the right-iterated restricted wreath product is the restricted wreath product `A 1 ≀ A 0`.

Source: derived here. -/
theorem rightIteratedRestrictedWreath_zero (A : Fin 2 → GrpCat.{u}) :
    rightIteratedRestrictedWreath 0 A = GrpCat.of (restrictedWreath (A 1) (A 0)) := by
  rw [rightIteratedRestrictedWreath]

/-- **Right-iterated restricted wreath product of `k + 3` groups.** For a family `A` of `k + 3`
groups, the right-iterated restricted wreath product is the restricted wreath product of the last
group `A (k + 2)` with the right-iterated restricted wreath product of the first `k + 2` groups.

Source: derived here. -/
theorem rightIteratedRestrictedWreath_succ (k : ℕ) (A : Fin (k + 3) → GrpCat.{u}) :
    rightIteratedRestrictedWreath (k + 1) A =
      GrpCat.of (restrictedWreath (A (Fin.last (k + 2)))
        (rightIteratedRestrictedWreath k fun i => A i.castSucc)) := by
  rw [rightIteratedRestrictedWreath]

end MathlibExt.GroupTheory
