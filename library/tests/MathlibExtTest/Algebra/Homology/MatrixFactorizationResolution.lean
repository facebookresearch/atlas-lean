/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.MatrixFactorizationResolution
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! # The two rank-one factorizations of the polynomial variable -/

open Polynomial MatrixFactorization
open scoped Pointwise

namespace MatrixFactorizationTests

local notation "S" => ℚ[X]
local notation "R" => S ⧸ Ideal.span {(X : S)}
local notation "B" => QuotSMulTop (X : S) S

/-- If $g$ multiplies by $X$, the class of one has nonzero image in the coresolution. -/
example :
    let g := LinearMap.lsmul S S X
    let M := S ⧸ g.range
    ∃ (_ : Module R M), ∃ ι : M →ₗ[R] B, Function.Injective ι ∧ ι (g.range.mkQ 1) ≠ 0 := by
  intro g M
  obtain ⟨_, _, _, _, _, modM, _, ι, _, _, _, hi, _, _, _, inj, _⟩ :=
    periodic_resolution ℚ (X : S) rfl (LinearMap.id : S →ₗ[S] S) g
      (fun _ => rfl) (fun _ => rfl)
  refine ⟨modM, ι, inj, ?_⟩
  rw [hi, LinearMap.id_apply, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists]
  rintro ⟨p, _, hp⟩
  exact Polynomial.not_isUnit_X (isUnit_of_dvd_one ⟨p, hp.symm⟩)

/-- Swapping the factors gives the identity out of odd degrees, a zero even differential,
and a surjective zero augmentation. -/
example :
    let g := (LinearMap.id : S →ₗ[S] S)
    let M := S ⧸ g.range
    ∃ (_ : Module R M), ∃ (π : B →ₗ[R] M) (u v : B →ₗ[R] B),
      v = LinearMap.id ∧ u = 0 ∧ π = 0 ∧ Function.Surjective π ∧
      Function.Exact u v ∧ Function.Exact v u := by
  intro g M
  obtain ⟨_, _, _, _, _, modM, _, ι, π, u, v, _, _, _, hv, _, _, vp, onto, splice, uv, vu⟩ :=
    periodic_resolution ℚ (X : S) rfl (LinearMap.lsmul S S X) g (fun _ => rfl) (fun _ => rfl)
  have hid : v = LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := (X • (⊤ : Submodule S S)).mkQ_surjective z
    exact hv x
  have hπ : π = 0 := by simpa [hid] using vp.linearMap_comp_eq_zero
  refine ⟨modM, π, u, v, hid, ?_, hπ, onto, uv, vu⟩
  rw [← splice, hπ, LinearMap.comp_zero]

end MatrixFactorizationTests
