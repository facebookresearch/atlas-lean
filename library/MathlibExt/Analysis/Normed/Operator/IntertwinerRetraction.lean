/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Intertwiners through a retraction pair

Let `S : Xd → X` and `R : X → Xd` be continuous linear maps with `S ∘ R = id`. For `B : X → X`, the maps
`A : Xd → Xd` with `S ∘ A = B ∘ S` are exactly `R ∘ B ∘ S + A₀` with `S ∘ A₀ = 0`.

## Main declarations

* `ContinuousLinearMap.comp_eq_comp_iff_eq_add_of_comp_eq_id`
-/

@[expose] public section

namespace ContinuousLinearMap

/-- If continuous linear maps `S`, `R`, `A`, `B` satisfy `S ∘ R = id`, then `S ∘ A = B ∘ S` if and
only if `A = R ∘ B ∘ S + A₀` for some continuous linear map `A₀` with `S ∘ A₀ = 0`. -/
theorem comp_eq_comp_iff_eq_add_of_comp_eq_id
    {𝕜 X Xd : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X]
    [NormedSpace 𝕜 X]
    [NormedAddCommGroup Xd]
    [NormedSpace 𝕜 Xd]
    (S : Xd →L[𝕜] X)
    (R : X →L[𝕜] Xd)
    (hSR : S.comp R = ContinuousLinearMap.id 𝕜 X)
    (B : X →L[𝕜] X) :
    ∀ A : Xd →L[𝕜] Xd,
      S.comp A = B.comp S ↔
        ∃ A₀ : Xd →L[𝕜] Xd,
          (∀ a : Xd, S (A₀ a) = 0) ∧
        A = R.comp (B.comp S) + A₀ := by
  have hSR_apply (x : X) : S (R x) = x := by
    calc
      S (R x) = (S.comp R) x := rfl
      _ = (ContinuousLinearMap.id 𝕜 X) x := by rw [hSR]
      _ = x := by simp
  intro A
  constructor
  · intro hA
    refine ⟨A - R.comp (B.comp S), ?_, ?_⟩
    · intro a
      have hA_apply : S (A a) = B (S a) := by
        calc
          S (A a) = (S.comp A) a := rfl
          _ = (B.comp S) a := by rw [hA]
          _ = B (S a) := rfl
      change S (A a - R (B (S a))) = 0
      rw [map_sub, hA_apply, hSR_apply, sub_self]
    · ext a
      change A a = R (B (S a)) + (A a - R (B (S a)))
      abel
  · rintro ⟨A₀, hA₀, hA⟩
    rw [hA]
    ext a
    change S (R (B (S a)) + A₀ a) = B (S a)
    rw [map_add, hSR_apply, hA₀ a, add_zero]

end ContinuousLinearMap
