/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Factoring through a map with a smaller kernel, with rank control

Let `A, B : V → W` be linear maps over a field with `ker B ≤ ker A`. Then `A = X ∘ B` for some
endomorphism `X` of `W` whose range is exactly the range of `A`, so `rank X = rank A`. One takes
`X = A ∘ s ∘ P`, where `P : W → range B` is a left inverse of the inclusion and `s` is a right
inverse of `B : V → range B`.
-/

@[expose] public section

namespace LinearMap

/-- Over a field `K`, if `ker B ≤ ker A`, then `A = X ∘ B` for an endomorphism `X` with
`finrank (range X) = finrank (range A)`. The constructed witness has `range X = range A`;
only the finrank equality is stated publicly. -/
theorem exists_eq_comp_finrank_range_eq_of_ker_le
    {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (A B : V →ₗ[K] W)
    (h : LinearMap.ker B ≤ LinearMap.ker A) :
    ∃ X : W →ₗ[K] W,
      A = X.comp B ∧
        Module.finrank K (LinearMap.range X) =
          Module.finrank K (LinearMap.range A) := by
  let i : LinearMap.range B →ₗ[K] W := (LinearMap.range B).subtype
  have hi : Function.Injective i := by
    intro x y hxy
    apply Subtype.ext
    simpa [i] using hxy
  have hi0 : LinearMap.ker i = ⊥ :=
    LinearMap.ker_eq_bot.mpr hi
  obtain ⟨P, hP⟩ :=
    LinearMap.exists_leftInverse_of_injective (f := i) hi0
  let b : V →ₗ[K] LinearMap.range B := B.rangeRestrict
  have hb : Function.Surjective b := by
    rintro ⟨w, ⟨v, hv⟩⟩
    refine ⟨v, ?_⟩
    apply Subtype.ext
    simpa [b] using hv
  have hb0 : LinearMap.range b = ⊤ :=
    LinearMap.range_eq_top.mpr hb
  obtain ⟨s, hs⟩ :=
    LinearMap.exists_rightInverse_of_surjective (f := b) hb0
  let X : W →ₗ[K] W := A.comp (s.comp P)
  have hfactor : A = X.comp B := by
    ext v
    change A v = A (s (P (B v)))
    have hpv : P (B v) = b v := by
      have hp :=
        congrArg
          (fun f : LinearMap.range B →ₗ[K] LinearMap.range B => f (b v))
          hP
      simpa [i, b] using hp
    have hbsv : B (s (b v)) = B v := by
      have hs' :=
        congrArg
          (fun f : LinearMap.range B →ₗ[K] LinearMap.range B => f (b v))
          hs
      have hs'' : b (s (b v)) = b v := by
        simpa using hs'
      exact congrArg (fun z : LinearMap.range B => (z : W)) hs''
    have hk : s (b v) - v ∈ LinearMap.ker B := by
      change B (s (b v) - v) = 0
      simp only [map_sub, hbsv, sub_self]
    have ha0 := h hk
    change A (s (b v) - v) = 0 at ha0
    have hav : A (s (b v)) = A v := by
      apply sub_eq_zero.mp
      simpa only [map_sub] using ha0
    rw [hpv]
    exact hav.symm
  have hrange : LinearMap.range X = LinearMap.range A := by
    apply le_antisymm
    · rintro w ⟨y, rfl⟩
      exact ⟨s (P y), rfl⟩
    · rintro w ⟨v, rfl⟩
      refine ⟨B v, ?_⟩
      have hf :=
        congrArg (fun f : V →ₗ[K] W => f v) hfactor
      simpa using hf.symm
  refine ⟨X, hfactor, ?_⟩
  rw [hrange]
end LinearMap
