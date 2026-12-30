/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicRatioChart
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Generic components from universal solutions

For a domain-valued solution `i` of two equations with `i t ≠ 0`, test generic reducedness of its
kernel by factoring all solutions with `t` invertible through `i`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Suppose a domain-valued solution `i` satisfies `i t ≠ 0` and every solution with `t` invertible
factors through `i`. Then `ker i` satisfies `GenericComponent` for the two equations. -/
theorem generic_from_lift {p q t : A} (i : A →ₐ[k] B) (hp : i p = 0) (hq : i q = 0)
    [IsDomain B] (ht : i t ≠ 0)
    (hl : ∀ (R : Type) [_r : CommRing R] [_a : Algebra k R] (j : A →ₐ[k] R),
      j p = 0 → j q = 0 → IsUnit (j t) → ∃ f : B →ₐ[k] R, f.comp i = j) :
    GenericComponent p q (RingHom.ker i) := by
  let I := Ideal.span ({p,q} : Set A)
  let π := Ideal.Quotient.mkₐ k I
  let R := Localization.Away (π t)
  let ι := IsScalarTower.toAlgHom k (A ⧸ I) R
  have hp' : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hq' : π q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  obtain ⟨f, hf⟩ := hl R (ι.comp π) (by rw [AlgHom.comp_apply, hp', map_zero])
    (by rw [AlgHom.comp_apply, hq', map_zero]) (IsLocalization.Away.algebraMap_isUnit (π t))
  refine ⟨Ideal.span_le.mpr (Set.pair_subset_iff.mpr ⟨hp, hq⟩), ?_⟩
  intro a ha
  have he : algebraMap (A ⧸ I) R (π a) = 0 := by
    change (ι.comp π) a = 0
    rw [← hf, AlgHom.comp_apply, show i a = 0 from ha, map_zero]
  obtain ⟨⟨b, n, rfl⟩, hb⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (π t)) R _).mp he
  refine ⟨t ^ n, ?_, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  · change i (t ^ n) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ ht
  · change π (t ^ n * a) = 0
    rw [map_mul, map_pow]
    exact hb

/-- Without inverting any elements, the kernel of the universal solution is the whole ideal. -/
theorem kernel_from_lift {p q : A} (i : A →ₐ[k] B) (hp : i p = 0) (hq : i q = 0)
    (hl : ∀ (R : Type) [_r : CommRing R] [_a : Algebra k R] (j : A →ₐ[k] R),
      j p = 0 → j q = 0 → ∃ f : B →ₐ[k] R, f.comp i = j) :
    Ideal.span {p, q} = RingHom.ker i := by
  let I := Ideal.span ({p,q} : Set A)
  let π := Ideal.Quotient.mkₐ k I
  have hp' : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hq' : π q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  obtain ⟨f, hf⟩ := hl _ π hp' hq'
  refine le_antisymm (Ideal.span_le.mpr (Set.pair_subset_iff.mpr ⟨hp, hq⟩)) ?_
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π x = 0
  rw [← hf, AlgHom.comp_apply, show i x = 0 from hx, map_zero]

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal
