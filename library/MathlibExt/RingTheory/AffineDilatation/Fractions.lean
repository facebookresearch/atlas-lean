/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.AffineDilatation

/-!
# Fractions in an affine dilatation ring

For an ideal `I` of a commutative ring `A`, an element `a : A`, `n : ℕ` and `x ∈ I ^ n`, the
fraction `x / a ^ n` of the localization away from `a` lies in the affine dilatation ring
`A[I/a]` (`AffineDilatation.divPowElem`). When `a ∈ I` these fractions are all of `A[I/a]`, and
two of them are equal exactly when a power of `a` kills the difference of the cross-multiplied
numerators (`AffineDilatation.exists_eq_divPowElem_and_divPowElem_eq_iff`).

## References

* [The Stacks project authors, *The Stacks Project* (Section 10.70, Tag 052Q)][stacks-project]
-/

@[expose] public section

namespace AffineDilatation

variable {A : Type*} [CommRing A]

private theorem mk'_add_same (a x y : A) (s : Submonoid.powers a) :
    IsLocalization.mk' (Localization.Away a) (x + y) s =
      IsLocalization.mk' (Localization.Away a) x s +
        IsLocalization.mk' (Localization.Away a) y s := by
  rw [IsLocalization.mk'_eq_mul_mk'_one, map_add, add_mul, ← IsLocalization.mk'_eq_mul_mk'_one,
    ← IsLocalization.mk'_eq_mul_mk'_one]

theorem mk'_pow_mem_subalgebra (I : Ideal A) (a : A) {n : ℕ} {x : A} (hx : x ∈ I ^ n) :
    IsLocalization.mk' (Localization.Away a) x (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) ∈
      subalgebra I a := by
  induction n generalizing x with
  | zero =>
    rw [show (⟨a ^ 0, 0, rfl⟩ : Submonoid.powers a) = 1 from Subtype.ext (pow_zero a),
      IsLocalization.mk'_one]
    exact Subalgebra.algebraMap_mem _ x
  | succ n ih =>
    rw [pow_succ'] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem g hg y hy =>
      rw [show (⟨a ^ (n + 1), n + 1, rfl⟩ : Submonoid.powers a) =
          ⟨a, Submonoid.mem_powers a⟩ * ⟨a ^ n, n, rfl⟩ from Subtype.ext (pow_succ' a n),
        IsLocalization.mk'_mul]
      exact Subalgebra.mul_mem _ (gen_subset I a ⟨g, hg, rfl⟩) (ih hy)
    | add x _ y _ hx hy =>
      rw [mk'_add_same]
      exact Subalgebra.add_mem _ hx hy

/-- **The fraction x / aⁿ in an affine dilatation ring.** For an ideal `I` of a commutative ring
`A`, an element `a : A`, `n : ℕ` and `x ∈ Iⁿ`, where `I⁰ = A`, the fraction `x / aⁿ` of the
localization away from `a`, as an element of the affine dilatation ring `A[I/a]`. For `n = 1` it
is `divElem`, and for `n = 0` the image of `x`.

Source: introduced here, for any `a : A`, as the representatives `x / aⁿ` with `x ∈ Iⁿ` of
[The Stacks project authors, *The Stacks Project* (Section 10.70, the paragraph after
Definition 10.70.1, Tag 052Q)][stacks-project], which are written there for `a ∈ I`. -/
noncomputable def divPowElem (I : Ideal A) (a : A) (n : ℕ) (x : A) (hx : x ∈ I ^ n) : Ring I a :=
  ⟨IsLocalization.mk' (Localization.Away a) x (⟨a ^ n, n, rfl⟩ : Submonoid.powers a),
    mk'_pow_mem_subalgebra I a hx⟩

@[simp]
theorem coe_divPowElem (I : Ideal A) (a : A) (n : ℕ) (x : A) (hx : x ∈ I ^ n) :
    ((divPowElem I a n x hx : Ring I a) : Localization.Away a) =
      IsLocalization.mk' (Localization.Away a) x (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) :=
  rfl

theorem divPowElem_eq_iff (I : Ideal A) (a : A) {n m : ℕ} {x y : A} (hx : x ∈ I ^ n)
    (hy : y ∈ I ^ m) :
    divPowElem I a n x hx = divPowElem I a m y hy ↔
      ∃ k : ℕ, a ^ k * (a ^ m * x - a ^ n * y) = 0 := by
  rw [Subtype.ext_iff, coe_divPowElem, coe_divPowElem, IsLocalization.mk'_eq_iff_eq,
    IsLocalization.eq_iff_exists (Submonoid.powers a)]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, hc⟩
    exact ⟨k, by rw [mul_sub, sub_eq_zero]; exact hc⟩
  · rintro ⟨k, hk⟩
    rw [mul_sub, sub_eq_zero] at hk
    exact ⟨⟨a ^ k, k, rfl⟩, hk⟩

theorem exists_eq_divPowElem (I : Ideal A) {a : A} (ha : a ∈ I) (b : Ring I a) :
    ∃ (n : ℕ) (x : A) (hx : x ∈ I ^ n), b = divPowElem I a n x hx := by
  suffices h : ∀ z ∈ Algebra.adjoin A (gen I a), ∃ (n : ℕ) (x : A), x ∈ I ^ n ∧
      z = IsLocalization.mk' (Localization.Away a) x (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) by
    obtain ⟨n, x, hx, h⟩ := h b b.2
    exact ⟨n, x, hx, Subtype.ext h⟩
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨g, hg, rfl⟩ := hz
    exact ⟨1, g, by rwa [pow_one], congrArg _ (Subtype.ext (pow_one a).symm)⟩
  | algebraMap r =>
    refine ⟨0, r, by simp, ?_⟩
    rw [show (⟨a ^ 0, 0, rfl⟩ : Submonoid.powers a) = 1 from Subtype.ext (pow_zero a),
      IsLocalization.mk'_one]
  | add z w _ _ hz hw =>
    obtain ⟨n, x, hx, rfl⟩ := hz
    obtain ⟨m, y, hy, rfl⟩ := hw
    refine ⟨n + m, x * a ^ m + y * a ^ n, ?_, ?_⟩
    · rw [pow_add]
      refine Ideal.add_mem _ (Ideal.mul_mem_mul hx (Ideal.pow_mem_pow ha m)) ?_
      rw [mul_comm (I ^ n)]
      exact Ideal.mul_mem_mul hy (Ideal.pow_mem_pow ha n)
    · rw [← IsLocalization.mk'_add]
      exact congrArg _ (Subtype.ext (pow_add a n m).symm)
  | mul z w _ _ hz hw =>
    obtain ⟨n, x, hx, rfl⟩ := hz
    obtain ⟨m, y, hy, rfl⟩ := hw
    refine ⟨n + m, x * y, by rw [pow_add]; exact Ideal.mul_mem_mul hx hy, ?_⟩
    rw [← IsLocalization.mk'_mul]
    exact congrArg _ (Subtype.ext (pow_add a n m).symm)

/-- **Fractions representing elements of an affine blowup chart.** Let `I` be an ideal of a
commutative ring `A` and `a ∈ I`. Every element of the affine dilatation ring `A[I/a]` is a
fraction `x / aⁿ` with `n ≥ 0` and `x ∈ Iⁿ`, where `I⁰ = A`. For `x ∈ Iⁿ` and `y ∈ Iᵐ`, the
fractions `x / aⁿ` and `y / aᵐ` are the same element of `A[I/a]` exactly when
`aᵏ (aᵐ x - aⁿ y) = 0` for some `k ≥ 0`; multiplication by `a` need not be injective on `A`.

Source: [The Stacks project authors, *The Stacks Project* (Section 10.70, the paragraph after
Definition 10.70.1, Tag 052Q)][stacks-project], which states both facts for `A[I/a]` defined
there as the degree-zero part of the Rees algebra localized at `a` placed in degree one; here
`A[I/a]` is `Ring I a`, the subalgebra of the localization away from `a` generated by the `g / a`
with `g ∈ I`. -/
theorem exists_eq_divPowElem_and_divPowElem_eq_iff (I : Ideal A) (a : A) (ha : a ∈ I) :
    (∀ b : Ring I a, ∃ (n : ℕ) (x : A) (hx : x ∈ I ^ n), b = divPowElem I a n x hx) ∧
      ∀ (n m : ℕ) (x y : A) (hx : x ∈ I ^ n) (hy : y ∈ I ^ m),
        divPowElem I a n x hx = divPowElem I a m y hy ↔
          ∃ k : ℕ, a ^ k * (a ^ m * x - a ^ n * y) = 0 :=
  ⟨exists_eq_divPowElem I ha, fun _ _ _ _ hx hy => divPowElem_eq_iff I a hx hy⟩

end AffineDilatation
