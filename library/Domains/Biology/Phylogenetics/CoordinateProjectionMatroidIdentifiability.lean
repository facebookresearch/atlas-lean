/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Coordinate projection matroid certificate of generic identifiability

`WantedExt.Biology.CoordinateProjectionMatroidIdentifiabilityWanted.probabilitySimplex`
defines the probability simplex.
`WantedExt.Biology.CoordinateProjectionMatroidIdentifiabilityWanted.algebraicDimension`
defines dimension through the real coordinate ring, and
`WantedExt.Biology.CoordinateProjectionMatroidIdentifiabilityWanted.coordinateIndependent`
defines algebraic independence of coordinate classes.

## Main results

`WantedExt.Biology.CoordinateProjectionMatroidIdentifiabilityWanted.
identifiable_of_coordinate_independence_difference`
proves the certificate for two models in the simplex with prime real vanishing ideals,
ordered dimensions, and coordinates independent for the second model but dependent for the first.
The quotient map to the intersection has a nonzero kernel, which lowers its finite dimension.

Source: B. Hollering and S. Sullivant, "Identifiability in phylogenetics using
algebraic matroids" (2019), Proposition 3.1, with Definition 2.5 and Proposition
2.6, https://doi.org/10.48550/arXiv.1909.13754. The source uses complex vanishing ideals;
this module uses real vanishing ideals.
-/

@[expose] public section

namespace WantedExt.Biology.CoordinateProjectionMatroidIdentifiabilityWanted

open scoped BigOperators

/-- The probability simplex in `r + 1` real coordinates. -/
def probabilitySimplex (r : ℕ) : Set (Fin (r + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The algebraic dimension of a model, computed from the coordinate ring of its
Zariski closure. The empty model has dimension `⊥`. -/
noncomputable def algebraicDimension {r : ℕ} (M : Set (Fin (r + 1) → ℝ)) :
    WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin (r + 1)) ℝ ⧸ MvPolynomial.vanishingIdeal ℝ M)

/-- Independence of coordinates `S` in the coordinate projection matroid of the
Zariski closure of `M`: their classes in its coordinate ring are algebraically
independent. Equivalently, no nonzero polynomial in these coordinates vanishes
on `M`, so the coordinate projection has Zariski-dense image. -/
def coordinateIndependent {r : ℕ} (M : Set (Fin (r + 1) → ℝ))
    (S : Set (Fin (r + 1))) : Prop :=
  AlgebraicIndepOn ℝ
    (fun i => Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℝ M) (MvPolynomial.X i)) S

/-- **Coordinate projection matroid certificate of generic identifiability.**
Let `M₁` and `M₂` be subsets of the probability simplex in `r + 1` real coordinates
whose ideals of vanishing real polynomials are prime (irreducible Zariski closures),
with `algebraicDimension M₂ ≤ algebraicDimension M₁`. If a set `S` of coordinates is
independent for `M₂` and not independent for `M₁` (`coordinateIndependent`), then
`algebraicDimension (M₁ ∩ M₂) < min (algebraicDimension M₁) (algebraicDimension M₂)`;
dimension `⊥` covers an empty intersection.

Source: B. Hollering and S. Sullivant, "Identifiability in phylogenetics using
algebraic matroids" (2019), Proposition 3.1, with Definition 2.5 and Proposition
2.6, https://doi.org/10.48550/arXiv.1909.13754. The source states it for irreducible
algebraic models, the images of rational maps into the probability simplex
(Section 2.1), with vanishing ideals of complex polynomials. -/
public theorem identifiable_of_coordinate_independence_difference {r : ℕ}
    (M₁ M₂ : Set (Fin (r + 1) → ℝ))
    (hM₁_simplex : M₁ ⊆ probabilitySimplex r)
    (hM₂_simplex : M₂ ⊆ probabilitySimplex r)
    (hM₁_irreducible : (MvPolynomial.vanishingIdeal ℝ M₁).IsPrime)
    (hM₂_irreducible : (MvPolynomial.vanishingIdeal ℝ M₂).IsPrime)
    (h_dimension : algebraicDimension M₂ ≤ algebraicDimension M₁)
    (S : Set (Fin (r + 1)))
    (h_independent : coordinateIndependent M₂ S)
    (h_dependent : ¬ coordinateIndependent M₁ S) :
    algebraicDimension (M₁ ∩ M₂) < min (algebraicDimension M₁) (algebraicDimension M₂)
    := by
  classical
  have _ := hM₁_simplex
  have _ := hM₂_simplex
  have _ := hM₁_irreducible
  let I₁ := MvPolynomial.vanishingIdeal ℝ M₁
  let I₂ := MvPolynomial.vanishingIdeal ℝ M₂
  let J := MvPolynomial.vanishingIdeal ℝ (M₁ ∩ M₂)
  have h₁ : I₁ ≤ J := MvPolynomial.vanishingIdeal_anti_mono Set.inter_subset_left
  have h₂ : I₂ ≤ J := MvPolynomial.vanishingIdeal_anti_mono Set.inter_subset_right
  let A := MvPolynomial (Fin (r + 1)) ℝ
  have h₁' : I₁ ≤ J.comap (RingHom.id A) := h₁
  have h₂' : I₂ ≤ J.comap (RingHom.id A) := h₂
  let f : (A ⧸ I₂) →ₐ[ℝ] (A ⧸ J) := Ideal.quotientMapₐ J (AlgHom.id ℝ A) h₂'
  let g : (A ⧸ I₁) →ₐ[ℝ] (A ⧸ J) := Ideal.quotientMapₐ J (AlgHom.id ℝ A) h₁'
  have hf : ¬ Function.Injective f := by
    intro hf
    apply h_dependent
    have hi := (show AlgebraicIndependent ℝ
      (fun i : S => Ideal.Quotient.mk I₂ (MvPolynomial.X (i : Fin (r + 1))))
      from h_independent).map' (f := f) hf
    apply AlgebraicIndependent.of_comp g
    change AlgebraicIndependent ℝ
      (fun i : S => Ideal.Quotient.mk J (MvPolynomial.X (i : Fin (r + 1)))) at hi ⊢
    exact hi
  obtain ⟨x, hx, hx0⟩ : ∃ x, f x = 0 ∧ x ≠ 0 := by
    by_contra h
    apply hf
    apply (injective_iff_map_eq_zero f).2
    intro x hx
    by_contra hx0
    exact h ⟨x, hx, hx0⟩
  let : I₂.IsPrime := hM₂_irreducible
  have hsurj : Function.Surjective f :=
    Ideal.quotientMap_surjective (f := RingHom.id A) (H := h₂') Function.surjective_id
  have hdrop := ringKrullDim_succ_le_of_surjective f.toRingHom hsurj
    (mem_nonZeroDivisors_of_ne_zero hx0) hx
  change algebraicDimension (M₁ ∩ M₂) + 1 ≤ algebraicDimension M₂ at hdrop
  have hbound : algebraicDimension M₂ ≤ (r + 1 : ℕ) := by
    simpa [algebraicDimension, I₂, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card] using
      ringKrullDim_quotient_le I₂
  rw [min_eq_right h_dimension]
  cases hd : algebraicDimension M₂ with
  | bot =>
    have hn := ringKrullDim_nonneg_of_nontrivial (R := MvPolynomial (Fin (r + 1)) ℝ ⧸ I₂)
    change 0 ≤ algebraicDimension M₂ at hn
    simp [hd] at hn
  | coe d =>
    have hdtop : d ≠ ⊤ := by
      have hb : d ≤ ((r + 1 : ℕ) : ℕ∞) := by exact_mod_cast (hd ▸ hbound)
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) hb
    cases hj : algebraicDimension (M₁ ∩ M₂) with
    | bot => simp
    | coe e =>
      have he : e + 1 ≤ d := by exact_mod_cast (hd ▸ hj ▸ hdrop)
      exact_mod_cast (ENat.add_one_le_iff' hdtop).mp he

end WantedExt.Biology.CoordinateProjectionMatroidIdentifiabilityWanted
