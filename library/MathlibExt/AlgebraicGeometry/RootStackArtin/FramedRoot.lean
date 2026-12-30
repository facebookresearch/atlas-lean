/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import MathlibExt.AlgebraicGeometry.RootStacks

/-!
# The framed affine root chart and isomorphism locus

A Laurent variable records a frame and an ordinary variable records the root section. Algebra
maps out of the chart, and out of the closed isomorphism locus in the multiplicative group,
are described by their coordinates.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace FramedRoot

open LaurentPolynomial MathlibExt.AlgebraicGeometry.RootStacks

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The relation on the chart with invertible framing coordinate `u`. -/
abbrev equation (f : A) (n : ℕ) : Polynomial (LaurentPolynomial A) :=
  chartPolynomial (LaurentPolynomial A) (T 1 * C f) n

/-- Evaluation on the invertible framing coordinate. -/
def coeffMap (v : Bˣ) : LaurentPolynomial A →ₐ[A] B where
  __ := LaurentPolynomial.eval₂ (algebraMap A B) v
  commutes' r := LaurentPolynomial.eval₂_C _ _ r

/-- Evaluation on a pair of coordinates satisfying the chart equation. -/
def evaluation (f : A) (n : ℕ) (v : Bˣ) (t : B) (h : t ^ n = ↑v * algebraMap A B f) :
    AdjoinRoot (equation f n) →ₐ[A] B :=
  AdjoinRoot.liftAlgHom _ (coeffMap v) t (by
    change Polynomial.eval₂ (LaurentPolynomial.eval₂ (algebraMap A B) v) t (equation f n) = 0
    rw [equation, chartPolynomial, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C, map_mul,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C, zpow_one, h, sub_self])

/-- The image of the invertible generator. -/
def framing {f : A} {n : ℕ} (g : AdjoinRoot (equation f n) →ₐ[A] B) : Bˣ :=
  Units.map (g.comp (AdjoinRoot.ofAlgHom A (equation f n))).toMonoidHom
    (unitOfInvertible (T 1))

/-- Extracting the coordinates of a chart point gives a solution of the equation. -/
lemma coordinates {f : A} {n : ℕ} (g : AdjoinRoot (equation f n) →ₐ[A] B) :
    g (AdjoinRoot.root (equation f n)) ^ n = ↑(framing g) * algebraMap A B f := by
  have h := chartCoordinate_power (LaurentPolynomial A) (T 1 * C f) n
  change g (chartCoordinate (LaurentPolynomial A) (T 1 * C f) n) ^ n = _
  rw [← map_pow, h, map_mul, map_mul]
  change _ * g (algebraMap A _ f) = _
  rw [g.commutes]
  rfl

/-- A homomorphism of Laurent algebras is determined by the image of its generator. -/
lemma coeff_ext {g h : LaurentPolynomial A →ₐ[A] B} (he : g (T 1) = h (T 1)) : g = h := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial A))
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, AlgHom.coe_toRingHom]
    exact (g.commutes a).trans (h.commutes a).symm
  · simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X, AlgHom.coe_toRingHom] using he

/-- Algebra-valued points of the framed chart, including over nonreduced algebras. -/
def pointsEquiv (f : A) (n : ℕ) :
    (AdjoinRoot (equation f n) →ₐ[A] B) ≃ {p : Bˣ × B // p.2 ^ n = ↑p.1 * algebraMap A B f} where
  toFun g := ⟨(framing g, g (AdjoinRoot.root _)), coordinates g⟩
  invFun p := evaluation f n p.1.1 p.1.2 p.2
  left_inv g := by
    apply AdjoinRoot.algHom_ext'
    · apply coeff_ext
      change evaluation f n (framing g) (g (AdjoinRoot.root _)) (coordinates g)
        (AdjoinRoot.of (equation f n) (T 1)) = _
      rw [evaluation, AdjoinRoot.liftAlgHom_of]
      change LaurentPolynomial.eval₂ _ (framing g) (T 1) = _
      rw [LaurentPolynomial.eval₂_T, zpow_one]
      rfl
    · exact AdjoinRoot.liftAlgHom_root ..
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      change evaluation f n p.1.1 p.1.2 p.2 (AdjoinRoot.of (equation f n) (T 1)) = _
      rw [evaluation, AdjoinRoot.liftAlgHom_of]
      change LaurentPolynomial.eval₂ _ p.1.1 (T 1) = _
      rw [LaurentPolynomial.eval₂_T, zpow_one]
    · exact AdjoinRoot.liftAlgHom_root ..

/-- The coordinate description commutes with base change on test algebras. -/
lemma pointsEquiv_natural {D : Type*} [CommRing D] [Algebra A D] (f : A) (n : ℕ)
    (g : AdjoinRoot (equation f n) →ₐ[A] B) (k : B →ₐ[A] D) :
    (pointsEquiv f n (k.comp g)).val =
      (Units.map k.toMonoidHom (pointsEquiv f n g).val.1, k (pointsEquiv f n g).val.2) := rfl

/-- The two equations for an isomorphism of trivialized root objects. -/
def isomIdeal (p q a b : A) (n : ℕ) : Ideal (LaurentPolynomial A) :=
  Ideal.span {T 1 * C p - C q, (T 1) ^ n * C b - C a}

/-- An invertible scalar defines a point of the isomorphism locus precisely when it preserves
both the root section and the given identification of its power. -/
lemma kills_isomIdeal {p q a b : A} {n : ℕ} {z : Bˣ} :
    isomIdeal p q a b n ≤ RingHom.ker (coeffMap z : LaurentPolynomial A →ₐ[A] B).toRingHom ↔
    ↑z * algebraMap A B p = algebraMap A B q ∧ ↑z ^ n * algebraMap A B b = algebraMap A B a := by
  rw [isomIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  change LaurentPolynomial.eval₂ (algebraMap A B) z _ = 0 ∧
    LaurentPolynomial.eval₂ (algebraMap A B) z _ = 0 ↔ _
  simp only [map_sub, map_mul, map_pow, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
    zpow_one, sub_eq_zero]

/-- The two-equation closed subscheme of the multiplicative group represents the local
isomorphism equations functorially, with nilpotent test elements retained. -/
def isomPointsEquiv (p q a b : A) (n : ℕ) :
    ((LaurentPolynomial A ⧸ isomIdeal p q a b n) →ₐ[A] B) ≃
      {z : Bˣ // ↑z * algebraMap A B p = algebraMap A B q ∧
        ↑z ^ n * algebraMap A B b = algebraMap A B a} := by
  let I := isomIdeal p q a b n
  let mk := Ideal.Quotient.mkₐ A I
  let extract (g : (LaurentPolynomial A ⧸ I) →ₐ[A] B) :=
    Units.map (g.comp mk).toMonoidHom (unitOfInvertible (T 1))
  have coef (g : (LaurentPolynomial A ⧸ I) →ₐ[A] B) : coeffMap (extract g) = g.comp mk := by
    apply coeff_ext
    change LaurentPolynomial.eval₂ _ _ (T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
    rfl
  refine {
    toFun := fun g ↦ ⟨extract g, (kills_isomIdeal (p := p) (q := q) (a := a) (b := b)
      (n := n) (z := extract g)).1 ?_⟩
    invFun := fun z ↦ Ideal.Quotient.liftₐ I (coeffMap z.val) (fun x hx ↦
      (kills_isomIdeal (p := p) (q := q) (a := a) (b := b) (n := n) (z := z.val)).2 z.property hx)
    left_inv := ?_
    right_inv := ?_ }
  · rw [coef]
    intro x hx
    change g (Ideal.Quotient.mk I x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  · intro g
    apply Ideal.Quotient.algHom_ext A
    exact (Ideal.Quotient.liftₐ_comp ..).trans (coef g)
  · intro z
    apply Subtype.ext
    apply Units.ext
    change LaurentPolynomial.eval₂ (algebraMap A B) z.val (T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]

/-- Restricting an isomorphism to a test algebra maps its scalar by the given algebra map. -/
lemma isomPointsEquiv_natural {D : Type*} [CommRing D] [Algebra A D] (p q a b : A) (n : ℕ)
    (g : (LaurentPolynomial A ⧸ isomIdeal p q a b n) →ₐ[A] B) (k : B →ₐ[A] D) :
    (isomPointsEquiv p q a b n (k.comp g)).val =
      Units.map k.toMonoidHom (isomPointsEquiv p q a b n g).val := rfl

end FramedRoot
end AlgebraicGeometry.RootStackArtin
