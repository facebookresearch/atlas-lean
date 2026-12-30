/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Valuation.LocalSubring
import MathlibExt.AlgebraicGeometry.PerfectoidClopenParts
import MathlibExt.AlgebraicGeometry.PerfectoidCompletionPair
import MathlibExt.AlgebraicGeometry.PerfectoidEtaleFibreProducts
import MathlibExt.AlgebraicGeometry.PerfectoidEtaleHull
import MathlibExt.AlgebraicGeometry.PerfectoidFibreProducts
import MathlibExt.AlgebraicGeometry.PerfectoidQuotientComparison
import MathlibExt.RingTheory.Valuation.CommonExtension
import MathlibExt.RingTheory.Valuation.CompleteExtension

/-!
# Tests for the quotient comparison on perfectoid sites

Start with the `X`-adic valuation on `𝔽ₚ(X)`. Extend it to the algebraic closure and specialize
its bounded elements to obtain a field where inverse powers of the parameter bound every element.
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open MathlibExt.AlgebraicGeometry.PerfectoidDiamondModels
open MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
open MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
open MathlibExt.RingTheory.CompleteHuberPairModels
open WantedExt.AlgebraicGeometry.PerfectoidVDescent

namespace MathlibExtTest.PerfectoidQuotientComparison

example {I R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (l : Filter I) (r : R) :
    algebraMap R (l.Germ A) r = Filter.Germ.const (algebraMap R A r) := rfl

example {I K : Type*} [Field K] (F : Ultrafilter I) (V : ValuationSubring K) (x : K) :
    Filter.Germ.const x ∈ ValuationSubring.ultrapower F V ↔ x ∈ V :=
  (ValuationSubring.coe_mem_ultrapower (f := fun _ ↦ x)).trans Filter.eventually_const

variable (p : ℕ) [Fact p.Prime]

private theorem inhabitedAffine : Nonempty (Affine p) := by
  let K := RatFunc (ZMod p)
  let v := (Polynomial.idealX (ZMod p)).valuation K
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨V, hV⟩ := v.valuationSubring.exists_comap_eq i
  let π := i RatFunc.X
  have hπ : π ≠ 0 := (map_ne_zero i).mpr RatFunc.X_ne_zero
  have hm : π ∈ V := by
    change RatFunc.X ∈ V.comap i
    rw [hV, Valuation.mem_valuationSubring_iff]
    simp [v, K]
  have hi : π⁻¹ ∉ V := by
    rw [show π⁻¹ = i (RatFunc.X⁻¹) from (map_inv₀ _ _).symm, ← ValuationSubring.mem_comap, hV]
    simp [v, K]
  obtain ⟨R, L, _, _, W, f, t, ht, h0, hR, hf, hb, _⟩ :=
    V.exists_complete_specialization π hm hπ
  have hp : (p : R) = 0 := Subtype.ext (by
    rw [Subring.coe_natCast, Subring.coe_zero, ← map_natCast (i.comp (algebraMap (ZMod p) K)),
      CharP.cast_eq_zero, map_zero])
  have : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast f, hp, map_zero])
  let u := Units.mk0 (f t) h0
  let D : TateSubring L := ⟨W.toSubring, u, (hf t).mpr (ht ▸ hm), hb,
    inferInstanceAs (IsIntegrallyClosedIn W L)⟩
  have hn : (↑D.unit⁻¹ : L) ∉ D.plus := by
    let s : R := ⟨π⁻¹, (hR _).mpr ⟨1, by rw [pow_one, mul_inv_cancel₀ hπ]; exact V.one_mem⟩⟩
    have he : t * s = 1 := Subtype.ext (show (t : AlgebraicClosure K) * π⁻¹ = 1 by
      rw [ht, mul_inv_cancel₀ hπ])
    change (f t)⁻¹ ∉ W
    rw [inv_eq_of_mul_eq_one_right (show f t * f s = 1 by rw [← map_mul, he, map_one]), hf]
    exact hi
  exact ⟨D.perfectoid hn p⟩

private noncomputable def base : Affine p := Classical.choice (inhabitedAffine p)

example : ∃ e : (disjointUnion (base p) (base p)).ring, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 := by
  let P := base p
  have : Nontrivial P.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  refine ⟨disjointUnion.idem P P, (disjointUnion.isClopenPart_inl P P).idem, ?_, ?_⟩
  · exact fun h ↦ one_ne_zero (congrArg (disjointUnion.inl P P).hom h : (1 : P.ring) = 0)
  · exact fun h ↦ zero_ne_one (congrArg (disjointUnion.inr P P).hom h : (0 : P.ring) = 1)

example : ∃ (U : Affine p) (u v : U ⟶ base p), IsPullback u v (𝟙 _) (𝟙 _) :=
  exists_isPullback (𝟙 (base p)) (𝟙 _) (𝟙 _) (𝟙 _) rfl

example : IsEtale p (𝟙 (base p)) := isEtale_id _

/-- Point the fold map at the first summand and refine it together with the identity. -/
example :
    let P := base p
    let V : EtaleNbhd (𝟙 P) := ⟨P, 𝟙 P, 𝟙 P, isEtale_id P, Category.id_comp _⟩
    let W : EtaleNbhd (𝟙 P) := ⟨disjointUnion P P, disjointUnion.desc (𝟙 P) (𝟙 P),
      disjointUnion.inl P P, (isEtale_id P).desc (isEtale_id P), RingMap.ext _ _ rfl⟩
    ∃ U : EtaleNbhd (𝟙 P), Nonempty (U ⟶ V) ∧ Nonempty (U ⟶ W) :=
  EtaleNbhd.exists_common _ _

-- The family covering the base has an actual algebraically closed valued field factor.
example : ∃ (Y : Type) (B : Y → Affine p) (Q : Affine p) (j : ∀ y, B y ⟶ Q) (f : Q ⟶ base p),
    IsPointProduct B Q j ∧ Function.Surjective (spaceMap p f) ∧
    ∃ y : Y, HasRoots (B y).ring ∧ ∃ m : Space p (B y), IsClosedPoint (B y) m := by
  obtain ⟨Y, B, Q, j, f, hQ, hf⟩ := exists_pointProduct (base p)
  have : Nontrivial Q.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have hY : Nonempty Y := by
    by_contra! h
    exact zero_ne_one (hQ.ext 0 1 fun y ↦ isEmptyElim y)
  obtain ⟨y⟩ := hY
  exact ⟨Y, B, Q, j, f, hQ, hf, y, hQ.roots y, hQ.closed y⟩

example (p : ℕ) [Fact p.Prime] (R : Relation p) : IsIso (quotientComparison p R) :=
  quotientComparisonIsIso p R

end MathlibExtTest.PerfectoidQuotientComparison
