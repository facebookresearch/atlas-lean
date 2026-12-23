/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Splitting a cocharacter into integer weights

Over a field `E`, a finite-dimensional representation restricted along a cocharacter admits
an `E`-basis with weakly decreasing integer weights. For every `E`-algebra `R` and unit `u` of `R`,
base change of this basis diagonalizes the action of `u`, with diagonal entries `u ^ weight i`.

## References

* [L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*
  (§§VI.1–VI.2)][farguesScholzeGeometrizationV4] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.PeriodGroupPositions

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
open LaurentPolynomial

variable {E : Type} [Field E] {n : ℕ} (τ : unitGroups E ⟶ linearGroups E n)

private abbrev matrixAt (R : CommAlgCat.{0} E) (u : Rˣ) : Matrix (Fin n) (Fin n) R :=
  (show GL (Fin n) R from (τ.app R).hom u).val

private theorem matrixAt_map {R S : CommAlgCat.{0} E} (f : R →ₐ[E] S) (u : Rˣ) :
    matrixAt τ S (Units.map f.toMonoidHom u) = (matrixAt τ R u).map f :=
  congrArg Units.val (ConcreteCategory.congr_hom (τ.naturality (CommAlgCat.ofHom f)) u)

private def indet (A : Type) [CommRing A] : (LaurentPolynomial A)ˣ :=
  (AddMonoidAlgebra.of A ℤ).toHomUnits (Multiplicative.ofAdd 1)

private def evaluate {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (u : Bˣ) :
    LaurentPolynomial A →ₐ[A] B where
  __ := eval₂ (algebraMap A B) u
  commutes' := eval₂_C _ _

private theorem map_indet {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (u : Bˣ) :
    Units.map (evaluate (A := A) u).toMonoidHom (indet A) = u := by
  apply Units.ext
  change eval₂ _ u (T 1) = _
  simp

private abbrev universal := matrixAt τ (CommAlgCat.of E (LaurentPolynomial E)) (indet E)

private theorem specialize (R : CommAlgCat.{0} E) (u : Rˣ) :
    (universal τ).map (evaluate u) = matrixAt τ R u := by
  rw [← matrixAt_map τ (R := CommAlgCat.of E (LaurentPolynomial E)), map_indet]

private theorem indet_pow (A : Type) [CommRing A] (m : ℤ) :
    ((indet A ^ m : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) = T m := by
  rw [indet, ← map_zpow]
  change T _ = T _
  simp

private abbrev translate {A : Type} [CommRing A] (u : Aˣ) : (LaurentPolynomial A)ˣ :=
  Units.map C.toMonoidHom u * indet A

private theorem coeff_translate (R : CommAlgCat.{0} E) (u : Rˣ) (p : LaurentPolynomial E)
    (m : ℤ) : (evaluate (translate u) p).coeff m =
      algebraMap E R (p.coeff m) * (u ^ m).val := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | C_mul_T k a =>
    change (eval₂ _ (translate u) (C a * T k)).coeff m = _
    rw [eval₂_C_mul_T, mul_zpow, ← map_zpow, Units.val_mul, indet_pow]
    change (C (algebraMap E R a) * (C (u ^ k).val * T k)).coeff m = _
    rw [← mul_assoc, ← map_mul, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    by_cases h : k = m <;> simp [h, -LaurentPolynomial.single_eq_C_mul_T]

private theorem translated_matrix (R : CommAlgCat.{0} E) (u : Rˣ) :
    (universal τ).map (evaluate (translate u)) =
      (matrixAt τ R u).map C * (universal τ).map (evaluate (indet R)) := by
  let S := CommAlgCat.of E (LaurentPolynomial R)
  let c : R →ₐ[E] S := IsScalarTower.toAlgHom E R (LaurentPolynomial R)
  have hc : (matrixAt τ R u).map C = matrixAt τ S (Units.map C.toMonoidHom u) :=
    (matrixAt_map τ (S := S) c u).symm
  rw [specialize τ S, specialize τ S, hc]
  exact congrArg Units.val ((τ.app S).hom.map_mul _ _)

private abbrev column (m : ℤ) (j : Fin n) : Fin n → E := fun i ↦ (universal τ i j).coeff m

private theorem column_weight (R : CommAlgCat.{0} E) (u : Rˣ) (m : ℤ) (j i : Fin n) :
    ∑ k, matrixAt τ R u i k * algebraMap E R (column τ m j k) =
      algebraMap E R (column τ m j i) * (u ^ m).val := by
  have base (p : LaurentPolynomial E) : (evaluate (indet R) p).coeff m =
      algebraMap E R (p.coeff m) := by simpa [translate] using coeff_translate R 1 p m
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) (LaurentPolynomial R) ↦ (M i j).coeff m)
    (translated_matrix τ R u)
  simpa only [Matrix.map_apply, coeff_translate, Matrix.mul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, ← single_eq_C, AddMonoidAlgebra.coeff_single_zero_mul, base]
    using h.symm

private abbrev columns := Set.range (fun q : ℤ × Fin n ↦ column τ q.1 q.2)

private theorem columns_span : ⊤ ≤ Submodule.span E (columns τ) := by
  classical
  rw [← (Pi.basisFun E (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  let s := Finset.univ.biUnion fun i ↦ (universal τ i j).coeff.support
  have hsum : ∑ m ∈ s, column τ m j = Pi.basisFun E (Fin n) j := by
    funext i
    have hs : (universal τ i j).coeff.support ⊆ s :=
      Finset.subset_biUnion_of_mem (fun k ↦ (universal τ k j).coeff.support) (Finset.mem_univ i)
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) E ↦ M i j)
      (specialize τ (CommAlgCat.of E E) 1)
    have hone : (show GL (Fin n) E from (τ.app (CommAlgCat.of E E)).hom 1) = 1 := map_one _
    have he : eval₂ (algebraMap E E) 1 (universal τ i j) = (1 : Matrix (Fin n) (Fin n) E) i j :=
      h.trans (congrArg (fun M : GL (Fin n) E ↦ M.val i j) hone)
    rw [eval₂_eq_smeval] at he
    simp only [Finset.sum_apply, column]
    rw [← Finset.sum_subset hs (fun m _ hm ↦ Finsupp.notMem_support_iff.mp hm)]
    simpa [smeval, Finsupp.sum, Matrix.one_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
      using he
  rw [← hsum]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.subset_span ⟨(m, j), rfl⟩

private theorem sorted_columns : ∃ (b : Module.Basis (Fin n) E (Fin n → E))
    (q : Fin n → ℤ × Fin n), Antitone (fun j ↦ (q j).1) ∧ ∀ j, b j = column τ (q j).1 (q j).2 := by
  let a := Module.Basis.ofSpan (columns_span τ)
  let e := a.indexEquiv (Pi.basisFun E (Fin n))
  have mem (j : Fin n) : a (e.symm j) ∈ columns τ :=
    Module.Basis.ofSpan_subset (columns_span τ) (Set.mem_range_self _)
  choose q hq using mem
  let w (j : Fin n) := (q j).1
  let σ := Tuple.sortDesc w
  refine ⟨a.reindex (e.trans σ.symm), q ∘ σ, Tuple.antitone_sortDesc w, ?_⟩
  intro j
  exact (a.reindex_apply _ j).trans (hq (σ j)).symm

private def basisMatrix (b : Module.Basis (Fin n) E (Fin n → E)) : GL (Fin n) E :=
  @unitOfInvertible _ _ _ ((Pi.basisFun E (Fin n)).invertibleToMatrix b)

private theorem splitting_nonempty (G : Over (Spec (.of E))) [GrpObj G]
    (ρ : Representation E G n) (μ : Cocharacter E G) : Nonempty (WeightSplitting E G n ρ μ) := by
  let τ := μ ≫ ρ
  obtain ⟨b, q, hw, hb⟩ := sorted_columns τ
  refine ⟨⟨basisMatrix b, fun j ↦ (q j).1, hw, ?_⟩⟩
  intro R u
  let B := Matrix.GeneralLinearGroup.map (algebraMap E R) (basisMatrix b)
  let D := Matrix.diagonal fun j ↦ (u ^ (q j).1).val
  have hB (i j : Fin n) : B.val i j = algebraMap E R (b j i) := rfl
  have h : matrixAt τ R u * B.val = B.val * D := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hB, hb]
    exact column_weight τ R u (q j).1 (q j).2 i
  change matrixAt τ R u = B.val * D * _
  rw [← h, Matrix.mul_assoc, map_inv]
  change _ = _ * (B.val * B.inv)
  rw [B.val_inv, Matrix.mul_one]

/-- Every actual G_m action splits into its source-normalized integer characters. -/
public def weightSplitting (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
    (n : ℕ) (ρ : Representation E G n) (μ : Cocharacter E G) : WeightSplitting E G n ρ μ :=
  Classical.choice (by exact splitting_nonempty G ρ μ)

end WantedExt.AlgebraicGeometry.PeriodGroupPositions
