/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.LinearAlgebra.ExteriorAlgebra.Coalgebra
public import MathlibExt.LinearAlgebra.ExteriorPower.DeterminantalIdeal
public import MathlibExt.LinearAlgebra.ExteriorPower.FinsuppFiniteSupport
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public meta import Mathlib.Tactic.Abel
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.FinCases
public meta import Lean.Elab.Tactic.Omega

/-!
# Exterior signs, integral minors and finite coordinate support

A tensor coordinate reads the negative cross term in the coproduct of two
independent integer generators. The matrix [2 0] has minor ideals the unit
ideal, the proper ideal (2), and the zero ideal in sizes zero, one and two.
Extension by zero preserves a finitely supported integer vector.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace MathlibExtTest.ExteriorCoalgebra

abbrev V := Fin 2 → ℤ
abbrev E := ExteriorAlgebra ℤ V

def x : V := ![1, 0]
def y : V := ![0, 1]

def coordinate (i : Fin 2) : E →ₗ[ℤ] ℤ :=
  (LinearMap.proj i : V →ₗ[ℤ] ℤ).comp ExteriorAlgebra.ιInv

lemma coordinate_ι (i : Fin 2) (v : V) :
    coordinate i (ExteriorAlgebra.ι ℤ v) = v i :=
  congrArg (fun z : V => z i) (ExteriorAlgebra.ι_leftInverse v)

lemma coordinate_one (i : Fin 2) : coordinate i (1 : E) = 0 := by
  let moduleOp : Module ℤᵐᵒᵖ V :=
    Module.compHom _ ((RingHom.id ℤ).fromOpposite mul_comm)
  let : SMul ℤᵐᵒᵖ V := moduleOp.toDistribMulAction.toMulAction.toSMul
  let : Module ℤᵐᵒᵖ V := moduleOp
  let : IsCentralScalar ℤ V := ⟨fun r v => rfl⟩
  change ((ExteriorAlgebra.toTrivSqZeroExt (R := ℤ) (M := V)) (1 : E)).snd i = 0
  exact congrArg (fun z : TrivSqZeroExt ℤ V => z.snd i)
    (ExteriorAlgebra.toTrivSqZeroExt (R := ℤ) (M := V)).toRingHom.map_one'

def crossCoordinate : E ⊗[ℤ] E →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp (TensorProduct.map (coordinate 1) (coordinate 0))

lemma crossCoordinate_tmul (a b : E) :
    crossCoordinate (a ⊗ₜ[ℤ] b) = coordinate 1 a * coordinate 0 b := by
  change TensorProduct.lid ℤ ℤ
    (TensorProduct.map (coordinate 1) (coordinate 0) (a ⊗ₜ[ℤ] b)) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rfl

lemma pair_coproduct (a b : V) :
    Coalgebra.comul (R := ℤ) (ExteriorAlgebra.ι ℤ a * ExteriorAlgebra.ι ℤ b) =
      (ExteriorAlgebra.ι ℤ a * ExteriorAlgebra.ι ℤ b) ⊗ₜ[ℤ] (1 : E) +
        ExteriorAlgebra.ι ℤ a ⊗ₜ[ℤ] ExteriorAlgebra.ι ℤ b -
        ExteriorAlgebra.ι ℤ b ⊗ₜ[ℤ] ExteriorAlgebra.ι ℤ a +
        (1 : E) ⊗ₜ[ℤ] (ExteriorAlgebra.ι ℤ a * ExteriorAlgebra.ι ℤ b) := by
  change ExteriorAlgebra.coproduct ℤ V
    (ExteriorAlgebra.ι ℤ a * ExteriorAlgebra.ι ℤ b) = _
  rw [ExteriorAlgebra.coproduct_ι_mul, ExteriorAlgebra.coproduct_ι]
  simp only [map_add, ExteriorAlgebra.signedInsertion_tmul, map_one, mul_one,
    CliffordAlgebra.involute_ι, TensorProduct.neg_tmul]
  abel

example :
    Coalgebra.comul (R := ℤ) (ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y) =
      (ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y) ⊗ₜ[ℤ] (1 : E) +
        ExteriorAlgebra.ι ℤ x ⊗ₜ[ℤ] ExteriorAlgebra.ι ℤ y -
        ExteriorAlgebra.ι ℤ y ⊗ₜ[ℤ] ExteriorAlgebra.ι ℤ x +
        (1 : E) ⊗ₜ[ℤ] (ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y) :=
  pair_coproduct x y

lemma crossValue :
    crossCoordinate (Coalgebra.comul (R := ℤ)
      (ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y)) = -1 := by
  rw [pair_coproduct]
  simp only [LinearMap.map_add, LinearMap.map_sub, crossCoordinate_tmul,
    coordinate_one, coordinate_ι, mul_zero, zero_mul]
  norm_num [x, y]

example :
    crossCoordinate (Coalgebra.comul (R := ℤ)
      (ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y)) = -1 := crossValue

example : ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y ≠ (0 : E) := by
  intro h
  have hz := congrArg
    (fun a : E => crossCoordinate (Coalgebra.comul (R := ℤ) a)) h
  have : (-1 : ℤ) = 0 := crossValue.symm.trans
    (hz.trans (by rw [LinearMap.map_zero, LinearMap.map_zero]))
  norm_num at this

example : Coalgebra.counit (R := ℤ) (algebraMap ℤ E 3) = (3 : ℤ) := by
  change ExteriorAlgebra.algebraMapInv (algebraMap ℤ E 3) = 3
  exact ExteriorAlgebra.algebraMap_leftInverse V 3

def matrix : Matrix (Fin 1) (Fin 2) ℤ := !![2, 0]

example : Matrix.minorIdeal 0 matrix = ⊤ := by
  rw [Matrix.minorIdeal_eq_span_ordered]
  apply (Ideal.eq_top_iff_one _).mpr
  let sr : Set.powersetCard (Fin 1) 0 := ⟨∅, by simp⟩
  let sc : Set.powersetCard (Fin 2) 0 := ⟨∅, by simp⟩
  apply Ideal.subset_span
  refine ⟨(sr, sc), ?_⟩
  exact Matrix.det_fin_zero

lemma minorOne : Matrix.minorIdeal 1 matrix = Ideal.span ({2} : Set ℤ) := by
  classical
  rw [Matrix.minorIdeal_eq_span_ordered]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨sr, sc⟩, rfl⟩
    change (matrix.submatrix
      (Set.powersetCard.ofFinEmbEquiv.symm sr)
      (Set.powersetCard.ofFinEmbEquiv.symm sc)).det ∈ Ideal.span ({2} : Set ℤ)
    rw [Matrix.det_fin_one]
    let j : Fin 2 := Set.powersetCard.ofFinEmbEquiv.symm sc 0
    have hr : Set.powersetCard.ofFinEmbEquiv.symm sr 0 = (0 : Fin 1) :=
      Subsingleton.elim _ _
    change matrix (Set.powersetCard.ofFinEmbEquiv.symm sr 0) j ∈ _
    rw [hr]
    have hm : ∀ k : Fin 2, matrix 0 k ∈ Ideal.span ({2} : Set ℤ) := by
      intro k
      fin_cases k
      · exact Ideal.subset_span (Set.mem_singleton (2 : ℤ))
      · exact (Ideal.span ({2} : Set ℤ)).zero_mem
    exact hm j
  · rw [Ideal.span_le]
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    let sr : Set.powersetCard (Fin 1) 1 := ⟨{0}, by simp⟩
    let sc : Set.powersetCard (Fin 2) 1 := ⟨{0}, by simp⟩
    have hr : Set.powersetCard.ofFinEmbEquiv.symm sr 0 = (0 : Fin 1) :=
      Subsingleton.elim _ _
    have hc : Set.powersetCard.ofFinEmbEquiv.symm sc 0 = (0 : Fin 2) := by
      have hm := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sc
        (Set.powersetCard.ofFinEmbEquiv.symm sc 0)).mp (Set.mem_range_self 0)
      change Set.powersetCard.ofFinEmbEquiv.symm sc 0 ∈ ({0} : Finset (Fin 2)) at hm
      exact Finset.mem_singleton.mp hm
    apply Ideal.subset_span
    refine ⟨(sr, sc), ?_⟩
    change (matrix.submatrix
      (Set.powersetCard.ofFinEmbEquiv.symm sr)
      (Set.powersetCard.ofFinEmbEquiv.symm sc)).det = 2
    rw [Matrix.det_fin_one]
    change matrix (Set.powersetCard.ofFinEmbEquiv.symm sr 0)
      (Set.powersetCard.ofFinEmbEquiv.symm sc 0) = 2
    rw [hr, hc]
    rfl

example : Matrix.minorIdeal 1 matrix = Ideal.span ({2} : Set ℤ) := minorOne

example : (1 : ℤ) ∉ Matrix.minorIdeal 1 matrix := by
  rw [minorOne, Ideal.mem_span_singleton]
  norm_num

example : Matrix.minorIdeal 2 matrix = ⊥ := by
  rw [Matrix.minorIdeal_eq_span_ordered]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨sr, sc⟩, rfl⟩
    let e : Fin 2 ↪o Fin 1 := Set.powersetCard.ofFinEmbEquiv.symm sr
    have h : (0 : Fin 2) = 1 := e.injective (Subsingleton.elim _ _)
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
  · exact bot_le

def twice : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

lemma coefficientTwice : twice.coefficientIdeal = Ideal.span ({2} : Set ℤ) := by
  apply le_antisymm
  · rw [LinearMap.coefficientIdeal, Ideal.span_le]
    rintro _ ⟨⟨a, φ⟩, rfl⟩
    have h : φ (twice a) = 2 * φ a := by
      change φ ((2 : ℤ) • a) = 2 * φ a
      rw [map_smul]
      rfl
    change φ (twice a) ∈ Ideal.span ({2} : Set ℤ)
    rw [h]
    exact (Ideal.span ({2} : Set ℤ)).mul_mem_right (φ a)
      (Ideal.subset_span (Set.mem_singleton 2))
  · rw [Ideal.span_le]
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    simpa [twice] using LinearMap.coefficient_mem twice 1 (LinearMap.id : ℤ →ₗ[ℤ] ℤ)

example : twice.coefficientIdeal = Ideal.span ({2} : Set ℤ) := coefficientTwice

example : twice.determinantalIdeal 1 = Ideal.span ({2} : Set ℤ) := by
  calc
    _ = (exteriorPower.map 1 twice).coefficientIdeal := rfl
    _ = ((exteriorPower.oneEquiv ℤ ℤ).toLinearMap.comp
        (exteriorPower.map 1 twice)).coefficientIdeal :=
      (LinearMap.coefficientIdeal_comp_equiv_left (exteriorPower.oneEquiv ℤ ℤ) _).symm
    _ = (twice.comp (exteriorPower.oneEquiv ℤ ℤ).toLinearMap).coefficientIdeal :=
      congrArg LinearMap.coefficientIdeal (exteriorPower.oneEquiv_naturality twice)
    _ = twice.coefficientIdeal :=
      LinearMap.coefficientIdeal_comp_equiv_right twice (exteriorPower.oneEquiv ℤ ℤ)
    _ = _ := coefficientTwice

def support : Finset ℕ := {2, 5}
def vector : ℕ →₀ ℤ := Finsupp.single 2 3 + Finsupp.single 5 (-1)

lemma supportContains : vector.support ⊆ support := by
  classical
  intro i hi
  by_contra h
  have hn : i ≠ 2 ∧ i ≠ 5 := by simpa [support] using h
  have hz : vector i = 0 := by
    simp [vector, hn.1, hn.2]
  exact (Finsupp.mem_support_iff.mp hi) hz

lemma inclusionRestriction :
    Finsupp.finsetInclude ℤ support (Finsupp.finsetRestrict ℤ support vector) = vector :=
  Finsupp.finsetInclude_restrict_of_support_subset ℤ support vector supportContains

example :
    Finsupp.finsetRestrict ℤ support vector ⟨2, by simp [support]⟩ = (3 : ℤ) := by
  simp [Finsupp.finsetRestrict_apply, vector]

example :
    Finsupp.finsetInclude ℤ support (Finsupp.finsetRestrict ℤ support vector) 5 = (-1 : ℤ) := by
  rw [inclusionRestriction]
  simp [vector]

example :
    Finsupp.finsetInclude ℤ support (Finsupp.finsetRestrict ℤ support vector) 7 = (0 : ℤ) := by
  rw [inclusionRestriction]
  simp [vector]

private def diagonal23 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 3]
private def standardTwo := Pi.basisFun ℤ (Fin 2)
private def diagonalMap : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  Matrix.toLin standardTwo standardTwo diagonal23

private lemma increasing_fin_two (e : Fin 2 ↪o Fin 2) (i : Fin 2) : e i = i := by
  have hl : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 2) < 1)
  have hb0 : (e 0).val < 2 := (e 0).isLt
  have hb1 : (e 1).val < 2 := (e 1).isLt
  have h0 : (e 0).val = 0 := by omega
  have h1 : (e 1).val = 1 := by omega
  fin_cases i
  · exact Fin.ext h0
  · exact Fin.ext h1

private lemma diagonal23_minor (sr sc : Set.powersetCard (Fin 2) 2) :
    (diagonal23.submatrix (Set.powersetCard.ofFinEmbEquiv.symm sr)
      (Set.powersetCard.ofFinEmbEquiv.symm sc)).det = 6 := by
  have hr : (Set.powersetCard.ofFinEmbEquiv.symm sr : Fin 2 → Fin 2) = id :=
    funext (increasing_fin_two _)
  have hc : (Set.powersetCard.ofFinEmbEquiv.symm sc : Fin 2 → Fin 2) = id :=
    funext (increasing_fin_two _)
  change (diagonal23.submatrix
    (Set.powersetCard.ofFinEmbEquiv.symm sr : Fin 2 → Fin 2)
    (Set.powersetCard.ofFinEmbEquiv.symm sc : Fin 2 → Fin 2)).det = 6
  rw [hr, hc]
  decide

private lemma diagonal23_minorIdeal :
    Matrix.minorIdeal 2 diagonal23 = Ideal.span ({6} : Set ℤ) := by
  rw [Matrix.minorIdeal_eq_span_ordered]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨sr, sc⟩, rfl⟩
    exact Ideal.subset_span (Set.mem_singleton_iff.mpr (diagonal23_minor sr sc))
  · rw [Ideal.span_le]
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    let s : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, by simp⟩
    exact Ideal.subset_span ⟨(s, s), diagonal23_minor s s⟩

private def diagonalWord : ⋀[ℤ]^2 (Fin 2 → ℤ) :=
  exteriorPower.ιMulti ℤ 2 ![Pi.single 0 1, Pi.single 1 1]

private def diagonalReader : Module.Dual ℤ (⋀[ℤ]^2 (Fin 2 → ℤ)) :=
  exteriorPower.pairingDual ℤ (Fin 2 → ℤ) 2
    (exteriorPower.ιMulti ℤ 2 ![LinearMap.proj 0, LinearMap.proj 1])

private lemma diagonalCoordinate :
    diagonalReader (exteriorPower.map 2 diagonalMap diagonalWord) = 6 := by
  norm_num [diagonalReader, diagonalWord, diagonalMap, standardTwo, diagonal23,
    exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti,
    Matrix.toLin_eq_toLin', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.det_fin_two]

/-- The degree-two coefficient of the literal diagonal map is six, and the public
map-to-matrix comparison identifies both determinantal ideals with the proper ideal `(6)`. -/
example : diagonalReader (exteriorPower.map 2 diagonalMap diagonalWord) = 6 ∧
    diagonalMap.determinantalIdeal 2 = Matrix.minorIdeal 2 diagonal23 ∧
    diagonalMap.determinantalIdeal 2 = Ideal.span ({6} : Set ℤ) ∧
    Matrix.minorIdeal 2 diagonal23 = Ideal.span ({6} : Set ℤ) := by
  have hm : LinearMap.toMatrix standardTwo standardTwo diagonalMap = diagonal23 :=
    LinearMap.toMatrix_toLin standardTwo standardTwo diagonal23
  have hb : diagonalMap.determinantalIdeal 2 = Matrix.minorIdeal 2 diagonal23 := by
    simpa only [hm] using
      LinearMap.determinantalIdeal_eq_minorIdeal standardTwo standardTwo diagonalMap 2
  exact ⟨diagonalCoordinate, hb, hb.trans diagonal23_minorIdeal, diagonal23_minorIdeal⟩

private def finiteLeft : support → ℤ :=
  Finsupp.finsetRestrict ℤ support (Finsupp.single 2 1)
private def finiteRight : support → ℤ :=
  Finsupp.finsetRestrict ℤ support (Finsupp.single 5 1)
private def finiteWord : ⋀[ℤ]^2 (support → ℤ) :=
  exteriorPower.ιMulti ℤ 2 ![finiteLeft, finiteRight]
private def ambientWord : ⋀[ℤ]^2 (ℕ →₀ ℤ) :=
  exteriorPower.ιMulti ℤ 2 ![Finsupp.single 2 1, Finsupp.single 5 1]
private def finiteReader : Module.Dual ℤ (⋀[ℤ]^2 (support → ℤ)) :=
  exteriorPower.pairingDual ℤ (support → ℤ) 2
    (exteriorPower.ιMulti ℤ 2 ![LinearMap.proj ⟨2, by simp [support]⟩,
      LinearMap.proj ⟨5, by simp [support]⟩])
private def ambientReader : Module.Dual ℤ (⋀[ℤ]^2 (ℕ →₀ ℤ)) :=
  exteriorPower.pairingDual ℤ (ℕ →₀ ℤ) 2
    (exteriorPower.ιMulti ℤ 2 ![FunLike.evalLinearMap ℤ (ℕ →₀ ℤ) 2,
      FunLike.evalLinearMap ℤ (ℕ →₀ ℤ) 5])

private lemma finiteCoordinate : finiteReader finiteWord = 1 := by
  norm_num [finiteReader, finiteWord, finiteLeft, finiteRight,
    exteriorPower.pairingDual_ιMulti_ιMulti, Finsupp.finsetRestrict_apply, Matrix.det_fin_two]
private lemma ambientCoordinate : ambientReader ambientWord = 1 := by
  norm_num [ambientReader, ambientWord, exteriorPower.pairingDual_ιMulti_ιMulti,
    Matrix.det_fin_two, FunLike.evalLinearMap_apply, Finsupp.single_apply]

private lemma finiteExtension :
    exteriorPower.map 2 (Finsupp.finsetInclude ℤ support) finiteWord = ambientWord := by
  have hl : Finsupp.finsetInclude ℤ support finiteLeft = Finsupp.single 2 1 :=
    Finsupp.finsetInclude_restrict_of_support_subset ℤ support _ (by simp [support])
  have hr : Finsupp.finsetInclude ℤ support finiteRight = Finsupp.single 5 1 :=
    Finsupp.finsetInclude_restrict_of_support_subset ℤ support _ (by simp [support])
  rw [finiteWord, exteriorPower.map_apply_ιMulti]
  apply congrArg (exteriorPower.ιMulti ℤ 2)
  funext i
  fin_cases i
  · exact hl
  · exact hr

private lemma finiteRetraction :
    exteriorPower.map 2 (Finsupp.finsetRestrict ℤ support) ambientWord = finiteWord := by
  rw [ambientWord, exteriorPower.map_apply_ιMulti]
  apply congrArg (exteriorPower.ιMulti ℤ 2)
  funext i
  fin_cases i <;> rfl

/-- Degree-two extension and its exposed split preserve a nonzero wedge on two distinct
coordinates inside the genuinely infinite ambient coordinate type `ℕ`. -/
example : exteriorPower.map 2 (Finsupp.finsetRestrict ℤ support)
      (exteriorPower.map 2 (Finsupp.finsetInclude ℤ support) finiteWord) = finiteWord ∧
    exteriorPower.map 2 (Finsupp.finsetInclude ℤ support) finiteWord = ambientWord ∧
    finiteReader finiteWord = 1 ∧ ambientReader ambientWord = 1 ∧
    finiteWord ≠ 0 ∧ ambientWord ≠ 0 := by
  refine ⟨(congrArg (exteriorPower.map 2 (Finsupp.finsetRestrict ℤ support))
    finiteExtension).trans finiteRetraction, finiteExtension, finiteCoordinate,
    ambientCoordinate, ?_, ?_⟩
  · intro h
    have hv := finiteCoordinate
    rw [h, map_zero] at hv
    exact (by decide : (0 : ℤ) ≠ 1) hv
  · intro h
    have hv := ambientCoordinate
    rw [h, map_zero] at hv
    exact (by decide : (0 : ℤ) ≠ 1) hv

end MathlibExtTest.ExteriorCoalgebra
