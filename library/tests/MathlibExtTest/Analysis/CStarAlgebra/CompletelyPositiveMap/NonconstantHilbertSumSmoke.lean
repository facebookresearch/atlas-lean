/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.OfFiniteGram
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.HilbertSum
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.UnitalBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# A nonconstant Hilbert family of unital CP averaging maps

The source is the stock complex product algebra. The fibre maps average its
coordinates with weights 9/25 and 16/25, exchanged after index zero. The index
set is genuinely infinite. Actual complex vectors witness the diagonal action
and failure of multiplication, with the stock product and Hilbert norms.
A positive two-by-two Gram matrix has nonreal off-diagonal entries; its
bounded-family and Hilbert-sum images are tested at matrix level.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators CStarAlgebra ENNReal Matrix

namespace MathlibExtTest.CPNonconstantHilbertSum

private abbrev Source := ℂ × ℂ
private abbrev ScalarOperator := ℂ →L[ℂ] ℂ
private abbrev HilbertVector := lp (fun _ : ℕ => ℂ) 2

private abbrev sourceOrder : PartialOrder Source := CStarAlgebra.spectralOrder Source
private theorem sourceStarOrder : @StarOrderedRing Source _ sourceOrder _ :=
  CStarAlgebra.spectralOrderedRing Source
private abbrev complexOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
private theorem complexStarOrder : @StarOrderedRing ℂ _ complexOrder _ :=
  CStarAlgebra.spectralOrderedRing ℂ
private abbrev operatorOrder : PartialOrder ScalarOperator :=
  CStarAlgebra.spectralOrder ScalarOperator
private theorem operatorStarOrder : @StarOrderedRing ScalarOperator _ operatorOrder _ :=
  CStarAlgebra.spectralOrderedRing ScalarOperator
attribute [local instance] sourceOrder sourceStarOrder complexOrder complexStarOrder
attribute [local instance] operatorOrder operatorStarOrder

private abbrev OperatorFamily := lp (fun _ : ℕ => ScalarOperator) ∞
private abbrev familyOrder : PartialOrder OperatorFamily :=
  CStarAlgebra.spectralOrder OperatorFamily
private theorem familyStarOrder : @StarOrderedRing OperatorFamily _ familyOrder _ :=
  CStarAlgebra.spectralOrderedRing OperatorFamily
private abbrev SumOperator := HilbertVector →L[ℂ] HilbertVector
private abbrev sumOrder : PartialOrder SumOperator := CStarAlgebra.spectralOrder SumOperator
private theorem sumStarOrder : @StarOrderedRing SumOperator _ sumOrder _ :=
  CStarAlgebra.spectralOrderedRing SumOperator
attribute [local instance] familyOrder familyStarOrder sumOrder sumStarOrder

private def averageLinear (s t : ℂ) : Source →ₗ[ℂ] ℂ where
  toFun a := star s * s * a.1 + star t * t * a.2
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
    ring

private theorem weightedGramFactor (n : ℕ) (s : ℂ) (a b : Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n,
      star (b i) * (star s * s * (star (a i) * a j)) * b j) =
      star (∑ i : Fin n, a i * s * b i) * (∑ j : Fin n, a j * s * b j) := by
  rw [star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [star_mul]
  ring

private theorem averageGram (s t : ℂ) (n : ℕ) (a : Fin n → Source) (b : Fin n → ℂ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      star (b i) * averageLinear s t (star (a i) * a j) * b j := by
  change 0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) *
    (star s * s * (star ((a i).1) * (a j).1) +
      star t * t * (star ((a i).2) * (a j).2)) * b j
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [weightedGramFactor n s (fun i => (a i).1) b,
    weightedGramFactor n t (fun i => (a i).2) b]
  exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)

private abbrev averageCP (s t : ℂ) : CompletelyPositiveMap.Canonical Source ℂ :=
  CompletelyPositiveMap.ofFiniteGram (averageLinear s t) (averageGram s t)

private abbrev scalarCP : CompletelyPositiveMap.Canonical ℂ ScalarOperator :=
  CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
    (StarAlgHom.ofId ℂ ScalarOperator).toNonUnitalStarAlgHom

private theorem scalarCP_apply (c z : ℂ) : scalarCP c z = c * z := by
  change (algebraMap ℂ ScalarOperator c) z = c * z
  simp [Algebra.algebraMap_eq_smul_one]

private abbrev stateCP (s t : ℂ) : CompletelyPositiveMap.Canonical Source ScalarOperator :=
  CompletelyPositiveMap.comp scalarCP (averageCP s t)

private theorem stateCP_apply (s t : ℂ) (a : Source) (z : ℂ) :
    stateCP s t a z = (star s * s * a.1 + star t * t * a.2) * z := by
  change scalarCP (averageCP s t a) z = _
  rw [scalarCP_apply, CompletelyPositiveMap.ofFiniteGram_apply]
  rfl

private def family (n : ℕ) : CompletelyPositiveMap.Canonical Source ScalarOperator :=
  if n = 0 then stateCP ((3 / 5 : ℝ) : ℂ) ((4 / 5 : ℝ) : ℂ)
  else stateCP ((4 / 5 : ℝ) : ℂ) ((3 / 5 : ℝ) : ℂ)

private theorem family_one (n : ℕ) : family n 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  by_cases h : n = 0 <;> norm_num [family, h, scalarCP_apply, averageLinear]

private theorem family_bound (n : ℕ) (a : Source) : ‖family n a‖ ≤ ‖a‖ :=
  CompletelyPositiveMap.norm_canonical_apply_le_of_unital (family n)
    (by rw [family_one n]; simp) a

private abbrev boundedFamily : CompletelyPositiveMap.Canonical Source OperatorFamily :=
  CompletelyPositiveMap.lpFamily family family_bound

private abbrev sumCP : CompletelyPositiveMap.Canonical Source
    (HilbertVector →L[ℂ] HilbertVector) :=
  CompletelyPositiveMap.hilbertSum family family_bound

private theorem sumCP_apply (a : Source) (z : HilbertVector) (n : ℕ) :
    sumCP a z n = family n a (z n) :=
  CompletelyPositiveMap.hilbertSum_apply family family_bound a z n

private def projection : Source := (1, 0)
private def input : Source := (2 * Complex.I, 1 - Complex.I)
private def unitZero : HilbertVector := lp.single 2 0 1
private def unitOne : HilbertVector := lp.single 2 1 1
private def packet : HilbertVector :=
  lp.single 2 0 (1 + Complex.I) + lp.single 2 1 (2 - Complex.I)

example : family 0 projection 1 ≠ family 1 projection 1 := by
  norm_num [family, scalarCP_apply, averageLinear, projection]

example : sumCP input packet 0 = 14 / 25 + (18 / 25) * Complex.I ∧
    sumCP input packet 1 = 41 / 25 + (37 / 25) * Complex.I := by
  constructor <;> norm_num [sumCP_apply, family, scalarCP_apply, averageLinear, input,
    packet, lp.single_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example : sumCP (projection * projection) ≠ sumCP projection * sumCP projection := by
  intro h
  have hZero := congrArg (fun T : HilbertVector →L[ℂ] HilbertVector => T unitZero 0) h
  change sumCP (projection * projection) unitZero 0 =
    sumCP projection (sumCP projection unitZero) 0 at hZero
  norm_num [sumCP_apply, family, scalarCP_apply, averageLinear, projection, unitZero,
    lp.single_apply] at hZero

example : sumCP 1 = 1 :=
  CompletelyPositiveMap.hilbertSum_one family family_bound family_one

private abbrev SourceMatrix := CStarMatrix (Fin 2) (Fin 2) Source
private def gramRoot : SourceMatrix :=
  CStarMatrix.ofMatrix !![(1, Complex.I), (Complex.I, 1); (0, 0), (0, 0)]
private def gram : SourceMatrix := star gramRoot * gramRoot

private theorem gram_nonneg : 0 ≤ gram := star_mul_self_nonneg gramRoot

private theorem gram_offdiag : gram 0 1 = (Complex.I, -Complex.I) := by
  simp [gram, gramRoot, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two,
    Prod.star_def, Prod.mul_def, Prod.add_def]

private theorem gram_family_coordinate (n : ℕ) :
    CStarMatrix.lpCoordinate (gram.map boundedFamily) n = gram.map (family n) := by
  apply CStarMatrix.ext
  intro i j
  simp only [CStarMatrix.lpCoordinate_apply, CStarMatrix.map_apply]
  exact CompletelyPositiveMap.lpFamily_apply family family_bound (gram i j) n

example : 0 ≤ gram.map boundedFamily ∧ 0 ≤ gram.map sumCP := by
  constructor
  · exact boundedFamily.map_cstarMatrix_nonneg gram gram_nonneg
  · exact sumCP.map_cstarMatrix_nonneg gram gram_nonneg

example : 0 ≤ gram.map boundedFamily := by
  apply CStarMatrix.nonneg_of_lpCoordinate_nonneg
  intro n
  rw [gram_family_coordinate n]
  exact (family n).map_cstarMatrix_nonneg gram gram_nonneg

example : (CStarMatrix.lpCoordinate (gram.map boundedFamily) 0) 0 1 (1 : ℂ) =
      -(7 / 25 : ℂ) * Complex.I ∧
    (CStarMatrix.lpCoordinate (gram.map boundedFamily) 1) 0 1 (1 : ℂ) =
      (7 / 25 : ℂ) * Complex.I := by
  constructor
  · rw [gram_family_coordinate 0, CStarMatrix.map_apply, gram_offdiag]
    norm_num [family, scalarCP_apply, averageLinear] <;> ring
  · rw [gram_family_coordinate 1, CStarMatrix.map_apply, gram_offdiag]
    norm_num [family, scalarCP_apply, averageLinear] <;> ring

example : (gram.map sumCP) 0 1 unitZero 0 = -(7 / 25 : ℂ) * Complex.I ∧
    (gram.map sumCP) 0 1 unitOne 1 = (7 / 25 : ℂ) * Complex.I := by
  constructor <;> rw [CStarMatrix.map_apply, gram_offdiag, sumCP_apply]
  · norm_num [family, scalarCP_apply, averageLinear, unitZero, lp.single_apply] <;> ring
  · norm_num [family, scalarCP_apply, averageLinear, unitOne, lp.single_apply] <;> ring

private theorem input_norm : ‖input‖ = 2 := by
  have hLeft : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
  have hRight : ‖(1 : ℂ) - Complex.I‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) - Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I‖ := norm_sub_le _ _
      _ = 2 := by norm_num
  change max ‖(2 : ℂ) * Complex.I‖ ‖(1 : ℂ) - Complex.I‖ = 2
  rw [hLeft, max_eq_left hRight]

example : ‖unitZero‖ = 1 ∧ ‖sumCP input‖ ≤ 2 := by
  constructor
  · simpa [unitZero] using
      lp.norm_single (E := fun _ : ℕ => ℂ) (by norm_num : 0 < (2 : ℝ≥0∞)) 0 (1 : ℂ)
  · calc
      ‖sumCP input‖ ≤ ‖input‖ :=
        CompletelyPositiveMap.norm_hilbertSum_apply_le family family_bound input
      _ = 2 := input_norm

private abbrev EmptyVector := lp (fun _ : Fin 0 => ℂ) 2
private abbrev emptyFamily (i : Fin 0) : CompletelyPositiveMap.Canonical Source ScalarOperator :=
  Fin.elim0 i
private abbrev emptySum : CompletelyPositiveMap.Canonical Source
    (EmptyVector →L[ℂ] EmptyVector) :=
  CompletelyPositiveMap.hilbertSum emptyFamily (fun i a => Fin.elim0 i)

example : ‖emptySum input‖ = 0 := by
  have h : emptySum input = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    apply lp.ext
    funext i
    exact Fin.elim0 i
  rw [h]
  exact norm_zero

private abbrev ZeroFibre := EuclideanSpace ℂ (Fin 0)
private abbrev zeroCP : CompletelyPositiveMap.Canonical Source
    (ZeroFibre →L[ℂ] ZeroFibre) :=
  CompletelyPositiveMap.ofFiniteGram 0 (by intro n a b; simp)
private theorem zero_bound (n : ℕ) (a : Source) : ‖zeroCP a‖ ≤ ‖a‖ := by
  have h : zeroCP a = 0 := Subsingleton.elim _ _
  rw [h, norm_zero]
  exact norm_nonneg a
private abbrev zeroSum := CompletelyPositiveMap.hilbertSum
  (H := fun _ : ℕ => ZeroFibre) (fun _ => zeroCP) zero_bound

example : ‖zeroSum input‖ = 0 := by
  have h : zeroSum input = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    apply lp.ext
    funext n
    exact Subsingleton.elim _ _
  rw [h]
  exact norm_zero

private abbrev scalarZeroCP : CompletelyPositiveMap.Canonical Source ScalarOperator :=
  CompletelyPositiveMap.ofFiniteGram 0 (by intro n a b; simp)
private theorem scalarZeroCP_apply (a : Source) : scalarZeroCP a = 0 := by
  rw [CompletelyPositiveMap.ofFiniteGram_apply]
  rfl
private theorem scalarZero_bound (n : ℕ) (a : Source) : ‖scalarZeroCP a‖ ≤ ‖a‖ := by
  rw [scalarZeroCP_apply, norm_zero]
  exact norm_nonneg a
private abbrev nonunitalSum := CompletelyPositiveMap.hilbertSum
  (H := fun _ : ℕ => ℂ) (fun _ => scalarZeroCP) scalarZero_bound
private theorem nonunitalSum_zero (a : Source) : nonunitalSum a = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  apply lp.ext
  funext n
  simp only [CompletelyPositiveMap.hilbertSum_apply, scalarZeroCP_apply,
    zero_apply, lp.coeFn_zero, Pi.zero_apply]

example : nonunitalSum 1 ≠ 1 ∧ ‖nonunitalSum input‖ = 0 := by
  constructor
  · intro h
    have hZero := congrArg (fun T : HilbertVector →L[ℂ] HilbertVector => T unitZero 0) h
    simp [nonunitalSum_zero, unitZero, lp.single_apply] at hZero
  · rw [nonunitalSum_zero]
    exact norm_zero

end MathlibExtTest.CPNonconstantHilbertSum
