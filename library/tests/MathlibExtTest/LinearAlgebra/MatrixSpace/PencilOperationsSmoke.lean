/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.MatrixSpace.DataReduction
public import MathlibExt.LinearAlgebra.MatrixSpace.FirstExit
public import MathlibExt.LinearAlgebra.MatrixSpace.RankBounds
public import MathlibExt.LinearAlgebra.MatrixSpace.RankIncrement
public import MathlibExt.LinearAlgebra.Matrix.KroneckerRank
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Module Submodule
open scoped BigOperators Kronecker

namespace PencilOperationsSmoke

private def unitFamily : Fin 1 → Matrix (Fin 1) (Fin 1) ℚ := fun _ => 1
private def selector : Fin 1 ↪ Fin 1 := Function.Embedding.refl _
private def initialCoefficient : Fin 1 → ℚ := fun _ => 1
private def twoGrid : Fin 2 → ℚ := ![0, 1]
private def zeroGrid : Fin 1 → ℚ := fun _ => 0

private theorem selectedMinor_unitFamily (a : Fin 1 → ℚ) :
    Matrix.selectedMinor unitFamily selector selector a = a 0 := by
  rw [Matrix.selectedMinor, Matrix.det_fin_one]
  simp [Fintype.linearCombination_apply, unitFamily, selector]

-- These are evaluations of the executable definitions, not supplied search certificates.
example :
    Matrix.selectedMinor unitFamily selector selector initialCoefficient = 1 := by
  simpa [initialCoefficient] using selectedMinor_unitFamily initialCoefficient

example :
    Matrix.minorGridSearch unitFamily twoGrid selector selector initialCoefficient 0 [0, 1] =
      (some 1, [0, 1]) ∧
    Matrix.minorGridSearch unitFamily twoGrid selector selector initialCoefficient 0 [1, 0] =
      (some 1, [1]) := by
  norm_num [Matrix.minorGridSearch, selectedMinor_unitFamily, twoGrid]

example :
    ((Matrix.reduceMinorGridWithTrace unitFamily twoGrid selector selector
        initialCoefficient).1.map (fun a => a 0)) = some 1 ∧
      (Matrix.reduceMinorGridWithTrace unitFamily twoGrid selector selector
        initialCoefficient).2 = [(0, 0), (0, 1)] ∧
      (Matrix.reduceMinorGrid unitFamily twoGrid selector selector
        initialCoefficient).map (fun a => a 0) = some 1 := by
  norm_num [Matrix.reduceMinorGridWithTrace, Matrix.reduceMinorGrid,
    Matrix.minorGridReduceOn, Matrix.minorGridSearch, selectedMinor_unitFamily,
    twoGrid, List.finRange]

-- Here N = r = 1: the initial minor is nonzero, but the sole grid point annihilates it.
example :
    Matrix.minorGridSearch unitFamily zeroGrid selector selector initialCoefficient 0 [0] =
      (none, [0]) ∧
      ((Matrix.reduceMinorGridWithTrace unitFamily zeroGrid selector selector
        initialCoefficient).1.map (fun a => a 0)) = none ∧
      (Matrix.reduceMinorGridWithTrace unitFamily zeroGrid selector selector
        initialCoefficient).2 = [(0, 0)] := by
  norm_num [Matrix.reduceMinorGridWithTrace, Matrix.minorGridReduceOn,
    Matrix.minorGridSearch, selectedMinor_unitFamily, zeroGrid, List.finRange]

noncomputable section

example (q : ℚ) :
    (Matrix.coordinateMinorPolynomial unitFamily selector selector initialCoefficient 0).eval q =
      q := by
  rw [Matrix.coordinateMinorPolynomial_eval, selectedMinor_unitFamily]
  simp

private def rowOne : Fin 1 → ℚ := fun _ => 1
private def rowSeven : Fin 1 → ℚ := fun _ => 7

private def firstLine : Submodule ℚ (Fin 1 × Fin 2 → ℚ) :=
  Submodule.span ℚ {LinearMap.columnInsert (0 : Fin 2) rowOne}

private theorem firstLine_projected :
    firstLine.projectedColumnSpace = ⊤ := by
  apply top_unique
  intro y _
  have hrow : rowOne ∈ firstLine.projectedColumnSpace := by
    have h : (fun k : Fin 1 => LinearMap.columnInsert (0 : Fin 2) rowOne (k, 0)) ∈
        firstLine.projectedColumnSpace :=
      Submodule.mem_iSup_of_mem (0 : Fin 2) (Submodule.mem_map_of_mem
        (Submodule.subset_span (Set.mem_singleton (LinearMap.columnInsert (0 : Fin 2) rowOne))))
    simpa [firstLine, LinearMap.columnInsert_apply] using h
  have hy : y = y 0 • rowOne := by
    funext i
    fin_cases i
    simp [rowOne]
  rw [hy]
  exact firstLine.projectedColumnSpace.smul_mem _ hrow

example :
    LinearMap.columnInsert (0 : Fin 2) rowSeven (0, 0) = 7 ∧
      LinearMap.columnInsert (0 : Fin 2) rowSeven (0, 1) = 0 ∧
      LinearMap.funLeft ℚ ℚ (fun i : Fin 1 => (i, (0 : Fin 2)))
        (LinearMap.columnInsert (0 : Fin 2) rowSeven) = rowSeven := by
  simp [LinearMap.columnInsert_apply, LinearMap.funLeft_columnInsert, rowSeven]

example :
    firstLine.projectedColumnSpace = ⊤ ∧ firstLine.kroneckerSaturation = ⊤ := by
  constructor
  · exact firstLine_projected
  · rw [Submodule.kroneckerSaturation_eq_columnAmplification, firstLine_projected,
      Submodule.columnAmplification_top]

example :
    LinearMap.columnInsert (1 : Fin 2) rowSeven ∈ firstLine.kroneckerSaturation ∧
      LinearMap.columnInsert (1 : Fin 2) rowSeven ∉ firstLine := by
  constructor
  · rw [Submodule.kroneckerSaturation_eq_columnAmplification, firstLine_projected,
      Submodule.columnAmplification_top]
    exact Submodule.mem_top
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    have hv := congrFun ha (0, (1 : Fin 2))
    norm_num [LinearMap.columnInsert_apply, rowOne, rowSeven] at hv

private def amplified :
    (⊤ : Submodule ℚ (Fin 1 → ℚ)).columnAmplification (Fin 2) :=
  ⟨LinearMap.columnInsert (0 : Fin 2) rowSeven,
    Submodule.columnInsert_mem_columnAmplification Submodule.mem_top (0 : Fin 2)⟩

example :
    ((Submodule.columnAmplificationEquiv (⊤ : Submodule ℚ (Fin 1 → ℚ))
        (Fin 2) amplified) 0).1 0 = 7 ∧
      ((Submodule.columnAmplificationEquiv (⊤ : Submodule ℚ (Fin 1 → ℚ))
        (Fin 2) amplified) 1).1 0 = 0 := by
  norm_num [Submodule.columnAmplificationEquiv, amplified,
    LinearMap.columnInsert_apply, rowSeven]

private def amplifiedColumns : Fin 2 → (⊤ : Submodule ℚ (Fin 1 → ℚ)) :=
  ![⟨rowSeven, Submodule.mem_top⟩, ⟨0, Submodule.mem_top⟩]

example :
    ((Submodule.columnAmplificationEquiv (⊤ : Submodule ℚ (Fin 1 → ℚ))
        (Fin 2)).symm amplifiedColumns).1 = LinearMap.columnInsert (0 : Fin 2) rowSeven := by
  funext p
  rcases p with ⟨i, a⟩
  fin_cases i
  fin_cases a <;>
    simp [Submodule.columnAmplificationEquiv, amplifiedColumns,
      LinearMap.columnInsert_apply, rowSeven]

private def unitMatrixSpace : Submodule ℚ (Matrix (Fin 1) (Fin 1) ℚ) :=
  Submodule.span ℚ {1}

example :
    Matrix.single ((0 : Fin 1), (0 : Fin 2)) (0, 1) (1 : ℚ) ∈
      Matrix.kroneckerBlowup unitMatrixSpace (Fin 2) := by
  apply Matrix.mem_kroneckerBlowup_iff.mpr
  intro a b
  apply Submodule.mem_span_singleton.mpr
  refine ⟨(Matrix.single (0 : Fin 2) 1 (1 : ℚ)) a b, ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.single, smul_eq_mul]

example :
    ((⊤ : Submodule ℚ (Fin 1 → ℚ)).columnAmplification
      (Fin 0)).projectedColumnSpace = ⊥ ∧
      ((⊤ : Submodule ℚ (Fin 1 → ℚ)).columnAmplification
        (Fin 0)).projectedColumnSpace ≠ ⊤ := by
  have h :
      ((⊤ : Submodule ℚ (Fin 1 → ℚ)).columnAmplification
        (Fin 0)).projectedColumnSpace = ⊥ := by
    simp [Submodule.projectedColumnSpace]
  exact ⟨h, by rw [h]; exact bot_ne_top⟩

example :
    Submodule.map₂ (Matrix.mulVecBilin ℚ ℚ)
      (Matrix.kroneckerBlowup unitMatrixSpace (Fin 0))
      ((⊤ : Submodule ℚ (Fin 1 → ℚ)).columnAmplification (Fin 0)) =
        (⊥ : Submodule ℚ (Fin 1 × Fin 0 → ℚ)) := by
  rw [Matrix.kroneckerBlowup_image_columnAmplification]
  ext x
  have hx : x = 0 := Subsingleton.elim _ _
  simp [hx]

private def shiftCoefficients : Fin 2 → Matrix (Fin 1) (Fin 1) ℚ :=
  ![2 • (1 : Matrix (Fin 1) (Fin 1) ℚ), 3 • 1]

example :
    Matrix.wongShift (R := ℚ) (k := 1) (q := 2) (by decide) (Fin.last 1) =
      Matrix.single 0 1 1 := by
  simpa using Matrix.wongShift_full_last (R := ℚ) 1

example :
    (finRotate 2 (Fin.castLE (by decide : 2 ≤ 2) (1 : Fin 2))).val = 0 ∧
      (finRotate 2 (Fin.castLE (by decide : 2 ≤ 2) (0 : Fin 2))).val ≠ 0 := by
  constructor
  · exact (Matrix.wongShift_wrap_iff (k := 1) (r := 1) (q := 2)
      (by decide) (by decide) (by decide) (1 : Fin 2)).mpr (by decide)
  · intro h
    have hlast := (Matrix.wongShift_wrap_iff (k := 1) (r := 1) (q := 2)
      (by decide) (by decide) (by decide) (0 : Fin 2)).mp h
    have hne : (0 : Fin 2) ≠ Fin.last 1 := by decide
    exact hne hlast.1

example :
    Matrix.wongShiftSum shiftCoefficients (by decide : 2 ≤ 2) *ᵥ
        LinearMap.columnInsert (0 : Fin 2) rowSeven =
      LinearMap.columnInsert (1 : Fin 2) (fun _ : Fin 1 => (14 : ℚ)) ∧
      Matrix.wongShiftSum shiftCoefficients (by decide : 2 ≤ 2) *ᵥ
        LinearMap.columnInsert (1 : Fin 2) rowSeven =
      LinearMap.columnInsert (0 : Fin 2) (fun _ : Fin 1 => (21 : ℚ)) := by
  have h0 : finRotate 2 (0 : Fin 2) = 1 := by decide
  have h1 : finRotate 2 (1 : Fin 2) = 0 := by decide
  constructor
  · have h := Matrix.wongShiftSum_columnInsert shiftCoefficients
      (by decide : 2 ≤ 2) (0 : Fin 2) rowSeven
    calc
      _ = LinearMap.columnInsert (1 : Fin 2) ((2 : ℚ) • rowSeven) := by
        simpa [Fin.castLE_rfl, h0, shiftCoefficients, Matrix.smul_mulVec,
          Matrix.one_mulVec] using h
      _ = LinearMap.columnInsert (1 : Fin 2) (fun _ : Fin 1 => (14 : ℚ)) := by
        congr 1
        funext i
        norm_num [rowSeven]
  · have h := Matrix.wongShiftSum_columnInsert shiftCoefficients
      (by decide : 2 ≤ 2) (1 : Fin 2) rowSeven
    calc
      _ = LinearMap.columnInsert (0 : Fin 2) ((3 : ℚ) • rowSeven) := by
        simpa [Fin.castLE_rfl, h1, shiftCoefficients, Matrix.smul_mulVec,
          Matrix.one_mulVec] using h
      _ = LinearMap.columnInsert (0 : Fin 2) (fun _ : Fin 1 => (21 : ℚ)) := by
        congr 1
        funext i
        norm_num [rowSeven]

-- The same regular rational pencil with a singular base as PencilBoundarySmoke.
private def base : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![1, 0]
private def direction : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![0, 1]
private def exitVector : Fin 2 → ℚ := ![0, 1]
private def escapeLine : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {exitVector}

private theorem base_mulVec (v : Fin 2 → ℚ) : base *ᵥ v = ![v 0, 0] := by
  ext i
  fin_cases i <;> simp [base, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem direction_mulVec (v : Fin 2 → ℚ) :
    direction *ᵥ v = v 1 • exitVector := by
  ext i
  fin_cases i <;> simp [direction, exitVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem base_exit : base *ᵥ exitVector = 0 := by
  rw [base_mulVec]
  ext i
  fin_cases i <;> simp [exitVector]

private theorem direction_exit : direction *ᵥ exitVector = exitVector := by
  rw [direction_mulVec]
  simp [exitVector]

private theorem exit_not_range : exitVector ∉ base.mulVecLin.range := by
  rintro ⟨v, hv⟩
  have h := congrFun hv (1 : Fin 2)
  simp [base_mulVec, exitVector] at h

private theorem exit_mem_first :
    exitVector ∈ LinearMap.secondWongSeq base.mulVecLin
      (Submodule.span ℚ {direction.mulVecLin}) 1 := by
  rw [LinearMap.secondWongSeq_one]
  have hc : direction.mulVecLin ∈ Submodule.span ℚ {direction.mulVecLin} :=
    Submodule.subset_span (Set.mem_singleton _)
  have hv : exitVector ∈ base.mulVecLin.ker := by
    change base *ᵥ exitVector = 0
    exact base_exit
  have h := Submodule.apply_mem_map₂
    (LinearMap.id : ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) →ₗ[ℚ]
      ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))) hc hv
  simpa only [LinearMap.id_apply, Matrix.mulVecLin_apply, direction_exit] using h

example :
    LinearMap.secondWongLimit base.mulVecLin
      (Submodule.span ℚ {direction.mulVecLin}) = escapeLine := by
  apply le_antisymm
  · have hp :
        Submodule.map₂ LinearMap.id (Submodule.span ℚ {direction.mulVecLin})
          (escapeLine.comap base.mulVecLin) ≤ escapeLine := by
      rw [Submodule.map₂_span_singleton_eq_map]
      rintro y ⟨x, hx, rfl⟩
      change direction *ᵥ x ∈ escapeLine
      rw [direction_mulVec]
      exact escapeLine.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))
    exact LinearMap.secondWongSeq_le_of_prefixed base.mulVecLin
      (Submodule.span ℚ {direction.mulVecLin}) hp _
  · apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact (LinearMap.secondWongSeq_le_limit base.mulVecLin
      (Submodule.span ℚ {direction.mulVecLin}) 1) exit_mem_first

example :
    ∃ t ∈ ({0, 1, 2} : Finset ℚ), base.rank < (base + t • direction).rank := by
  apply Matrix.exists_rank_lt_add_smul_of_uniform_chain base direction 0
    (fun _ : Fin 1 => exitVector) base_exit
  · intro i
    exact Fin.elim0 i
  · simpa only [direction_exit] using exit_not_range
  · norm_num

private theorem exit_ne_zero : exitVector ≠ 0 := by
  intro h
  have hv := congrFun h (1 : Fin 2)
  norm_num [exitVector] at hv

-- A nonzero, rank-one base annihilates a genuine one-dimensional shrunk subspace.
example :
    (base ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)).rank + 2 ≤ 4 := by
  let B : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) := Submodule.span ℚ {base}
  have hkill :
      Submodule.map₂ (Matrix.mulVecBilin ℚ ℚ) B escapeLine = ⊥ := by
    change Submodule.map₂ (Matrix.mulVecBilin ℚ ℚ)
      (Submodule.span ℚ {base}) escapeLine = ⊥
    rw [Submodule.map₂_span_singleton_eq_map]
    change escapeLine.map base.mulVecLin = ⊥
    rw [escapeLine, Submodule.map_span, Set.image_singleton]
    change Submodule.span ℚ {base *ᵥ exitVector} = ⊥
    rw [base_exit]
    simp
  have hdeficiency :
      Module.finrank ℚ (Submodule.map₂ (Matrix.mulVecBilin ℚ ℚ) B escapeLine) + 1 ≤
        Module.finrank ℚ escapeLine := by
    rw [hkill]
    have hdim : Module.finrank ℚ escapeLine = 1 := by
      rw [escapeLine]
      exact finrank_span_singleton exit_ne_zero
    rw [hdim]
    norm_num
  have hmem : base ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈
      Matrix.kroneckerBlowup B (Fin 2) :=
    Matrix.kronecker_mem_kroneckerBlowup
      (Submodule.subset_span (Set.mem_singleton base)) _
  simpa using Matrix.rank_add_mul_card_le_of_mem_kroneckerBlowup B escapeLine
    hdeficiency hmem

private def pencilSpace : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  Submodule.span ℚ {base, direction}

private def amplifiedBase :
    Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℚ :=
  base ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℚ)

private def amplifiedDirection :
    Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℚ :=
  direction ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℚ)

private def amplifiedExit : Fin 2 × Fin 1 → ℚ :=
  LinearMap.columnInsert (0 : Fin 1) exitVector

private theorem base_rank : base.rank = 1 := by
  rw [base, Matrix.rank_diagonal, Fintype.card_subtype]
  have hfilter :
      Finset.univ.filter (fun i : Fin 2 => (![1, 0] : Fin 2 → ℚ) i ≠ 0) = {0} := by
    ext i
    fin_cases i <;> simp
  rw [hfilter]
  exact Finset.card_singleton 0

private theorem amplified_exit_zero : amplifiedBase *ᵥ amplifiedExit = 0 := by
  rw [amplifiedBase, amplifiedExit, Matrix.kronecker_one_insert, base_exit, map_zero]

private theorem amplified_direction_exit :
    amplifiedDirection *ᵥ amplifiedExit = amplifiedExit := by
  rw [amplifiedDirection, amplifiedExit, Matrix.kronecker_one_insert, direction_exit]

private theorem amplified_exit_not_range :
    amplifiedExit ∉ amplifiedBase.mulVecLin.range := by
  rw [amplifiedBase, Matrix.range_kronecker_one]
  intro h
  have hv := (Submodule.mem_columnAmplification.mp h) (0 : Fin 1)
  have he : exitVector ∈ base.mulVecLin.range := by
    simpa [amplifiedExit, LinearMap.columnInsert_apply] using hv
  exact exit_not_range he

private theorem amplified_base_mem :
    amplifiedBase ∈ Matrix.kroneckerBlowup pencilSpace (Fin 1) := by
  exact Matrix.kronecker_mem_kroneckerBlowup
    (Submodule.subset_span (by simp)) _

private theorem amplified_direction_mem :
    amplifiedDirection ∈ Matrix.kroneckerBlowup pencilSpace (Fin 1) := by
  exact Matrix.kronecker_mem_kroneckerBlowup
    (Submodule.subset_span (by simp)) _

private theorem amplified_wong_escape :
    ¬LinearMap.secondWongLimit amplifiedBase.mulVecLin
      ((Matrix.kroneckerBlowup pencilSpace (Fin 1)).map
        (Matrix.mulVecBilin ℚ ℚ)) ≤ amplifiedBase.mulVecLin.range := by
  intro hcontain
  apply amplified_exit_not_range
  apply hcontain
  apply LinearMap.secondWongSeq_le_limit _ _ 1
  rw [LinearMap.secondWongSeq_one]
  have hC :
      amplifiedDirection.mulVecLin ∈
        (Matrix.kroneckerBlowup pencilSpace (Fin 1)).map (Matrix.mulVecBilin ℚ ℚ) := by
    exact Submodule.mem_map_of_mem amplified_direction_mem
  have hv : amplifiedExit ∈ amplifiedBase.mulVecLin.ker := by
    change amplifiedBase *ᵥ amplifiedExit = 0
    exact amplified_exit_zero
  have h := Submodule.apply_mem_map₂
    (LinearMap.id :
      ((Fin 2 × Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 × Fin 1 → ℚ)) →ₗ[ℚ]
        ((Fin 2 × Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 × Fin 1 → ℚ))) hC hv
  simpa only [LinearMap.id_apply, Matrix.mulVecLin_apply,
    amplified_direction_exit] using h

-- The full shift-or-pencil theorem produces a rank increase from actual escape data.
example :
    ∃ M : Matrix (Fin 2 × (Fin 1 × Fin 2)) (Fin 2 × (Fin 1 × Fin 2)) ℚ,
      M ∈ Matrix.kroneckerBlowup pencilSpace (Fin 1 × Fin 2) ∧ 2 < M.rank := by
  have hRank : amplifiedBase.rank = 1 * Fintype.card (Fin 1) := by
    rw [amplifiedBase, Matrix.rank_kronecker_one, base_rank]
  obtain ⟨k, hk, C, h, M, hM, hIncrease, hForm⟩ :=
    Matrix.exists_wongShift_rank_increment amplifiedBase pencilSpace 1 2
      amplified_base_mem hRank amplified_wong_escape (by decide)
      ({0, 1, 2, 3, 4} : Finset ℚ) (by norm_num)
  exact ⟨M, hM, by simpa using hIncrease⟩

end

end PencilOperationsSmoke
