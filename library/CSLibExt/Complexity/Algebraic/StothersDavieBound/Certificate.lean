/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.StothersDavieBound.Rating

/-!
# Tables for the fourth power of the Coppersmith–Winograd tensor

Ratings of blocks of the graded Coppersmith–Winograd tensor `cwGraded`, of its square and of its
fourth power, from tables of integers that satisfy the conditions of `LaserTable`, and the rating
$13907055113567564884 > 10^9 \cdot 7^{12}$ of the whole fourth power.
`TensorValuation.log_seven_lt_v_cwTensor` states that every valuation of `cwTensor` with
`TensorValuation.MatMulBound` exceeds $\log 7$.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.LaserMethod

open Real

universe u

noncomputable section

variable {F : Type u} [Field F]

/-! ### Blocks of the tensor and of its square -/

section Certificate

/-- $1000000000$ is a rating of the block of weights $(0, 0, 2)$ of `cwGraded F`. -/
private theorem rating_cw_002 (F : Type u) [Field F] :
    Rating ((cwGraded F).slice 0 0 2 (by decide)) 1000000000 :=
  rating_slice_zero (cwGraded F) (n := 1) (by
    change Fintype.card {i // (cwGraded ℚ).wt i = 0} = 1
    decide +kernel) (by decide +kernel)

/-- $1000000000$ is a rating of the block of weights $(0, 2, 0)$ of `cwGraded F`. -/
private theorem rating_cw_020 (F : Type u) [Field F] :
    Rating ((cwGraded F).slice 0 2 0 (by decide)) 1000000000 :=
  rating_slice_shift (rating_cw_002 F)

/-- $45617771230$ is a rating of the block of weights $(0, 1, 1)$ of `cwGraded F`. -/
private theorem rating_cw_011 (F : Type u) [Field F] :
    Rating ((cwGraded F).slice 0 1 1 (by decide)) 45617771230 :=
  rating_slice_zero (cwGraded F) (n := 5) (by
    change Fintype.card {i // (cwGraded ℚ).wt i = 1} = 5
    decide +kernel) (by decide +kernel)

/-- $45617771230$ is a rating of the block of weights $(1, 1, 0)$ of `cwGraded F`. -/
private theorem rating_cw_110 (F : Type u) [Field F] :
    Rating ((cwGraded F).slice 1 1 0 (by decide)) 45617771230 :=
  rating_slice_shift (rating_cw_011 F)

/-- $45617771230$ is a rating of the block of weights $(1, 0, 1)$ of `cwGraded F`. -/
private theorem rating_cw_101 (F : Type u) [Field F] :
    Rating ((cwGraded F).slice 1 0 1 (by decide)) 45617771230 :=
  rating_slice_shift (rating_cw_110 F)

/-- $1000000000$ is a rating of the block of weights $(0, 0, 4)$ of the square of `cwGraded F`. -/
private theorem rating_cwSq_004 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 0 0 4 (by decide)) 1000000000 :=
  rating_slice_zero (cwGraded F).sq (n := 1) (by
    change Fintype.card {i // (cwGraded ℚ).sq.wt i = 0} = 1
    decide +kernel) (by decide +kernel)

/-- $1000000000$ is a rating of the block of weights $(0, 4, 0)$ of the square of `cwGraded F`. -/
private theorem rating_cwSq_040 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 0 4 0 (by decide)) 1000000000 :=
  rating_slice_shift (rating_cwSq_004 F)

/-- $236419998655$ is a rating of the block of weights $(0, 1, 3)$ of the square of `cwGraded F`. -/
private theorem rating_cwSq_013 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 0 1 3 (by decide)) 236419998655 :=
  rating_slice_zero (cwGraded F).sq (n := 10) (by
    change Fintype.card {i // (cwGraded ℚ).sq.wt i = 1} = 10
    decide +kernel) (by decide +kernel)

/-- $236419998655$ is a rating of the block of weights $(1, 3, 0)$ of the square of `cwGraded F`. -/
private theorem rating_cwSq_130 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 1 3 0 (by decide)) 236419998655 :=
  rating_slice_shift (rating_cwSq_013 F)

/-- $2498075537213$ is a rating of the block of weights $(0, 2, 2)$ of the square of `cwGraded F`.
-/
private theorem rating_cwSq_022 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 0 2 2 (by decide)) 2498075537213 :=
  rating_slice_zero (cwGraded F).sq (n := 27) (by
    change Fintype.card {i // (cwGraded ℚ).sq.wt i = 2} = 27
    decide +kernel) (by decide +kernel)

/-- $2498075537213$ is a rating of the block of weights $(2, 2, 0)$ of the square of `cwGraded F`.
-/
private theorem rating_cwSq_220 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 2 2 0 (by decide)) 2498075537213 :=
  rating_slice_shift (rating_cwSq_022 F)

/-- $2498075537213$ is a rating of the block of weights $(2, 0, 2)$ of the square of `cwGraded F`.
-/
private theorem rating_cwSq_202 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 2 0 2 (by decide)) 2498075537213 :=
  rating_slice_shift (rating_cwSq_220 F)

/-- $236419998655$ is a rating of the block of weights $(0, 3, 1)$ of the square of `cwGraded F`. -/
private theorem rating_cwSq_031 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 0 3 1 (by decide)) 236419998655 :=
  rating_slice_zero (cwGraded F).sq (n := 10) (by
    change Fintype.card {i // (cwGraded ℚ).sq.wt i = 3} = 10
    decide +kernel) (by decide +kernel)

/-- $236419998655$ is a rating of the block of weights $(3, 1, 0)$ of the square of `cwGraded F`. -/
private theorem rating_cwSq_310 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 3 1 0 (by decide)) 236419998655 :=
  rating_slice_shift (rating_cwSq_031 F)

/-- $236419998655$ is a rating of the block of weights $(1, 0, 3)$ of the square of `cwGraded F`. -/
private theorem rating_cwSq_103 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 1 0 3 (by decide)) 236419998655 :=
  rating_slice_shift (rating_cwSq_310 F)

/-! ### The block (1, 1, 2) of the square -/

/-- The table for the block of weights $(1, 1, 2)$ of the square of `cwGraded`: row $i$ has labels
$(x_i, y_i, z_i)$ and stands for the product of the blocks of weights $(x_i, y_i, z_i)$ and
$(1 - x_i, 1 - y_i, 2 - z_i)$ of `cwGraded`; `a`, `b` and `c` list the weights of the label values
$0, 1, \dots$, values past the list weighing $0$; $s_i$ is $10^9$ times the score of row $i$; and
$l_i$ is the product of the ratings of its two blocks. It satisfies `Covers 2 1 1 2`
(`covers_cwSq_112`), `Score` at every row (`score_cwSq_112`) and `Result 8688866375128`
(`result_cwSq_112`). -/
private def table_cwSq_112 : LaserTable 4 where
  x i := [0, 0, 1, 1].getD i 0
  y i := [0, 1, 0, 1].getD i 0
  z i := [2, 1, 1, 0].getD i 0
  a := ([10000000, 10000000].getD · 0)
  b := ([10000000, 10000000].getD · 0)
  c := ([3526122, 80427630, 3526122].getD · 0)
  s i := [431733919, 9847428077, 9847428077, 431733919].getD i 0
  l i := [45617771230000000000, 2080981051992615712900, 2080981051992615712900,
    45617771230000000000].getD i 0

set_option synthInstance.maxSize 4096 in
-- The decidability instance of the covering condition is large.
/-- The table `table_cwSq_112` satisfies `Covers 2 1 1 2`. -/
private theorem covers_cwSq_112 : table_cwSq_112.Covers 2 1 1 2 :=
  table_cwSq_112.covers_of_forall (by decide +kernel) (by decide +kernel)
    (by simp only [Nat.reduceAdd]; decide +kernel)

/-- Every row of the table `table_cwSq_112` passes `Score`. -/
private theorem score_cwSq_112 : ∀ i, table_cwSq_112.Score i := by decide +kernel

/-- The table `table_cwSq_112` passes `Result 8688866375128`. -/
private theorem result_cwSq_112 : table_cwSq_112.Result 8688866375128 := by decide +kernel

/-- $8688866375128$ is a rating of the block of weights $(1, 1, 2)$ of the square of `cwGraded F`.
-/
private theorem rating_cwSq_112 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 1 1 2 (by decide)) 8688866375128 := by
  refine table_cwSq_112.rating_sq_slice (a := 1) (b := 1) (c := 2) (cwGraded F) (by decide)
    (by decide) covers_cwSq_112 _ score_cwSq_112 result_cwSq_112 ?_
  intro i
  fin_cases i
  · exact ⟨1000000000, 45617771230, rfl, rating_cw_002 F, rating_cw_110 F⟩
  · exact ⟨45617771230, 45617771230, rfl, rating_cw_011 F, rating_cw_101 F⟩
  · exact ⟨45617771230, 45617771230, rfl, rating_cw_101 F, rating_cw_011 F⟩
  · exact ⟨45617771230, 1000000000, rfl, rating_cw_110 F, rating_cw_002 F⟩

/-- $8688866375128$ is a rating of the block of weights $(1, 2, 1)$ of the square of `cwGraded F`.
-/
private theorem rating_cwSq_121 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 1 2 1 (by decide)) 8688866375128 :=
  rating_slice_shift (rating_cwSq_112 F)

/-- $8688866375128$ is a rating of the block of weights $(2, 1, 1)$ of the square of `cwGraded F`.
-/
private theorem rating_cwSq_211 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.slice 2 1 1 (by decide)) 8688866375128 :=
  rating_slice_shift (rating_cwSq_121 F)

/-! ### Blocks of the fourth power with a zero weight -/

/-- $1000000000$ is a rating of the block of weights $(0, 0, 8)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_008 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 0 0 8 (by decide)) 1000000000 :=
  rating_slice_zero (cwGraded F).sq.sq (n := 1) (by
    change Fintype.card {i // (cwGraded ℚ).sq.sq.wt i = 0} = 1
    decide +kernel) (by decide +kernel)

/-- $1000000000$ is a rating of the block of weights $(0, 8, 0)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_080 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 0 8 0 (by decide)) 1000000000 :=
  rating_slice_shift (rating_cwSqSq_008 F)

/-- $1000000000$ is a rating of the block of weights $(8, 0, 0)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_800 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 8 0 0 (by decide)) 1000000000 :=
  rating_slice_shift (rating_cwSqSq_080 F)

/-- $1225277216669$ is a rating of the block of weights $(0, 1, 7)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_017 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 0 1 7 (by decide)) 1225277216669 :=
  rating_slice_zero (cwGraded F).sq.sq (n := 20) (by
    change Fintype.card {i // (cwGraded ℚ).sq.sq.wt i = 1} = 20
    decide +kernel) (by decide +kernel)

/-- $1225277216669$ is a rating of the block of weights $(1, 7, 0)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_170 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 1 7 0 (by decide)) 1225277216669 :=
  rating_slice_shift (rating_cwSqSq_017 F)

/-- $1225277216669$ is a rating of the block of weights $(7, 0, 1)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_701 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 7 0 1 (by decide)) 1225277216669 :=
  rating_slice_shift (rating_cwSqSq_170 F)

/-- $155769847687859$ is a rating of the block of weights $(0, 2, 6)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_026 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 0 2 6 (by decide)) 155769847687859 :=
  rating_slice_zero (cwGraded F).sq.sq (n := 154) (by
    change Fintype.card {i // (cwGraded ℚ).sq.sq.wt i = 2} = 154
    decide +kernel) (by decide +kernel)

/-- $155769847687859$ is a rating of the block of weights $(2, 6, 0)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_260 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 2 6 0 (by decide)) 155769847687859 :=
  rating_slice_shift (rating_cwSqSq_026 F)

/-- $155769847687859$ is a rating of the block of weights $(6, 0, 2)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_602 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 6 0 2 (by decide)) 155769847687859 :=
  rating_slice_shift (rating_cwSqSq_260 F)

/-- $3336802692404261$ is a rating of the block of weights $(0, 3, 5)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_035 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 0 3 5 (by decide)) 3336802692404261 :=
  rating_slice_zero (cwGraded F).sq.sq (n := 560) (by
    change Fintype.card {i // (cwGraded ℚ).sq.sq.wt i = 3} = 560
    decide +kernel) (by decide +kernel)

/-- $3336802692404261$ is a rating of the block of weights $(3, 5, 0)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_350 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 3 5 0 (by decide)) 3336802692404261 :=
  rating_slice_shift (rating_cwSqSq_035 F)

/-- $3336802692404261$ is a rating of the block of weights $(5, 0, 3)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_503 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 5 0 3 (by decide)) 3336802692404261 :=
  rating_slice_shift (rating_cwSqSq_350 F)

/-- $11151902906138830$ is a rating of the block of weights $(0, 4, 4)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_044 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 0 4 4 (by decide)) 11151902906138830 :=
  rating_slice_zero (cwGraded F).sq.sq (n := 931) (by
    change Fintype.card {i // (cwGraded ℚ).sq.sq.wt i = 4} = 931
    decide +kernel) (by decide +kernel)

/-- $11151902906138830$ is a rating of the block of weights $(4, 4, 0)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_440 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 4 4 0 (by decide)) 11151902906138830 :=
  rating_slice_shift (rating_cwSqSq_044 F)

/-- $11151902906138830$ is a rating of the block of weights $(4, 0, 4)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_404 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 4 0 4 (by decide)) 11151902906138830 :=
  rating_slice_shift (rating_cwSqSq_440 F)

/-- $3336802692404261$ is a rating of the block of weights $(0, 5, 3)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_053 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 0 5 3 (by decide)) 3336802692404261 :=
  rating_slice_zero (cwGraded F).sq.sq (n := 560) (by
    change Fintype.card {i // (cwGraded ℚ).sq.sq.wt i = 5} = 560
    decide +kernel) (by decide +kernel)

/-- $3336802692404261$ is a rating of the block of weights $(5, 3, 0)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_530 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 5 3 0 (by decide)) 3336802692404261 :=
  rating_slice_shift (rating_cwSqSq_053 F)

/-- $3336802692404261$ is a rating of the block of weights $(3, 0, 5)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_305 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 3 0 5 (by decide)) 3336802692404261 :=
  rating_slice_shift (rating_cwSqSq_530 F)

/-- $155769847687859$ is a rating of the block of weights $(0, 6, 2)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_062 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 0 6 2 (by decide)) 155769847687859 :=
  rating_slice_zero (cwGraded F).sq.sq (n := 154) (by
    change Fintype.card {i // (cwGraded ℚ).sq.sq.wt i = 6} = 154
    decide +kernel) (by decide +kernel)

/-- $155769847687859$ is a rating of the block of weights $(6, 2, 0)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_620 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 6 2 0 (by decide)) 155769847687859 :=
  rating_slice_shift (rating_cwSqSq_062 F)

/-- $155769847687859$ is a rating of the block of weights $(2, 0, 6)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_206 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 2 0 6 (by decide)) 155769847687859 :=
  rating_slice_shift (rating_cwSqSq_620 F)

/-- $1225277216669$ is a rating of the block of weights $(0, 7, 1)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_071 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 0 7 1 (by decide)) 1225277216669 :=
  rating_slice_zero (cwGraded F).sq.sq (n := 20) (by
    change Fintype.card {i // (cwGraded ℚ).sq.sq.wt i = 7} = 20
    decide +kernel) (by decide +kernel)

/-- $1225277216669$ is a rating of the block of weights $(7, 1, 0)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_710 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 7 1 0 (by decide)) 1225277216669 :=
  rating_slice_shift (rating_cwSqSq_071 F)

/-- $1225277216669$ is a rating of the block of weights $(1, 0, 7)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_107 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 1 0 7 (by decide)) 1225277216669 :=
  rating_slice_shift (rating_cwSqSq_710 F)

/-! ### The blocks (1, 1, 6), (1, 2, 5) and (1, 5, 2) of the fourth power -/

/-- The table for the block of weights $(1, 1, 6)$ of the fourth power of `cwGraded`: row $i$ has
labels $(x_i, y_i, z_i)$ and stands for the product of the blocks of weights $(x_i, y_i, z_i)$ and
$(1 - x_i, 1 - y_i, 6 - z_i)$ of the square of `cwGraded`; `a`, `b` and `c` list the weights of the
label values $0, 1, \dots$, values past the list weighing $0$; $s_i$ is $10^9$ times the score of
row $i$; and $l_i$ is the product of the ratings of its two blocks. It satisfies `Covers 4 1 1 6`
(`covers_cwSqSq_116`), `Score` at every row (`score_cwSqSq_116`) and `Result 293088594017362`
(`result_cwSqSq_116`). -/
private def table_cwSqSq_116 : LaserTable 4 where
  x i := [0, 0, 1, 1].getD i 0
  y i := [0, 1, 0, 1].getD i 0
  z i := [4, 3, 3, 2].getD i 0
  a := ([10000000, 10000000].getD · 0)
  b := ([10000000, 10000000].getD · 0)
  c := ([10000000, 10000000, 6774445, 21789764, 6774445, 10000000, 10000000].getD · 0)
  s i := [7876900970, 25335706816, 25335706816, 7876900970].getD i 0
  l i := [8688866375128000000000, 55894415764030201809025, 55894415764030201809025,
    8688866375128000000000].getD i 0

set_option synthInstance.maxSize 4096 in
-- The decidability instance of the covering condition is large.
/-- The table `table_cwSqSq_116` satisfies `Covers 4 1 1 6`. -/
private theorem covers_cwSqSq_116 : table_cwSqSq_116.Covers 4 1 1 6 :=
  table_cwSqSq_116.covers_of_forall (by decide +kernel) (by decide +kernel)
    (by simp only [Nat.reduceAdd]; decide +kernel)

/-- Every row of the table `table_cwSqSq_116` passes `Score`. -/
private theorem score_cwSqSq_116 : ∀ i, table_cwSqSq_116.Score i := by decide +kernel

/-- The table `table_cwSqSq_116` passes `Result 293088594017362`. -/
private theorem result_cwSqSq_116 : table_cwSqSq_116.Result 293088594017362 := by decide +kernel

/-- $293088594017362$ is a rating of the block of weights $(1, 1, 6)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_116 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 1 1 6 (by decide)) 293088594017362 := by
  refine table_cwSqSq_116.rating_sq_slice (a := 1) (b := 1) (c := 6) (cwGraded F).sq (by decide)
    (by decide) covers_cwSqSq_116 _ score_cwSqSq_116 result_cwSqSq_116 ?_
  intro i
  fin_cases i
  · exact ⟨1000000000, 8688866375128, rfl, rating_cwSq_004 F, rating_cwSq_112 F⟩
  · exact ⟨236419998655, 236419998655, rfl, rating_cwSq_013 F, rating_cwSq_103 F⟩
  · exact ⟨236419998655, 236419998655, rfl, rating_cwSq_103 F, rating_cwSq_013 F⟩
  · exact ⟨8688866375128, 1000000000, rfl, rating_cwSq_112 F, rating_cwSq_004 F⟩

/-- $293088594017362$ is a rating of the block of weights $(1, 6, 1)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_161 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 1 6 1 (by decide)) 293088594017362 :=
  rating_slice_shift (rating_cwSqSq_116 F)

/-- $293088594017362$ is a rating of the block of weights $(6, 1, 1)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_611 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 6 1 1 (by decide)) 293088594017362 :=
  rating_slice_shift (rating_cwSqSq_161 F)

/-- The table for the block of weights $(1, 2, 5)$ of the fourth power of `cwGraded`: row $i$ has
labels $(x_i, y_i, z_i)$ and stands for the product of the blocks of weights $(x_i, y_i, z_i)$ and
$(1 - x_i, 2 - y_i, 5 - z_i)$ of the square of `cwGraded`; `a`, `b` and `c` list the weights of the
label values $0, 1, \dots$, values past the list weighing $0$; $s_i$ is $10^9$ times the score of
row $i$; and $l_i$ is the product of the ratings of its two blocks. It satisfies `Covers 4 1 2 5`
(`covers_cwSqSq_125`), `Score` at every row (`score_cwSqSq_125`) and `Result 13132045454045452`
(`result_cwSqSq_125`). -/
private def table_cwSqSq_125 : LaserTable 6 where
  x i := [0, 0, 0, 1, 1, 1].getD i 0
  y i := [0, 1, 2, 0, 1, 2].getD i 0
  z i := [4, 3, 2, 3, 2, 1].getD i 0
  a := ([10000000, 10000000].getD · 0)
  b := ([8203980, 14857674, 8203980].getD · 0)
  c := ([10000000, 2033605, 49173749, 49173749, 2033605, 10000000].getD · 0)
  s i := [1710306805, 74897119453, 41356023155, 41356023155, 74897119453, 1710306805].getD i 0
  l i := [8688866375128000000000, 2054221776721236485452840, 590595015147985862448515,
    590595015147985862448515, 2054221776721236485452840, 8688866375128000000000].getD i 0

/-- The table `table_cwSqSq_125` satisfies `Covers 4 1 2 5`. -/
private theorem covers_cwSqSq_125 : table_cwSqSq_125.Covers 4 1 2 5 :=
  table_cwSqSq_125.covers_of_forall (by decide +kernel) (by decide +kernel)
    (by simp only [Nat.reduceAdd]; decide +kernel)

/-- Every row of the table `table_cwSqSq_125` passes `Score`. -/
private theorem score_cwSqSq_125 : ∀ i, table_cwSqSq_125.Score i := by decide +kernel

/-- The table `table_cwSqSq_125` passes `Result 13132045454045452`. -/
private theorem result_cwSqSq_125 : table_cwSqSq_125.Result 13132045454045452 := by decide +kernel

/-- $13132045454045452$ is a rating of the block of weights $(1, 2, 5)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_125 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 1 2 5 (by decide)) 13132045454045452 := by
  refine table_cwSqSq_125.rating_sq_slice (a := 1) (b := 2) (c := 5) (cwGraded F).sq (by decide)
    (by decide) covers_cwSqSq_125 _ score_cwSqSq_125 result_cwSqSq_125 ?_
  intro i
  fin_cases i
  · exact ⟨1000000000, 8688866375128, rfl, rating_cwSq_004 F, rating_cwSq_121 F⟩
  · exact ⟨236419998655, 8688866375128, rfl, rating_cwSq_013 F, rating_cwSq_112 F⟩
  · exact ⟨2498075537213, 236419998655, rfl, rating_cwSq_022 F, rating_cwSq_103 F⟩
  · exact ⟨236419998655, 2498075537213, rfl, rating_cwSq_103 F, rating_cwSq_022 F⟩
  · exact ⟨8688866375128, 236419998655, rfl, rating_cwSq_112 F, rating_cwSq_013 F⟩
  · exact ⟨8688866375128, 1000000000, rfl, rating_cwSq_121 F, rating_cwSq_004 F⟩

/-- $13132045454045452$ is a rating of the block of weights $(2, 5, 1)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_251 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 2 5 1 (by decide)) 13132045454045452 :=
  rating_slice_shift (rating_cwSqSq_125 F)

/-- $13132045454045452$ is a rating of the block of weights $(5, 1, 2)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_512 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 5 1 2 (by decide)) 13132045454045452 :=
  rating_slice_shift (rating_cwSqSq_251 F)

/-- The table for the block of weights $(1, 5, 2)$ of the fourth power of `cwGraded`: row $i$ has
labels $(x_i, y_i, z_i)$ and stands for the product of the blocks of weights $(x_i, y_i, z_i)$ and
$(1 - x_i, 5 - y_i, 2 - z_i)$ of the square of `cwGraded`; `a`, `b` and `c` list the weights of the
label values $0, 1, \dots$, values past the list weighing $0$; $s_i$ is $10^9$ times the score of
row $i$; and $l_i$ is the product of the ratings of its two blocks. It satisfies `Covers 4 1 5 2`
(`covers_cwSqSq_152`), `Score` at every row (`score_cwSqSq_152`) and `Result 13132045454045452`
(`result_cwSqSq_152`). -/
private def table_cwSqSq_152 : LaserTable 6 where
  x i := [0, 0, 0, 1, 1, 1].getD i 0
  y i := [2, 3, 4, 1, 2, 3].getD i 0
  z i := [2, 1, 0, 2, 1, 0].getD i 0
  a := ([10000000, 10000000].getD · 0)
  b := ([10000000, 2033605, 49173749, 49173749, 2033605, 10000000].getD · 0)
  c := ([8203980, 14857674, 8203980].getD · 0)
  s i := [41356023155, 74897119453, 1710306805, 1710306805, 74897119453, 41356023155].getD i 0
  l i := [590595015147985862448515, 2054221776721236485452840, 8688866375128000000000,
    8688866375128000000000, 2054221776721236485452840, 590595015147985862448515].getD i 0

/-- The table `table_cwSqSq_152` satisfies `Covers 4 1 5 2`. -/
private theorem covers_cwSqSq_152 : table_cwSqSq_152.Covers 4 1 5 2 :=
  table_cwSqSq_152.covers_of_forall (by decide +kernel) (by decide +kernel)
    (by simp only [Nat.reduceAdd]; decide +kernel)

/-- Every row of the table `table_cwSqSq_152` passes `Score`. -/
private theorem score_cwSqSq_152 : ∀ i, table_cwSqSq_152.Score i := by decide +kernel

/-- The table `table_cwSqSq_152` passes `Result 13132045454045452`. -/
private theorem result_cwSqSq_152 : table_cwSqSq_152.Result 13132045454045452 := by decide +kernel

/-- $13132045454045452$ is a rating of the block of weights $(1, 5, 2)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_152 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 1 5 2 (by decide)) 13132045454045452 := by
  refine table_cwSqSq_152.rating_sq_slice (a := 1) (b := 5) (c := 2) (cwGraded F).sq (by decide)
    (by decide) covers_cwSqSq_152 _ score_cwSqSq_152 result_cwSqSq_152 ?_
  intro i
  fin_cases i
  · exact ⟨2498075537213, 236419998655, rfl, rating_cwSq_022 F, rating_cwSq_130 F⟩
  · exact ⟨236419998655, 8688866375128, rfl, rating_cwSq_031 F, rating_cwSq_121 F⟩
  · exact ⟨1000000000, 8688866375128, rfl, rating_cwSq_040 F, rating_cwSq_112 F⟩
  · exact ⟨8688866375128, 1000000000, rfl, rating_cwSq_112 F, rating_cwSq_040 F⟩
  · exact ⟨8688866375128, 236419998655, rfl, rating_cwSq_121 F, rating_cwSq_031 F⟩
  · exact ⟨236419998655, 2498075537213, rfl, rating_cwSq_130 F, rating_cwSq_022 F⟩

/-- $13132045454045452$ is a rating of the block of weights $(5, 2, 1)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_521 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 5 2 1 (by decide)) 13132045454045452 :=
  rating_slice_shift (rating_cwSqSq_152 F)

/-- $13132045454045452$ is a rating of the block of weights $(2, 1, 5)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_215 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 2 1 5 (by decide)) 13132045454045452 :=
  rating_slice_shift (rating_cwSqSq_521 F)

/-! ### The blocks (1, 3, 4) and (1, 4, 3) of the fourth power -/

/-- The table for the block of weights $(1, 3, 4)$ of the fourth power of `cwGraded`: row $i$ has
labels $(x_i, y_i, z_i)$ and stands for the product of the blocks of weights $(x_i, y_i, z_i)$ and
$(1 - x_i, 3 - y_i, 4 - z_i)$ of the square of `cwGraded`; `a`, `b` and `c` list the weights of the
label values $0, 1, \dots$, values past the list weighing $0$; $s_i$ is $10^9$ times the score of
row $i$; and $l_i$ is the product of the ratings of its two blocks. It satisfies `Covers 4 1 3 4`
(`covers_cwSqSq_134`), `Score` at every row (`score_cwSqSq_134`) and `Result 106136490039913555`
(`result_cwSqSq_134`). -/
private def table_cwSqSq_134 : LaserTable 8 where
  x i := [0, 0, 0, 0, 1, 1, 1, 1].getD i 0
  y i := [0, 1, 2, 3, 0, 1, 2, 3].getD i 0
  z i := [4, 3, 2, 1, 3, 2, 1, 0].getD i 0
  a := ([10000000, 10000000].getD · 0)
  b := ([4401885, 22717539, 22717539, 4401885].getD · 0)
  c := ([775548, 29761622, 187702262, 29761622, 775548].getD · 0)
  s i := [159258036, 31540556969, 198921386592, 6111494803, 6111494803, 198921386592, 31540556969,
    159258036].getD i 0
  l i := [236419998655000000000, 2054221776721236485452840, 21705444537819850581638264,
    55894415764030201809025, 55894415764030201809025, 21705444537819850581638264,
    2054221776721236485452840, 236419998655000000000].getD i 0

/-- The table `table_cwSqSq_134` satisfies `Covers 4 1 3 4`. -/
private theorem covers_cwSqSq_134 : table_cwSqSq_134.Covers 4 1 3 4 :=
  table_cwSqSq_134.covers_of_forall (by decide +kernel) (by decide +kernel)
    (by simp only [Nat.reduceAdd]; decide +kernel)

/-- Every row of the table `table_cwSqSq_134` passes `Score`. -/
private theorem score_cwSqSq_134 : ∀ i, table_cwSqSq_134.Score i := by decide +kernel

/-- The table `table_cwSqSq_134` passes `Result 106136490039913555`. -/
private theorem result_cwSqSq_134 : table_cwSqSq_134.Result 106136490039913555 := by decide +kernel

/-- $106136490039913555$ is a rating of the block of weights $(1, 3, 4)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_134 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 1 3 4 (by decide)) 106136490039913555 := by
  refine table_cwSqSq_134.rating_sq_slice (a := 1) (b := 3) (c := 4) (cwGraded F).sq (by decide)
    (by decide) covers_cwSqSq_134 _ score_cwSqSq_134 result_cwSqSq_134 ?_
  intro i
  fin_cases i
  · exact ⟨1000000000, 236419998655, rfl, rating_cwSq_004 F, rating_cwSq_130 F⟩
  · exact ⟨236419998655, 8688866375128, rfl, rating_cwSq_013 F, rating_cwSq_121 F⟩
  · exact ⟨2498075537213, 8688866375128, rfl, rating_cwSq_022 F, rating_cwSq_112 F⟩
  · exact ⟨236419998655, 236419998655, rfl, rating_cwSq_031 F, rating_cwSq_103 F⟩
  · exact ⟨236419998655, 236419998655, rfl, rating_cwSq_103 F, rating_cwSq_031 F⟩
  · exact ⟨8688866375128, 2498075537213, rfl, rating_cwSq_112 F, rating_cwSq_022 F⟩
  · exact ⟨8688866375128, 236419998655, rfl, rating_cwSq_121 F, rating_cwSq_013 F⟩
  · exact ⟨236419998655, 1000000000, rfl, rating_cwSq_130 F, rating_cwSq_004 F⟩

/-- $106136490039913555$ is a rating of the block of weights $(3, 4, 1)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_341 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 3 4 1 (by decide)) 106136490039913555 :=
  rating_slice_shift (rating_cwSqSq_134 F)

/-- $106136490039913555$ is a rating of the block of weights $(4, 1, 3)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_413 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 4 1 3 (by decide)) 106136490039913555 :=
  rating_slice_shift (rating_cwSqSq_341 F)

/-- The table for the block of weights $(1, 4, 3)$ of the fourth power of `cwGraded`: row $i$ has
labels $(x_i, y_i, z_i)$ and stands for the product of the blocks of weights $(x_i, y_i, z_i)$ and
$(1 - x_i, 4 - y_i, 3 - z_i)$ of the square of `cwGraded`; `a`, `b` and `c` list the weights of the
label values $0, 1, \dots$, values past the list weighing $0$; $s_i$ is $10^9$ times the score of
row $i$; and $l_i$ is the product of the ratings of its two blocks. It satisfies `Covers 4 1 4 3`
(`covers_cwSqSq_143`), `Score` at every row (`score_cwSqSq_143`) and `Result 106136490039913555`
(`result_cwSqSq_143`). -/
private def table_cwSqSq_143 : LaserTable 8 where
  x i := [0, 0, 0, 0, 1, 1, 1, 1].getD i 0
  y i := [1, 2, 3, 4, 0, 1, 2, 3].getD i 0
  z i := [3, 2, 1, 0, 3, 2, 1, 0].getD i 0
  a := ([10000000, 10000000].getD · 0)
  b := ([775548, 29761622, 187702262, 29761622, 775548].getD · 0)
  c := ([4401885, 22717539, 22717539, 4401885].getD · 0)
  s i := [6111494803, 198921386592, 31540556969, 159258036, 159258036, 31540556969, 198921386592,
    6111494803].getD i 0
  l i := [55894415764030201809025, 21705444537819850581638264, 2054221776721236485452840,
    236419998655000000000, 236419998655000000000, 2054221776721236485452840,
    21705444537819850581638264, 55894415764030201809025].getD i 0

/-- The table `table_cwSqSq_143` satisfies `Covers 4 1 4 3`. -/
private theorem covers_cwSqSq_143 : table_cwSqSq_143.Covers 4 1 4 3 :=
  table_cwSqSq_143.covers_of_forall (by decide +kernel) (by decide +kernel)
    (by simp only [Nat.reduceAdd]; decide +kernel)

/-- Every row of the table `table_cwSqSq_143` passes `Score`. -/
private theorem score_cwSqSq_143 : ∀ i, table_cwSqSq_143.Score i := by decide +kernel

/-- The table `table_cwSqSq_143` passes `Result 106136490039913555`. -/
private theorem result_cwSqSq_143 : table_cwSqSq_143.Result 106136490039913555 := by decide +kernel

/-- $106136490039913555$ is a rating of the block of weights $(1, 4, 3)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_143 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 1 4 3 (by decide)) 106136490039913555 := by
  refine table_cwSqSq_143.rating_sq_slice (a := 1) (b := 4) (c := 3) (cwGraded F).sq (by decide)
    (by decide) covers_cwSqSq_143 _ score_cwSqSq_143 result_cwSqSq_143 ?_
  intro i
  fin_cases i
  · exact ⟨236419998655, 236419998655, rfl, rating_cwSq_013 F, rating_cwSq_130 F⟩
  · exact ⟨2498075537213, 8688866375128, rfl, rating_cwSq_022 F, rating_cwSq_121 F⟩
  · exact ⟨236419998655, 8688866375128, rfl, rating_cwSq_031 F, rating_cwSq_112 F⟩
  · exact ⟨1000000000, 236419998655, rfl, rating_cwSq_040 F, rating_cwSq_103 F⟩
  · exact ⟨236419998655, 1000000000, rfl, rating_cwSq_103 F, rating_cwSq_040 F⟩
  · exact ⟨8688866375128, 236419998655, rfl, rating_cwSq_112 F, rating_cwSq_031 F⟩
  · exact ⟨8688866375128, 2498075537213, rfl, rating_cwSq_121 F, rating_cwSq_022 F⟩
  · exact ⟨236419998655, 236419998655, rfl, rating_cwSq_130 F, rating_cwSq_013 F⟩

/-- $106136490039913555$ is a rating of the block of weights $(4, 3, 1)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_431 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 4 3 1 (by decide)) 106136490039913555 :=
  rating_slice_shift (rating_cwSqSq_143 F)

/-- $106136490039913555$ is a rating of the block of weights $(3, 1, 4)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_314 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 3 1 4 (by decide)) 106136490039913555 :=
  rating_slice_shift (rating_cwSqSq_431 F)

/-! ### The blocks (2, 2, 4) and (2, 3, 3) of the fourth power -/

/-- The table for the block of weights $(2, 2, 4)$ of the fourth power of `cwGraded`: row $i$ has
labels $(x_i, y_i, z_i)$ and stands for the product of the blocks of weights $(x_i, y_i, z_i)$ and
$(2 - x_i, 2 - y_i, 4 - z_i)$ of the square of `cwGraded`; `a`, `b` and `c` list the weights of the
label values $0, 1, \dots$, values past the list weighing $0$; $s_i$ is $10^9$ times the score of
row $i$; and $l_i$ is the product of the ratings of its two blocks. It satisfies `Covers 4 2 2 4`
(`covers_cwSqSq_224`), `Score` at every row (`score_cwSqSq_224`) and `Result 222878263220788179`
(`result_cwSqSq_224`). -/
private def table_cwSqSq_224 : LaserTable 9 where
  x i := [0, 0, 0, 1, 1, 1, 2, 2, 2].getD i 0
  y i := [0, 1, 2, 0, 1, 2, 0, 1, 2].getD i 0
  z i := [4, 3, 2, 3, 2, 1, 2, 1, 0].getD i 0
  a := ([7970883, 15739362, 7970883].getD · 0)
  b := ([7970883, 15739362, 7970883].getD · 0)
  c := ([580447, 34748934, 245805794, 34748934, 580447].getD · 0)
  s i := [203939621, 24107908185, 86363168451, 24107908185, 336736482605, 24107908185, 86363168451,
    24107908185, 203939621].getD i 0
  l i := [2498075537213000000000, 2054221776721236485452840, 6240381389622018547807369,
    2054221776721236485452840, 75496398884829990417016384, 2054221776721236485452840,
    6240381389622018547807369, 2054221776721236485452840, 2498075537213000000000].getD i 0

set_option synthInstance.maxSize 4096 in
-- The decidability instance of the covering condition is large.
/-- The table `table_cwSqSq_224` satisfies `Covers 4 2 2 4`. -/
private theorem covers_cwSqSq_224 : table_cwSqSq_224.Covers 4 2 2 4 :=
  table_cwSqSq_224.covers_of_forall (by decide +kernel) (by decide +kernel)
    (by simp only [Nat.reduceAdd]; decide +kernel)

/-- Every row of the table `table_cwSqSq_224` passes `Score`. -/
private theorem score_cwSqSq_224 : ∀ i, table_cwSqSq_224.Score i := by decide +kernel

/-- The table `table_cwSqSq_224` passes `Result 222878263220788179`. -/
private theorem result_cwSqSq_224 : table_cwSqSq_224.Result 222878263220788179 := by decide +kernel

/-- $222878263220788179$ is a rating of the block of weights $(2, 2, 4)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_224 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 2 2 4 (by decide)) 222878263220788179 := by
  refine table_cwSqSq_224.rating_sq_slice (a := 2) (b := 2) (c := 4) (cwGraded F).sq (by decide)
    (by decide) covers_cwSqSq_224 _ score_cwSqSq_224 result_cwSqSq_224 ?_
  intro i
  fin_cases i
  · exact ⟨1000000000, 2498075537213, rfl, rating_cwSq_004 F, rating_cwSq_220 F⟩
  · exact ⟨236419998655, 8688866375128, rfl, rating_cwSq_013 F, rating_cwSq_211 F⟩
  · exact ⟨2498075537213, 2498075537213, rfl, rating_cwSq_022 F, rating_cwSq_202 F⟩
  · exact ⟨236419998655, 8688866375128, rfl, rating_cwSq_103 F, rating_cwSq_121 F⟩
  · exact ⟨8688866375128, 8688866375128, rfl, rating_cwSq_112 F, rating_cwSq_112 F⟩
  · exact ⟨8688866375128, 236419998655, rfl, rating_cwSq_121 F, rating_cwSq_103 F⟩
  · exact ⟨2498075537213, 2498075537213, rfl, rating_cwSq_202 F, rating_cwSq_022 F⟩
  · exact ⟨8688866375128, 236419998655, rfl, rating_cwSq_211 F, rating_cwSq_013 F⟩
  · exact ⟨2498075537213, 1000000000, rfl, rating_cwSq_220 F, rating_cwSq_004 F⟩

/-- $222878263220788179$ is a rating of the block of weights $(2, 4, 2)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_242 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 2 4 2 (by decide)) 222878263220788179 :=
  rating_slice_shift (rating_cwSqSq_224 F)

/-- $222878263220788179$ is a rating of the block of weights $(4, 2, 2)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_422 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 4 2 2 (by decide)) 222878263220788179 :=
  rating_slice_shift (rating_cwSqSq_242 F)

/-- The table for the block of weights $(2, 3, 3)$ of the fourth power of `cwGraded`: row $i$ has
labels $(x_i, y_i, z_i)$ and stands for the product of the blocks of weights $(x_i, y_i, z_i)$ and
$(2 - x_i, 3 - y_i, 3 - z_i)$ of the square of `cwGraded`; `a`, `b` and `c` list the weights of the
label values $0, 1, \dots$, values past the list weighing $0$; $s_i$ is $10^9$ times the score of
row $i$; and $l_i$ is the product of the ratings of its two blocks. It satisfies `Covers 4 2 3 3`
(`covers_cwSqSq_233`), `Score` at every row (`score_cwSqSq_233`) and `Result 501864582471139486`
(`result_cwSqSq_233`). -/
private def table_cwSqSq_233 : LaserTable 10 where
  x i := [0, 0, 0, 1, 1, 1, 1, 2, 2, 2].getD i 0
  y i := [1, 2, 3, 0, 1, 2, 3, 0, 1, 2].getD i 0
  z i := [3, 2, 1, 3, 2, 1, 0, 2, 1, 0].getD i 0
  a := ([7961873, 15775007, 7961873].getD · 0)
  b := ([2695208, 37102889, 37102889, 2695208].getD · 0)
  c := ([2695208, 37102889, 37102889, 2695208].getD · 0)
  s i := [9200857253, 126661044761, 9200857253, 1324243832, 250955954649, 250955954649, 1324243832,
    9200857253, 126661044761, 9200857253].getD i 0
  l i := [590595015147985862448515, 21705444537819850581638264, 590595015147985862448515,
    55894415764030201809025, 75496398884829990417016384, 75496398884829990417016384,
    55894415764030201809025, 590595015147985862448515, 21705444537819850581638264,
    590595015147985862448515].getD i 0

/-- The table `table_cwSqSq_233` satisfies `Covers 4 2 3 3`. -/
private theorem covers_cwSqSq_233 : table_cwSqSq_233.Covers 4 2 3 3 :=
  table_cwSqSq_233.covers_of_forall (by decide +kernel) (by decide +kernel)
    (by simp only [Nat.reduceAdd]; decide +kernel)

/-- Every row of the table `table_cwSqSq_233` passes `Score`. -/
private theorem score_cwSqSq_233 : ∀ i, table_cwSqSq_233.Score i := by decide +kernel

/-- The table `table_cwSqSq_233` passes `Result 501864582471139486`. -/
private theorem result_cwSqSq_233 : table_cwSqSq_233.Result 501864582471139486 := by decide +kernel

/-- $501864582471139486$ is a rating of the block of weights $(2, 3, 3)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_233 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 2 3 3 (by decide)) 501864582471139486 := by
  refine table_cwSqSq_233.rating_sq_slice (a := 2) (b := 3) (c := 3) (cwGraded F).sq (by decide)
    (by decide) covers_cwSqSq_233 _ score_cwSqSq_233 result_cwSqSq_233 ?_
  intro i
  fin_cases i
  · exact ⟨236419998655, 2498075537213, rfl, rating_cwSq_013 F, rating_cwSq_220 F⟩
  · exact ⟨2498075537213, 8688866375128, rfl, rating_cwSq_022 F, rating_cwSq_211 F⟩
  · exact ⟨236419998655, 2498075537213, rfl, rating_cwSq_031 F, rating_cwSq_202 F⟩
  · exact ⟨236419998655, 236419998655, rfl, rating_cwSq_103 F, rating_cwSq_130 F⟩
  · exact ⟨8688866375128, 8688866375128, rfl, rating_cwSq_112 F, rating_cwSq_121 F⟩
  · exact ⟨8688866375128, 8688866375128, rfl, rating_cwSq_121 F, rating_cwSq_112 F⟩
  · exact ⟨236419998655, 236419998655, rfl, rating_cwSq_130 F, rating_cwSq_103 F⟩
  · exact ⟨2498075537213, 236419998655, rfl, rating_cwSq_202 F, rating_cwSq_031 F⟩
  · exact ⟨8688866375128, 2498075537213, rfl, rating_cwSq_211 F, rating_cwSq_022 F⟩
  · exact ⟨2498075537213, 236419998655, rfl, rating_cwSq_220 F, rating_cwSq_013 F⟩

/-- $501864582471139486$ is a rating of the block of weights $(3, 3, 2)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_332 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 3 3 2 (by decide)) 501864582471139486 :=
  rating_slice_shift (rating_cwSqSq_233 F)

/-- $501864582471139486$ is a rating of the block of weights $(3, 2, 3)$ of the fourth power
`(cwGraded F).sq.sq`. -/
private theorem rating_cwSqSq_323 (F : Type u) [Field F] :
    Rating ((cwGraded F).sq.sq.slice 3 2 3 (by decide)) 501864582471139486 :=
  rating_slice_shift (rating_cwSqSq_332 F)

/-! ### The whole fourth power -/

/-- The table for the whole fourth power of `cwGraded`: row $i$ has labels $(x_i, y_i, z_i)$ and
stands for the block of weights $(x_i, y_i, z_i)$; `a`, `b` and `c` list the weights of the label
values $0, 1, \dots$, values past the list weighing $0$; $s_i$ is $10^9$ times the score of row $i$;
and $l_i$ is $10^9$ times the rating of the block of row $i$. It satisfies `Covers 8 8 8 8`
(`covers_cwSqSq`), `Score` at every row (`score_cwSqSq`) and `Result 13907055113567564884`
(`result_cwSqSq`). -/
private def table_cwSqSq : LaserTable 45 where
  x i := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3,
    4, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 7, 7, 8].getD i 0
  y i := [0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5,
    0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0].getD i 0
  z i := [8, 7, 6, 5, 4, 3, 2, 1, 0, 7, 6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0,
    4, 3, 2, 1, 0, 3, 2, 1, 0, 2, 1, 0, 1, 0, 0].getD i 0
  a := ([520279, 3657285, 18823696, 62309584, 118248000, 83326267, 29434658, 5197044,
    297272].getD · 0)
  b := ([520279, 3657285, 18823696, 62309584, 118248000, 83326267, 29434658, 5197044,
    297272].getD · 0)
  c := ([520279, 3657285, 18823696, 62309584, 118248000, 83326267, 29434658, 5197044,
    297272].getD · 0)
  s i := [332469, 40857700, 1197009667, 11263854297, 29838636078, 11263854297, 1197009667, 40857700,
    332469, 40857700, 1614696229, 23597854642, 111448970799, 111448970799, 23597854642, 1614696229,
    40857700, 1197009667, 23597854642, 173316778647, 301731407849, 173316778647, 23597854642,
    1197009667, 11263854297, 111448970799, 301731407849, 301731407849, 111448970799, 11263854297,
    29838636078, 111448970799, 173316778647, 111448970799, 29838636078, 11263854297, 23597854642,
    23597854642, 11263854297, 1197009667, 1614696229, 1197009667, 40857700, 40857700,
    332469].getD i 0
  l i := [1000000000000000000, 1225277216669000000000, 155769847687859000000000,
    3336802692404261000000000, 11151902906138830000000000, 3336802692404261000000000,
    155769847687859000000000, 1225277216669000000000, 1000000000000000000, 1225277216669000000000,
    293088594017362000000000, 13132045454045452000000000, 106136490039913555000000000,
    106136490039913555000000000, 13132045454045452000000000, 293088594017362000000000,
    1225277216669000000000, 155769847687859000000000, 13132045454045452000000000,
    222878263220788179000000000, 501864582471139486000000000, 222878263220788179000000000,
    13132045454045452000000000, 155769847687859000000000, 3336802692404261000000000,
    106136490039913555000000000, 501864582471139486000000000, 501864582471139486000000000,
    106136490039913555000000000, 3336802692404261000000000, 11151902906138830000000000,
    106136490039913555000000000, 222878263220788179000000000, 106136490039913555000000000,
    11151902906138830000000000, 3336802692404261000000000, 13132045454045452000000000,
    13132045454045452000000000, 3336802692404261000000000, 155769847687859000000000,
    293088594017362000000000, 155769847687859000000000, 1225277216669000000000,
    1225277216669000000000, 1000000000000000000].getD i 0

set_option synthInstance.maxSize 4096 in
-- The decidability instance of the covering condition is large.
/-- The table `table_cwSqSq` satisfies `Covers 8 8 8 8`. -/
private theorem covers_cwSqSq : table_cwSqSq.Covers 8 8 8 8 :=
  table_cwSqSq.covers_of_forall (by decide +kernel) (by decide +kernel)
    (by simp only [Nat.reduceAdd]; decide +kernel)

/-- Every row of the table `table_cwSqSq` passes `Score`. -/
private theorem score_cwSqSq : ∀ i, table_cwSqSq.Score i := by decide +kernel

/-- The table `table_cwSqSq` passes `Result 13907055113567564884`. -/
private theorem result_cwSqSq : table_cwSqSq.Result 13907055113567564884 := by decide +kernel

/-- $13907055113567564884$ is a rating of the whole fourth power `(cwGraded F).sq.sq.whole`. -/
private theorem rating_cwSqSq_whole (F : Type u) [Field F] : Rating
    (cwGraded F).sq.sq.whole 13907055113567564884 := by
  refine table_cwSqSq.rating_whole (cwGraded F).sq.sq
    (by decide) covers_cwSqSq _ score_cwSqSq result_cwSqSq ?_
  intro i
  fin_cases i
  · exact ⟨1000000000, rfl, rating_cwSqSq_008 F⟩
  · exact ⟨1225277216669, rfl, rating_cwSqSq_017 F⟩
  · exact ⟨155769847687859, rfl, rating_cwSqSq_026 F⟩
  · exact ⟨3336802692404261, rfl, rating_cwSqSq_035 F⟩
  · exact ⟨11151902906138830, rfl, rating_cwSqSq_044 F⟩
  · exact ⟨3336802692404261, rfl, rating_cwSqSq_053 F⟩
  · exact ⟨155769847687859, rfl, rating_cwSqSq_062 F⟩
  · exact ⟨1225277216669, rfl, rating_cwSqSq_071 F⟩
  · exact ⟨1000000000, rfl, rating_cwSqSq_080 F⟩
  · exact ⟨1225277216669, rfl, rating_cwSqSq_107 F⟩
  · exact ⟨293088594017362, rfl, rating_cwSqSq_116 F⟩
  · exact ⟨13132045454045452, rfl, rating_cwSqSq_125 F⟩
  · exact ⟨106136490039913555, rfl, rating_cwSqSq_134 F⟩
  · exact ⟨106136490039913555, rfl, rating_cwSqSq_143 F⟩
  · exact ⟨13132045454045452, rfl, rating_cwSqSq_152 F⟩
  · exact ⟨293088594017362, rfl, rating_cwSqSq_161 F⟩
  · exact ⟨1225277216669, rfl, rating_cwSqSq_170 F⟩
  · exact ⟨155769847687859, rfl, rating_cwSqSq_206 F⟩
  · exact ⟨13132045454045452, rfl, rating_cwSqSq_215 F⟩
  · exact ⟨222878263220788179, rfl, rating_cwSqSq_224 F⟩
  · exact ⟨501864582471139486, rfl, rating_cwSqSq_233 F⟩
  · exact ⟨222878263220788179, rfl, rating_cwSqSq_242 F⟩
  · exact ⟨13132045454045452, rfl, rating_cwSqSq_251 F⟩
  · exact ⟨155769847687859, rfl, rating_cwSqSq_260 F⟩
  · exact ⟨3336802692404261, rfl, rating_cwSqSq_305 F⟩
  · exact ⟨106136490039913555, rfl, rating_cwSqSq_314 F⟩
  · exact ⟨501864582471139486, rfl, rating_cwSqSq_323 F⟩
  · exact ⟨501864582471139486, rfl, rating_cwSqSq_332 F⟩
  · exact ⟨106136490039913555, rfl, rating_cwSqSq_341 F⟩
  · exact ⟨3336802692404261, rfl, rating_cwSqSq_350 F⟩
  · exact ⟨11151902906138830, rfl, rating_cwSqSq_404 F⟩
  · exact ⟨106136490039913555, rfl, rating_cwSqSq_413 F⟩
  · exact ⟨222878263220788179, rfl, rating_cwSqSq_422 F⟩
  · exact ⟨106136490039913555, rfl, rating_cwSqSq_431 F⟩
  · exact ⟨11151902906138830, rfl, rating_cwSqSq_440 F⟩
  · exact ⟨3336802692404261, rfl, rating_cwSqSq_503 F⟩
  · exact ⟨13132045454045452, rfl, rating_cwSqSq_512 F⟩
  · exact ⟨13132045454045452, rfl, rating_cwSqSq_521 F⟩
  · exact ⟨3336802692404261, rfl, rating_cwSqSq_530 F⟩
  · exact ⟨155769847687859, rfl, rating_cwSqSq_602 F⟩
  · exact ⟨293088594017362, rfl, rating_cwSqSq_611 F⟩
  · exact ⟨155769847687859, rfl, rating_cwSqSq_620 F⟩
  · exact ⟨1225277216669, rfl, rating_cwSqSq_701 F⟩
  · exact ⟨1225277216669, rfl, rating_cwSqSq_710 F⟩
  · exact ⟨1000000000, rfl, rating_cwSqSq_800 F⟩

end Certificate

/-! ### Valuations of the Coppersmith–Winograd tensor -/

/-- Every valuation of `cwTensor F` with `MatMulBound` exceeds $\log 7$. -/
theorem TensorValuation.log_seven_lt_v_cwTensor (p : TensorValuation F) (hp : p.MatMulBound) :
    log 7 < p.v (cwTensor F) := by
  have h := rating_cwSqSq_whole F p hp
  change (13907055113567564884 : ℕ) ≤ (ratingScale : ℝ) * exp
    (cyclicValue p ((cwTensor F * cwTensor F) * (cwTensor F * cwTensor F))) at h
  have e : cyclicValue p (cwTensor F) = 3 * p.v (cwTensor F) := by
    have r : p.v (cyclicShift (cwTensor F)) = p.v (cwTensor F) :=
      p.v_eq_of_equiv (Equiv.refl (Fin 7)) (Equiv.refl (Fin 7)) (Equiv.refl (Fin 7))
        (fun a b c => ((cwGraded F).sym a b c).symm)
    have r' : p.v (cyclicShift (cyclicShift (cwTensor F))) = p.v (cwTensor F) :=
      p.v_eq_of_equiv (Equiv.refl (Fin 7)) (Equiv.refl (Fin 7)) (Equiv.refl (Fin 7))
        (fun a b c => (cwGraded F).sym b c a)
    unfold cyclicValue; rw [r', r]; ring
  rw [cyclicValue_mul, cyclicValue_mul, e] at h
  by_contra! bad
  have hk : exp (3 * p.v (cwTensor F) + 3 * p.v (cwTensor F) + (3 * p.v (cwTensor F) + 3 * p.v
    (cwTensor F))) ≤ (7 : ℝ) ^ 12 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_exp, log_pow]
    norm_num; linarith
  have j := h.trans (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg ratingScale))
  norm_num [ratingScale] at j

end

end Cslib.Complexity.Algebraic.LaserMethod
