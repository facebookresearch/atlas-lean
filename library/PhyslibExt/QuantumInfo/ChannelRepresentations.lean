/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels

/-!
# Channel representations: Kraus and Choi forms

## i. Overview

The channel representation theorem (Watrous, Corollary 2.27, combining
Theorems 2.22 and 2.26) assembled over Physlib's `CPTPMap`:
a linear map between matrix spaces underlies a channel exactly when it has
a Kraus representation whose operators satisfy the completeness relation,
and exactly when its Choi matrix is positive semidefinite with
partial trace over the output factor the identity. The underlying complete-positivity
characterization is Watrous Theorem 2.22. The unitary-with-ancilla
realization (the unitary form of Stinespring's dilation theorem) is
Physlib's purification `CPTPMap.exists_purify`, not proved here.

Audit receipts: complete positivity is `MatrixMap.IsCompletelyPositive`,
with the Choi criterion `MatrixMap.choi_PSD_iff_CP_map`; the Kraus
decomposition of a completely positive map is
`MatrixMap.IsCompletelyPositive.exists_kraus`; the Kraus form
`MatrixMap.of_kraus` is completely positive by
`MatrixMap.of_kraus_isCompletelyPositive`; trace preservation reads on the
Choi matrix through `MatrixMap.IsTracePreserving_iff_trace_choi`; the
bundled constructions are `CPTPMap.CPTP_of_choi_PSD_Tr`,
`CPTPMap.choi_PSD_of_CPTP`, and the dilation `CPTPMap.exists_purify`.
Partial-trace and measurement channels are already bundled instances
(`CPTPMap.traceLeft`, `CPTPMap.traceRight`, `POVM.measurementMap`), so no
instance work remains here. The genuinely new pieces are the completeness
relation for Kraus operators of a trace-preserving map, the bundled
channel built from Kraus operators, the packaging of the equivalences,
and the transpose nonvacuity example: transposition is positive but not
completely positive, since its Choi matrix (the swap operator) has a
negative eigenvalue.

## ii. Key results

- `kraus_sum_eq_one_of_isTracePreserving`: the Kraus completeness relation.
- `exists_kraus_of_cptpMap`: every channel has Kraus operators satisfying it.
- `ofKraus`: the channel built from Kraus operators satisfying it.
- `exists_cptpMap_iff_kraus`, `exists_cptpMap_iff_choi`: the equivalences.
- `transposeMap_isPositive`, `transposeMap_not_isCompletelyPositive`:
  positivity does not imply complete positivity.

## iii. Table of contents

- Kraus completeness and the two constructions.
- The Choi and Kraus characterizations of channels.
- The transpose map.

## iv. References

John Watrous, The Theory of Quantum Information, Cambridge University
Press, 2018, Theorem 2.22 (complete positivity), Theorem 2.26
(trace preservation), Corollary 2.27 (channel representations combining
Theorems 2.22 and 2.26), and Section 2.2 (dilations).
-/

@[expose] public section

namespace PhyslibExt.QuantumInfo.Channels

open scoped Matrix ComplexOrder

set_option autoImplicit false

/-- **Kraus completeness relation.** If the Kraus map of `K` is trace
preserving, then `∑ k, (K k)ᴴ * K k = 1`. -/
lemma kraus_sum_eq_one_of_isTracePreserving {dIn dOut : Type*}
    [Fintype dIn] [Fintype dOut] [DecidableEq dIn]
    {κ : Type*} [Fintype κ] (K : κ → Matrix dOut dIn ℂ)
    (hTP : (MatrixMap.of_kraus K K).IsTracePreserving) :
    ∑ k, (K k).conjTranspose * (K k) = 1 := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun X ↦ ?_
  rw [Matrix.one_mul, ← hTP X]
  simp [MatrixMap.of_kraus, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_mul_cycle (K _) X]

/-- **Kraus operators of a channel.** Every `CPTPMap` is the Kraus map of a
family of operators satisfying the completeness relation. -/
lemma exists_kraus_of_cptpMap {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]
    [DecidableEq dIn] (Λ : CPTPMap dIn dOut) :
    ∃ K : (dOut × dIn) → Matrix dOut dIn ℂ,
      Λ.map = MatrixMap.of_kraus K K ∧ ∑ k, (K k).conjTranspose * (K k) = 1 := by
  obtain ⟨K, hK⟩ := Λ.cp.exists_kraus
  exact ⟨K, hK, kraus_sum_eq_one_of_isTracePreserving K (hK ▸ Λ.TP)⟩

/-- **The channel of a Kraus family** satisfying the completeness relation. -/
def ofKraus {dIn dOut : Type*} [Fintype dIn] [Fintype dOut] [DecidableEq dIn]
    [DecidableEq dOut] {κ : Type*} [Fintype κ] (K : κ → Matrix dOut dIn ℂ)
    (hK : ∑ k, (K k).conjTranspose * (K k) = 1) : CPTPMap dIn dOut where
  toLinearMap := MatrixMap.of_kraus K K
  cp := MatrixMap.of_kraus_isCompletelyPositive K
  TP := MatrixMap.IsTracePreserving.of_kraus_isTracePreserving K K hK

/-- The underlying map of `ofKraus` is the Kraus map. -/
lemma ofKraus_map {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]
    [DecidableEq dIn] [DecidableEq dOut] {κ : Type*} [Fintype κ]
    (K : κ → Matrix dOut dIn ℂ) (hK : ∑ k, (K k).conjTranspose * (K k) = 1) :
    (ofKraus K hK).map = MatrixMap.of_kraus K K :=
  rfl

/-- **Kraus characterization of channels** (Watrous, Corollary 2.27): a
linear map underlies a `CPTPMap` exactly when it is the Kraus map of a
family satisfying the completeness relation. -/
lemma exists_cptpMap_iff_kraus {dIn dOut : Type*} [Fintype dIn]
    [Fintype dOut] [DecidableEq dIn] [DecidableEq dOut]
    (Φ : MatrixMap dIn dOut ℂ) :
    (∃ Λ : CPTPMap dIn dOut, Λ.map = Φ) ↔
      ∃ K : (dOut × dIn) → Matrix dOut dIn ℂ,
        Φ = MatrixMap.of_kraus K K ∧ ∑ k, (K k).conjTranspose * (K k) = 1 := by
  constructor
  · rintro ⟨Λ, rfl⟩
    exact exists_kraus_of_cptpMap Λ
  · rintro ⟨K, rfl, hK⟩
    exact ⟨ofKraus K hK, ofKraus_map K hK⟩

/-- **Choi characterization of channels** (Watrous, Corollary 2.27): a linear
map underlies a `CPTPMap` exactly when its Choi matrix is positive
semidefinite and its partial trace over the output factor is the identity. -/
lemma exists_cptpMap_iff_choi {dIn dOut : Type*} [Fintype dIn]
    [Fintype dOut] [DecidableEq dIn]
    (Φ : MatrixMap dIn dOut ℂ) :
    (∃ Λ : CPTPMap dIn dOut, Λ.map = Φ) ↔
      Φ.choi_matrix.PosSemidef ∧ Φ.choi_matrix.traceLeft = 1 := by
  constructor
  · rintro ⟨Λ, rfl⟩
    exact ⟨Λ.choi_PSD_of_CPTP, Λ.map.IsTracePreserving_iff_trace_choi.mp Λ.TP⟩
  · rintro ⟨hPSD, hTr⟩
    exact ⟨CPTPMap.CPTP_of_choi_PSD_Tr hPSD hTr, MatrixMap.choi_map_inv Φ⟩

/-- **The transpose map** on square matrices, as a matrix map. -/
def transposeMap (d : Type*) [Fintype d] : MatrixMap d d ℂ where
  toFun X := X.transpose
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

/-- Transposition is positive: it sends positive semidefinite matrices to
positive semidefinite matrices. -/
lemma transposeMap_isPositive {d : Type*} [Fintype d] :
    (transposeMap d).IsPositive := by
  intro M hM
  simpa [transposeMap] using hM.transpose

/-- Transposition on a two-dimensional space is not completely positive:
its Choi matrix is the swap operator, which has eigenvalue `-1`. -/
lemma transposeMap_not_isCompletelyPositive :
    ¬ (transposeMap (Fin 2)).IsCompletelyPositive := by
  intro hCP
  -- Test vector: `1` at `(0, 1)` and `-1` at `(1, 0)`; the Choi quadratic form there is `-2`.
  have h := ((MatrixMap.choi_PSD_iff_CP_map _).mp hCP).dotProduct_mulVec_nonneg
    fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  norm_num [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, MatrixMap.choi_matrix, transposeMap,
    Matrix.single, Complex.nonneg_iff] at h

end PhyslibExt.QuantumInfo.Channels
