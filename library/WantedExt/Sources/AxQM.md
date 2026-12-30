# AxQM audit fragment

This file records provenance for every statement ported from AxQM as a `theorem_wanted`, including
those since proved. AxQM is Axiomatic AI's proof-synthesis benchmark for quantum computing and
quantum information (github.com/Axiomatic-AI/AxQM, branch `independent`, commit
`2ccf167efca86eb5164f1df8cedb72b84626b479`, Apache License 2.0). AxQM states 1019 tasks covering
479 items (exercises, problems, theorems) of M. A. Nielsen and I. L. Chuang, *Quantum
Computation and Quantum Information* (Cambridge University Press), on a Lean v4.30.0-rc1 Mathlib
fork and its own quantum-mechanics library (`QSystem`, `State`, `Evolution`, about 1,400
declarations).

Statements that need no AxQM definitions, and are neither proved elsewhere in this repository's
imports nor provable in a few lines from Mathlib, are ported: 12 of them. Those proved since are in
`MathlibExt` or `CSLibExt`; those retired as duplicates of a theorem of this repository say so in
their rows; none is wanted any longer. Another 2 are listed under
[Restated statements](#restated-statements). Each ported
statement keeps its AxQM docstring and source context (`open`s, section variables), with
`theorem … := sorry` converted to `theorem_wanted` under an unqualified name; one hypothesis is
replaced (Exercise 12.27, documented in its docstring), one is removed (`[Nontrivial E]` of
Exercise 11.19, whose proved statement also covers the zero space; see its row), and
`generalized_klein_inequality`
(Problem 11.1) takes its section's finite dimension as a binder, as AxQM's `theorem` assumes it,
with its docstring restated to give its hypotheses; the docstring of the proved
`commute_iff_exists_orthonormalBasis_forall_apply_eq_smul` (Theorem 2.2) is rewritten to state its
scalars and limit its source's credit. A stratified audit of 40 AxQM tasks
found 36 faithful to their book items, 3 with minor issues, 1 vacuous (Exercise 12.38, not
ported), and none false. Each ported statement was also read against its cited item and checked
for a short Mathlib proof; statements with one are listed under "Not ported" below.

Not ported, with counts (the first three rows were checked by elaboration, compiled proofs, or
reading the existing declaration; the others come from the audit's definition-closure
heuristic):

| group | tasks | reason |
|---|---|---|
| duplicates of results proved in `MathlibExt` or Physlib | 6 | listed at the end |
| trivial or filler statements of the Mathlib-only tier | 51 | listed at the end |
| statements using AxQM `QSystem`/`State` section variables | 4 | need the AxQM framework |
| statements needing only small AxQM `ToMathlib` definitions (entropy, marginals, Kraus sums, codes) | 110 | port after restating on existing definitions such as `MathlibExt` Shannon entropy and matrix Kraus maps |
| statements needing AxQM matrix-level definitions (Paulis, gates, stabilizer tableaux) | 287 | need about 400 small definitions |
| statements needing the AxQM `QSystem`/`State`/`Evolution` framework | 529 | would be a third quantum-information API next to `MathlibExt`'s `DensityMatrix` and Physlib's `MState` |
| statements needing the semilinear `PiTensorProduct` inner product of the fork | about 20 | not available upstream |

About 12 tasks across these groups restate results already proved elsewhere in a different
representation: strong subadditivity, weak monotonicity, the basic von Neumann entropy bounds,
Klein's inequality, and monotonicity of relative entropy in Physlib's `QuantumInfo`; the Kraus
representation, Kraus unitary freedom, the Choi-rank bound, and Schmidt rank equals marginal
rank in `MathlibExt`; and the binary-entropy facts in Mathlib (AxQM states them in bits).

## AxQM NOTICE (attribution notices that pertain to the ported statements)

```text
AxQM — a proof-synthesis benchmark for quantum computing and quantum information
Copyright (c) 2026 Axiomatic AI

Licensed under the Apache License, Version 2.0. The full terms are in the file
LICENSE. SPDX-License-Identifier: Apache-2.0

Original to Axiomatic AI: AxQM/, scripts/grade/, bench/, README.md. These
contain no mathlib4 code.

SUI GENERIS DATABASE RIGHTS

The Apache License granted above is a licence of copyright and of certain
patent claims; by its terms it grants nothing else. To the extent that
Axiomatic AI holds a sui generis database right (Directive 96/9/EC and the
national laws implementing it) or any comparable right in the contents of
bench/ -- the task index, the task dependency graph, the difficulty bands and
the task fingerprints -- Axiomatic AI additionally grants to every recipient a
perpetual, worldwide, non-exclusive, no-charge, royalty-free, irrevocable
licence to extract and re-utilise the whole or any substantial part of those
contents, on the same terms and subject to the same conditions as the Apache
License.

This is a grant in addition to the Apache License. It does not modify the
Apache License, and nothing in it withdraws any permission the Apache License
already gives.


NIELSEN AND CHUANG

Each task in this benchmark is a Lean 4 statement of a result or exercise from
Quantum Computation and Quantum Information by Michael A. Nielsen and Isaac L.
Chuang (Cambridge University Press), cited by item number and page. The book is
not reproduced here: no passage of it is quoted, and each task states its
mathematical claim in Lean rather than in the book's words. Rights in the book
remain with its rights holders, and nothing granted above extends to them.
```

## Ported statements

| declaration | source file | authoritative source | Lean variant/scope |
|---|---|---|---|
| commute_iff_exists_orthonormalBasis_forall_apply_eq_smul | MathlibExt/Analysis/InnerProductSpace/SimultaneousDiagonalization.lean | Nielsen and Chuang, Theorem 2.2; AxQM `LinearMap.IsSymmetric.commute_iff_exists_orthonormalBasis_forall_apply_eq_smul` (`AxQM/ToMathlib/Analysis/InnerProductSpace/JointEigenspace.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | verbatim statement, proved; first ported as a `theorem_wanted`; docstring rewritten to state the scalars and limit the source's credit |
| isBigO_exp_smul_add_sub_exp_half_smul_mul_exp_smul_mul_exp_half_smul | MathlibExt/Analysis/Normed/Algebra/ExponentialSplitting.lean | Nielsen and Chuang, Exercise 4.49; AxQM `NormedSpace.isBigO_exp_smul_add_sub_exp_half_smul_mul_exp_smul_mul_exp_half_smul` (`AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | verbatim statement, proved; first ported as a `theorem_wanted` |
| isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul | MathlibExt/Analysis/Normed/Algebra/ExponentialSplitting.lean | Nielsen and Chuang, Exercise 4.49; AxQM `NormedSpace.isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul` (`AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | verbatim statement, proved; first ported as a `theorem_wanted` |
| isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul_mul_exp_lie | MathlibExt/Analysis/Normed/Algebra/ExponentialSplitting.lean | Nielsen and Chuang, Exercise 4.49; AxQM `NormedSpace.isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul_mul_exp_lie` (`AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | verbatim statement, proved; first ported as a `theorem_wanted` |
| tendsto_pow_exp_smul_mul_exp_smul | MathlibExt/Analysis/Normed/Algebra/ExponentialSplitting.lean | Nielsen and Chuang, Theorem 4.3; AxQM `NormedSpace.tendsto_pow_exp_smul_mul_exp_smul` (`AxQM/ToMathlib/Analysis/Normed/Algebra/LieTrotter.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | verbatim statement, proved; first ported as a `theorem_wanted` |
| sum_pi_subgroup_zmod_eq_natCard_iff | MathlibExt/Analysis/Fourier/FiniteAbelian/SubgroupCharacterSum.lean | Nielsen and Chuang, Exercise 5.26; AxQM `AddChar.sum_pi_subgroup_zmod_eq_natCard_iff` (`AxQM/ToMathlib/Analysis/Fourier/FiniteAbelian/SubgroupCharacterSum.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | verbatim statement, proved; first ported as a `theorem_wanted`; the source's `DecidablePred` instance on `AddSubgroup.pi` is declared file-locally |
| not_forall_exists_convs_eq_of_abs_sub_le | MathlibExt/NumberTheory/DiophantineApproximation/LegendreSharp.lean | Nielsen and Chuang, Theorem 5.1; AxQM `Real.not_forall_exists_convs_eq_of_abs_sub_le` (`AxQM/ToMathlib/NumberTheory/DiophantineApproximation/LegendreSharp.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | verbatim statement, proved; first ported as a `theorem_wanted` |
| orderFinding_good_units_card_ge | CSLibExt/Algorithms/Quantum/Shor/OrderToFactorProbability.lean | Nielsen and Chuang, Theorem 5.3; AxQM `ZMod.orderFinding_good_units_card_ge` (`AxQM/ToMathlib/RingTheory/ZMod/OrderFinding.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | verbatim statement, first ported as a `theorem_wanted`; retired as a duplicate: `Cslib.Shor.card_units_good_for_factoring_ge` proves the same bound divided by `2 ^ (N.primeFactors.card - 1)`, in the real numbers and without `1 < N`; the natural-number form is derived from it in `CSLibExtTest/Algorithms/Quantum/Shor/OrderFindingGoodUnits.lean` |
| exists_linear_isCycle_perm_transvecCount | MathlibExt/FieldTheory/Finite/GeneratorMulPermutation.lean | Nielsen and Chuang, Problem 7.1; AxQM `GaloisField.exists_linear_isCycle_perm_transvecCount` (`AxQM/ToMathlib/FieldTheory/Finite/GeneratorMulPermutation.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | verbatim statement, proved; first ported as a `theorem_wanted`; opens `Matrix.TransvectionStruct` as the source does |
| exists_conjStarAlgEquiv_oneDesign | MathlibExt/Analysis/InnerProductSpace/DepolarizingTwirl.lean | Nielsen and Chuang, Exercise 11.19; AxQM `LinearIsometryEquiv.exists_conjStarAlgEquiv_oneDesign` (`AxQM/ToMathlib/Analysis/InnerProductSpace/DepolarizingTwirl.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | hypothesis removed: AxQM's `[Nontrivial E]` (the statement also holds on the zero space, so AxQM's statement is the special case of a nontrivial space); proved; first ported as a `theorem_wanted` |
| generalized_klein_inequality | MathlibExt/Analysis/InnerProductSpace/GeneralizedKleinInequality.lean | Nielsen and Chuang, Problem 11.1; AxQM `generalized_klein_inequality` (`AxQM/ToMathlib/Analysis/InnerProductSpace/GeneralizedKleinInequality.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | verbatim statement, proved; first ported as a `theorem_wanted`, with the section's `[FiniteDimensional ℂ E] [CompleteSpace E]` as binders so that finite dimension is assumed, as in AxQM's `theorem`; docstring restated to give its hypotheses |
| card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow | MathlibExt/Probability/Sampling/RandomSamplingErrorBound.lean | Nielsen and Chuang, Exercise 12.27; AxQM `Finset.card_powersetCard_filter_inter_lt_and_lt_div_choose_le_two_pow` (`AxQM/ToMathlib/InformationTheory/RandomSamplingErrorBound.lean`), Axiomatic-AI/AxQM@2ccf167, Apache-2.0 | hypothesis replaced: AxQM's `ε n ≤ |E| − 2(s − 1)` by the separation `s + ε n ≤ t` between the two thresholds; proved; first ported as a `theorem_wanted` |

## Not ported: duplicates, trivial statements, and filler

| AxQM declaration | reason |
|---|---|
| `AddChar.sum_pi_subgroup_zmod_prod` | trivial: a short proof from Mathlib (`Fintype.prod_sum`, `Fintype.sum_equiv`) compiles |
| `AxQM.Concrete.barencoGateBudget_isBigO_sq` | filler: the bound `8k(k+1) + 2k + 5 = O(k²)` carries none of the circuit content of Exercises 4.29 and 4.30 |
| `AxQM.Concrete.exists_mem_specialOrthogonalGroup_symmetric_factor` | trivial: a short proof from Mathlib (`Matrix.det_of_mem_unitary`, `Matrix.mem_specialOrthogonalGroup_iff`, `Matrix.det_neg`) compiles |
| `AxQM.Concrete.exists_specialOrthogonalGroup_symmetric_factor_det_neg` | trivial: a short proof from Mathlib (`Matrix.det_neg`) compiles |
| `AxQM.Concrete.four_pow_half_order_ne_neg_one_zmod_ninetyOne` | trivial: a short proof from Mathlib (`orderOf_eq_iff`) compiles |
| `AxQM.Concrete.four_pow_half_order_zmod_ninetyOne` | trivial: a short proof from Mathlib (`orderOf_eq_iff`) compiles |
| `AxQM.Concrete.gcd_four_pow_half_order_pred_ninetyOne` | trivial: a short proof from Mathlib (`orderOf_eq_iff`) compiles |
| `AxQM.Concrete.ninetyOne_odd` | trivial: `decide` (and `Nat.odd_iff`) closes `Odd 91` |
| `AxQM.Concrete.orderOf_five_zmod_twentyOne` | trivial: a short proof from Mathlib (`orderOf_eq_iff`) compiles |
| `AxQM.Concrete.orderOf_four_zmod_ninetyOne` | trivial: a short proof from Mathlib (`orderOf_eq_iff`) compiles |
| `AxQM.Concrete.sin_groverAngle` | trivial: a short proof from Mathlib (`Real.sin_two_mul`, `Real.sqrt_mul`, `Real.sqrt_div`) compiles |
| `CStarMatrix.exists_expUnitary_eq_of_mem_unitary` | trivial: a short proof from Mathlib (`CStarMatrix.expUnitary_argSelfAdjoint`) compiles |
| `CStarMatrix.expUnitary_argSelfAdjoint` | trivial: a short proof from Mathlib (`Unitary.argSelfAdjoint`, `Set.Finite.continuousOn`, `Matrix.finite_spectrum`) compiles |
| `ConcaveOn.slice_left` | trivial: a short proof from Mathlib (`Set.mk_mem_prod`, `Convex.combo_self`) compiles |
| `ContinuousLinearMap.exists_unitary_isPositive_polar` | duplicate: `Matrix.exists_unitaryGroup_posSemidef` (`MathlibExt/LinearAlgebra/Matrix/Factorizations/Polar.lean`) proves the polar decomposition in matrix form; the right form `A = K U` follows by conjugation |
| `ContinuousLinearMap.unitary_factor_unique_of_isUnit` | duplicate: `exists_unique_unitaryGroup_posDef_of_isUnit_det` (`MathlibExt/LinearAlgebra/Matrix/Factorizations/Polar.lean`) proves uniqueness of the unitary factor for invertible matrices over `RCLike` (a positive factor of an invertible operator is positive definite) |
| `GaloisField.transvecCount_isBigO_sq` | filler: `2n² = O(n²)` carries none of the content of Problem 7.1 |
| `InnerProductSpace.gramSchmidtNormed_span_eq_top` | trivial: a short proof from Mathlib (`InnerProductSpace.span_gramSchmidtNormed_range`, `InnerProductSpace.span_gramSchmidt`, `Module.Basis.span_eq`) compiles |
| `IsStarProjection.kronecker` | trivial: a short proof from Mathlib (`Matrix.mul_kronecker_mul`, `Matrix.conjTranspose_kronecker`) compiles |
| `LinearMap.IsSymmetric.inner_eq_zero_of_hasEigenvector_of_ne` | trivial: a short proof from Mathlib (`LinearMap.IsSymmetric.orthogonalFamily_eigenspaces`, `Module.End.hasEigenvector_iff`) compiles |
| `LinearMap.adjoint_sum_smul` | trivial: a short proof from Mathlib (`map_sum`, `LinearEquiv.map_smulₛₗ`) compiles |
| `LinearMap.exists_unitaryExtend` | trivial: a short proof from Mathlib (`LinearIsometry.extend`, `LinearMap.isometryOfInner`, `LinearIsometry.toLinearIsometryEquiv`) compiles |
| `LinearMap.isSelfAdjoint_iff_exists_orthonormalBasis_real` | trivial: a short proof from Mathlib (`LinearMap.IsSymmetric.apply_eigenvectorBasis`, `OrthonormalBasis.inner_eq_ite`, `LinearMap.isSymmetric_iff_isSelfAdjoint`) compiles |
| `LinearMap.isSelfAdjoint_of_forall_inner_map_self_nonneg` | trivial: a short proof from Mathlib (`LinearMap.isSymmetric_iff_isSelfAdjoint`, `LinearMap.isSymmetric_iff_inner_map_self_real`, `Complex.nonneg_iff`) compiles |
| `LinearMap.isStarNormal_iff_exists_orthonormalBasis` | duplicate: `compactNormal_hilbertBasis` (`MathlibExt/Analysis/InnerProductSpace/CompactSpectral.lean`) gives an orthonormal eigenbasis for compact normal operators, which in finite dimension is every normal operator; the converse is direct |
| `LinearMap.isSymmetric_of_forall_inner_map_self_nonneg` | trivial: a short proof from Mathlib (`LinearMap.isSymmetric_iff_inner_map_self_real`, `Complex.nonneg_iff`, `Complex.conj_eq_iff_im`) compiles |
| `LinearMap.toMatrixOrthonormal_change_orthonormalBasis` | trivial: a short proof from Mathlib (`basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix`, `OrthonormalBasis.repr_apply_apply`) compiles |
| `LinearMap.toMatrixOrthonormal_rankOne` | trivial: a short proof from Mathlib (`LinearMap.toMatrixOrthonormal_apply_apply`, `InnerProductSpace.rankOne_apply`, `orthonormal_iff_ite`) compiles |
| `Matrix.IsHermitian.kronecker` | trivial: a short proof from Mathlib (`Matrix.conjTranspose_kronecker`) compiles |
| `Matrix.IsHermitian.sqrt_conjTranspose_mul_self` | trivial: a short proof from Mathlib (`Matrix.IsHermitian.eq`) compiles |
| `Matrix.PosSemidef.eq_one_mul_sqrt_conjTranspose_mul_self` | trivial: a short proof from Mathlib (`CFC.sqrt_mul_self`, `Matrix.PosSemidef.nonneg`) compiles |
| `Matrix.PosSemidef.sqrt_conjTranspose_mul_self` | trivial: a short proof from Mathlib (`CFC.sqrt_mul_self`, `Matrix.PosSemidef.nonneg`) compiles |
| `Matrix.PosSemidef.sqrt_mul_conjTranspose_self` | trivial: a short proof from Mathlib (`CFC.sqrt_mul_self`, `Matrix.PosSemidef.nonneg`) compiles |
| `Matrix.eq_mul_sqrt_conjTranspose_mul_self_of_mem_unitaryGroup` | trivial: a short proof from Mathlib (`Matrix.mem_unitaryGroup_iff'`, `CFC.sqrt_one`) compiles |
| `Matrix.exists_unitary_mul_diagonal_mul_unitary` | duplicate: `Matrix.exists_unitaryGroup_diagonal_nonneg` (`MathlibExt/LinearAlgebra/Matrix/Factorizations/SVD.lean`) proves the complex SVD and `real_singular_value_decomposition` (`Atlas.MathlibExt.LinearAlgebra.Matrix.RealSVD`) the real one; only the `RCLike` packaging is new |
| `Matrix.hammingCode_length` | trivial: a short proof from Mathlib (`Fintype.card_subtype_compl`) compiles |
| `Matrix.isHermitian_iff_forall_spectrum_im_eq_zero` | trivial: a short proof from Mathlib (`SpectrumRestricts.real_iff`, `IsSelfAdjoint.spectrumRestricts`, `QuasispectrumRestricts.isSelfAdjoint`) compiles |
| `Matrix.map_star_kronecker` | trivial: a short proof from Mathlib (`Matrix.kronecker_apply`, `star_mul`) compiles |
| `Matrix.mul_eq_zero_of_range_mulVecLin_eq_ker` | trivial: a short proof from Mathlib (`LinearMap.mem_range_self`, `Matrix.mulVec_mulVec`, `Matrix.mulVec_single_one`) compiles |
| `Matrix.sqrt_conjTranspose_mul_self_of_mem_unitaryGroup` | trivial: a short proof from Mathlib (`Matrix.mem_unitaryGroup_iff'`, `CFC.sqrt_one`) compiles |
| `Matrix.sqrt_mul_conjTranspose_self_of_mem_unitaryGroup` | trivial: a short proof from Mathlib (`Matrix.mem_unitaryGroup_iff`, `CFC.sqrt_one`) compiles |
| `Module.End.HasEigenvalue.norm_eq_one_of_mem_unitary` | trivial: a short proof from Mathlib (`ContinuousLinearMap.norm_map_of_mem_unitary`, `Module.End.HasEigenvalue.exists_hasEigenvector`) compiles |
| `Nat.Primes.tsum_one_div_sq_le` | trivial: a short proof from Mathlib (`hasSum_zeta_two`, `tsum_comp_le_tsum_of_inj`, `Summable.sum_add_tsum_nat_add`) compiles |
| `NormedSpace.exp_neg_I_mul_smul_sum_of_commute` | trivial: a short proof from Mathlib (`NormedSpace.exp_sum_of_commute`, `Finset.smul_sum`) compiles |
| `Orthonormal.two_mul_card_sub_two_mul_sqrt_card_le_sum_norm_sub_sq` | trivial: a short proof from Mathlib (`Orthonormal.inner_sum`, `norm_sub_sq`, `re_inner_le_norm`) compiles |
| `ProbabilityTheory.tendsto_meas_abs_sum_range_div_sub_gt` | trivial: a short proof from Mathlib (`ProbabilityTheory.strong_law_ae_real`, `MeasureTheory.tendstoInMeasure_of_tendsto_ae`, `MeasureTheory.tendstoInMeasure_iff_dist`) compiles |
| `Real.exists_const_mul_log_of_map_mul_eq_add` | trivial: a short proof from Mathlib (`AddMonoidHom.toRealLinearMap`, `Real.exp_log`, `Real.exp_add`) compiles |
| `TensorProduct.concaveAt_trace_one_sub_isPositive` | duplicate: Lieb's concavity theorem is `liebTrace_jointlyConcaveOn_pdSet` in Physlib (`QuantumInfo/ForMathlib/HayataGroup/TraceInequality/LiebAndoTrace.lean`), stated for positive definite operators on one space; this positive semidefinite, two-space form follows by continuity and a block embedding |
| `TensorProduct.concaveOn_trace_one_sub_isPositive` | duplicate: same theorem as the previous row, packaged as `ConcaveOn` |
| `TensorProduct.mapL_isPositive` | trivial: a short proof from Mathlib (`CStarAlgebra.nonneg_iff_eq_star_mul_self`, `TensorProduct.mapL_mul`, `TensorProduct.adjoint_mapL`) compiles |
| `ZMod.not_orderFinding_good_units_printed_bound` | trivial: a short proof from Mathlib (`orderOf_neg_one`, `orderOf_units`, `Nat.totient_prime`) compiles |
| `integral_Ioi_one_div_sq_two` | trivial: a short proof from Mathlib (`integral_Ioi_rpow_of_lt`, `MeasureTheory.setIntegral_congr_fun`, `Real.rpow_neg`) compiles |
| `irrational_div_two_pi_of_cos_eq_three_div_five` | trivial: a short proof from Mathlib (`niven`) compiles |
| `isSelfAdjoint_smul_commutator` | trivial: a short proof from Mathlib (`star_smul`, `Ring.lie_def`, `skewAdjoint.mem_iff`) compiles |
| `star_lie` | trivial: a short proof from Mathlib (`Ring.lie_def`, `star_sub`, `star_mul`) compiles |
| `sum_smul_inner` | trivial: a short proof from Mathlib (`sum_inner`, `inner_smul_left`) compiles |
| `two_div_three_mul_sq_le_integral_one_div_sq` | trivial: a short proof from Mathlib (`intervalIntegral.integral_eq_sub_of_hasDerivAt`, `hasDerivAt_inv`) compiles |

## Restated statements

These statements are restated on `MathlibExt` definitions, or on Mathlib
matrices, in place of AxQM's `QSystem`/`State` framework and its `ToMathlib` definitions. Each
was screened against Physlib's `QuantumInfo`, `MathlibExt`, Mathlib, `WantedExt` and the open
pull requests, tried with `exact?`, `simp` and `aesop`, and compared with its AxQM statement and
cited item; the last column summarizes each docstring's `Lean variant:` sentence. Seven other
candidates of the same batch were not
restated: Exercise 9.8 (trace-norm convexity, Physlib `Matrix.traceNorm_convex`), Lemma 9.5
(Physlib `Matrix.traceNorm_eq_max_re_tr_U`), Theorem 2.6 (the one-dimensional-input case of
`MathlibExt`'s Kraus unitary freedom `CompletelyPositiveMap.exists_unitaryGroup_of_kraus_eq`),
Theorem 2.7 (the singular value decomposition of the coefficient matrix,
`Matrix.exists_unitaryGroup_diagonal_nonneg` in `MathlibExt`), and Exercise 10.51, Problem 10.5
and Problem 7.2 (they need classical linear codes and the CSS construction, gate teleportation
circuits, and linear-optics gates).

| declaration | file | authoritative source | Lean variant/scope |
|---|---|---|---|
| majorize_iff_exists_sum_smul_unitary_conj | MathlibExt/LinearAlgebra/Matrix/Majorization.lean | Nielsen and Chuang, Theorem 12.13; AxQM `Matrix.IsHermitian.majorize_iff_exists_sum_smul_unitary_conj` (`AxQM/ToMathlib/Analysis/Matrix/HermitianMajorization.lean`) | AxQM's `Majorize` written out with subset sums of eigenvalues (equivalent) |
| majorize_iff_exists_sum_perm | MathlibExt/LinearAlgebra/Matrix/MajorizationPermutations.lean | Nielsen and Chuang, Proposition 12.11; AxQM `majorize_iff_exists_sum_perm` (`AxQM/ToMathlib/Analysis/Convex/Majorization.lean`) | AxQM's `Majorize` written out with subset sums (equivalent) |
