/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Pure.Qubit

/-!
# Antidistinguishing pure qubit states

## i. The criterion

An exclusion measurement must never report the actual input's label, but must report each
label on at least one input from the family. Its qubit effects are positive multiples of
the complementary pure projectors.

## ii. Adding a new ray

The sum of the input projectors is either scalar already or can be made scalar by adding
weight on a lower eigenvector. A repeated ray would let us fold its new coefficient back
into the original family.
-/

noncomputable section
open Matrix HermitianMat Set
open scoped Matrix InnerProductSpace ComplexOrder MatrixOrder
namespace PhyslibExt.QuantumInfo.QubitAntidistinguishability

variable {ι : Type*} [Fintype ι]
/-- Hermitian operators on a qubit. -/
private abbrev H := HermitianMat Qubit ℂ
/-- Projector of a normalized ket. -/
private abbrev ray (x : Ket Qubit) := (MState.pure x).M
/-- Complementary qubit projector. -/
private abbrev other (x : Ket Qubit) : H := 1 - ray x
/-- **Antidistinguishability.** A finite family of pure qubit states is antidistinguishable if
there is a POVM with one outcome per label such that, for each $j$, outcome $j$ has probability
zero on input $j$ and positive probability on at least one input from the family.

Source: T. Heinosaari and O. Kerppo, *Antidistinguishability of Pure Quantum States*,
J. Phys. A: Math. Theor. 51 (2018), 365303, [DOI](https://doi.org/10.1088/1751-8121/aad1fc),
read in [arXiv:1804.10457v2, Definition 1(b), p. 4](https://arxiv.org/pdf/1804.10457v2#page=4). -/
@[expose] public def Antidistinguishable (x : ι → Ket Qubit) : Prop :=
  ∃ M : POVM ι Qubit, ∀ j, M.measure (MState.pure (x j)) j = 0 ∧
    ∃ k, 0 < (M.measure (MState.pure (x k)) j : ℝ)
private lemma tr_other (x : Ket Qubit) : (other x).trace = 1 := by
  rw [other, HermitianMat.trace_sub, HermitianMat.trace_one, (MState.pure x).tr]; norm_num [Qubit]
private lemma other_pos (x : Ket Qubit) : 0 ≤ other x := by
  apply sub_nonneg.mpr; simpa only [(MState.pure x).tr, one_smul] using
    HermitianMat.le_trace_smul_one (MState.pure x).nonneg
private lemma orth_prob (x : Ket Qubit) : inner ℝ (other x) (ray x) = 0 := by
  have h : IsIdempotentElem (ray x).mat := MState.pure_mul_self x
  rw [inner_eq_re_trace, mat_sub, mat_one, h.one_sub_mul_self]
  simp
private lemma scalar (x : Ket Qubit) (A : H) (ha : 0 ≤ A)
    (zero : inner ℝ A (ray x) = 0) : A = A.trace • other x := by
  have tr (B : H) (h : inner ℝ B (ray x) = 0) : inner ℝ B (other x) = B.trace := by
    rw [other, inner_sub_right, h, sub_zero, inner_one]
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_nonpos_iff, norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    tr A zero, tr _ (orth_prob x), tr_other, mul_one]
  linarith only [HermitianMat.inner_le_mul_trace ha ha]
private lemma weights_sum (x : ι → Ket Qubit) (t : ι → ℝ)
    (h : ∑ i, t i • ray (x i) = 1) : ∑ i, t i = 2 := by
  have tr := congrArg HermitianMat.trace h; simpa [HermitianMat.trace_smul, Qubit] using tr

/-- **Qubit exclusion criterion.** A finite family of pure qubit states is
antidistinguishable exactly when a strictly positive weighted sum of its projectors is
the identity. The weights need not be probabilities: their sum is two.

Source: Heinosaari and Kerppo, J. Phys. A: Math. Theor. 51 (2018), 365303,
[DOI](https://doi.org/10.1088/1751-8121/aad1fc), read in
[arXiv:1804.10457v2, Prop. 6, (17)–(19), pp. 12–13](https://arxiv.org/pdf/1804.10457v2#page=12). -/
public theorem iff_positive_resolution (x : ι → Ket Qubit) :
    Antidistinguishable x ↔ ∃ t : ι → ℝ, (∀ i, 0 < t i) ∧ ∑ i, t i • (MState.pure (x i)).M = 1 := by
  have complement (t : ι → ℝ) (ts : ∑ i, t i = 2) :
      ∑ i, t i • other (x i) = 1 ↔ ∑ i, t i • ray (x i) = 1 := by
    simp only [other, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ts, two_smul]
    rw [sub_eq_iff_eq_add, add_right_inj, eq_comm]
  constructor
  · rintro ⟨M, hm⟩; let t i := (M.mats i).trace
    have z (i) : inner ℝ (M.mats i) (ray (x i)) = 0 := congrArg (fun y:Prob ↦ (y : ℝ)) (hm i).1
    have e i := scalar (x i) (M.mats i) (M.nonneg i) (z i)
    have pt i : 0 < t i := by
      obtain ⟨k, hk⟩ := (hm i).2
      change 0 < inner ℝ (M.mats i) (ray (x k)) at hk
      apply hk.trans_le
      simpa only [(MState.pure (x k)).tr, mul_one] using
        HermitianMat.inner_le_mul_trace (M.nonneg i) (MState.pure (x k)).nonneg
    have ts : ∑ i, t i = 2 := by simpa [t, Qubit] using congrArg HermitianMat.trace M.normalized
    have tot := M.normalized
    rw [funext e] at tot
    exact ⟨t, pt, (complement t ts).mp tot⟩
  · rintro ⟨t, tp, h⟩
    let M : POVM ι Qubit := ⟨fun i ↦ t i • other (x i),
      fun i ↦ smul_nonneg (tp i).le (other_pos _), (complement t (weights_sum x t h)).mpr h⟩
    use M; intro j; constructor
    · apply Subtype.ext
      change inner ℝ (t j • other (x j)) (ray (x j)) = 0
      rw [HermitianMat.inner_smul_left, orth_prob, mul_zero]
    · by_contra! fail
      have all (k) : inner ℝ (M.mats j) (ray (x k)) = 0 :=
        le_antisymm (fail k) (M.measure (MState.pure (x k)) j).2.1
      have tr : inner ℝ (M.mats j) (∑ k, t k • ray (x k)) = 0 := by
        rw [inner_sum]
        simp [HermitianMat.inner_smul_right, all]
      rw [h, inner_one] at tr
      change (t j • other (x j)).trace = 0 at tr
      rw [HermitianMat.trace_smul, tr_other, mul_one] at tr
      exact (tp j).ne' tr

/-- Column k of a unitary is a normalized ket. -/
private def col (U : unitaryGroup Qubit ℂ) (k : Qubit) : Ket Qubit :=
  ⟨U.val.col k, unitaryGroup_row_norm U k⟩
private lemma col_proj (U : unitaryGroup Qubit ℂ) (k : Qubit) :
    (ray (col U k)).mat = U.val * Matrix.single k k 1 * U.valᴴ := by
  ext i j; change U.val i k * star (U.val j k) = _
  fin_cases k <;> simp [Matrix.mul_apply, Matrix.single, conjTranspose_apply]
private lemma col_sum (U : unitaryGroup Qubit ℂ) : ray (col U 0) + ray (col U 1) = 1 := by
  ext1; rw [mat_add, mat_one, col_proj, col_proj, ← Matrix.add_mul, ← Matrix.mul_add]
  have e : (Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 1 1 : Matrix Qubit Qubit ℂ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.single, Matrix.one_apply]
  rw [e, Matrix.mul_one]; exact mem_unitaryGroup_iff.mp U.2
private lemma spectral_pair (F : H) : ∃ (a b : ℝ) (v w : Ket Qubit), a ≤ b ∧
    ray v + ray w = 1 ∧ F = a • ray v + b • ray w := by
  let U := F.H.eigenvectorUnitary; let eig := F.H.eigenvalues
  have dec : F = eig 0 • ray (col U 0) + eig 1 • ray (col U 1) := by
    apply HermitianMat.ext
    have e := HermitianMat.cfc_toMat_eq_sum_smul_proj F id
    rw [HermitianMat.cfc_id, Fin.sum_univ_two] at e
    rw [mat_add, mat_smul, mat_smul, col_proj, col_proj]; exact e
  by_cases h : eig 0 ≤ eig 1
  · exact ⟨_, _, _, _, h, col_sum U, dec⟩
  · exact ⟨_, _, _, _, le_of_not_ge h, (add_comm ..).trans (col_sum U), dec.trans (add_comm ..)⟩

/-- **One genuinely new pure state suffices.** If a nonempty finite family of pure qubit
states cannot be antidistinguished, another pure state can be added so that the resulting
family can. The original family may contain repeated rays; the added projector differs from
every original projector.

Source: T. Heinosaari and O. Kerppo, J. Phys. A: Math. Theor. 51 (2018), 365303,
[DOI](https://doi.org/10.1088/1751-8121/aad1fc), read in
[arXiv:1804.10457v2, (20), p. 13](https://arxiv.org/pdf/1804.10457v2#page=13) and
[Proposition 7, (21)–(22), p. 14](https://arxiv.org/pdf/1804.10457v2#page=14). -/
public theorem exists_new_completion [Nonempty ι] (x : ι → Ket Qubit)
    (h : ¬Antidistinguishable x) : ∃ y : Ket Qubit,
    (∀ j, (MState.pure y).M ≠ (MState.pure (x j)).M) ∧
    Antidistinguishable (fun i : Option ι ↦ i.elim y x) := by
  classical
  let F := ∑ j, ray (x j)
  obtain ⟨a, b, v, w, ab, vw, dec⟩ := spectral_pair F
  have tr : F.trace = (Fintype.card ι : ℝ) := by simp [F]
  have sum : a + b = (Fintype.card ι : ℝ) := by
    rw [dec] at tr; simpa [HermitianMat.trace_smul] using tr
  have bp : 0 < b := by
    have cp : (0 : ℝ) < Fintype.card ι := by positivity
    linarith
  have base : F + (b - a) • ray v = b • (1 : H) := by rw [dec, ← vw, smul_add, sub_smul]; abel
  let t := b⁻¹; let c := t * (b - a)
  have pos : 0 < t := inv_pos.mpr bp
  have scale : t • F + c • ray v = 1 := by
    change b⁻¹ • F + (b⁻¹ * (b - a)) • ray v = _
    rw [← smul_smul, ← smul_add, base, smul_smul, inv_mul_cancel₀ bp.ne', one_smul]
  have lt : a < b := by
    by_contra! no; have z : b - a = 0 := by linarith
    have c0 : c = 0 := by simp [c, z]
    apply h; apply (iff_positive_resolution x).2
    refine ⟨fun _ ↦ t, fun _ ↦ pos, ?_⟩
    rw [← Finset.smul_sum]
    simpa only [c0, zero_smul, add_zero] using scale
  have cp : 0 < c := mul_pos pos (sub_pos.mpr lt)
  refine ⟨v, ?_, ?_⟩
  · intro k same; apply h; apply (iff_positive_resolution x).2
    refine ⟨fun j ↦ t + (if j = k then c else 0),
      fun j ↦ add_pos_of_pos_of_nonneg pos (by split_ifs <;> positivity), ?_⟩
    simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      Fintype.sum_ite_eq', ← same]
    exact scale
  · apply (iff_positive_resolution _).2
    refine ⟨fun i ↦ i.elim c (fun _ ↦ t), ?_, ?_⟩
    · rintro (_ | j)
      · exact cp
      · exact pos
    · rw [Fintype.sum_option]; change c • ray v + (∑ j, t • ray (x j)) = 1
      rw [← Finset.smul_sum, add_comm]; exact scale

end PhyslibExt.QuantumInfo.QubitAntidistinguishability
