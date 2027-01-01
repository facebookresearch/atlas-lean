/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Channels.CPTP
public import QuantumInfo.States.Ensemble
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Local qubit channels preserving classicality

A qubit channel acting on Bob preserves every bipartite state classical on Bob exactly when it
is unital or all its outputs are diagonal in one orthonormal basis.

## i. Overview

The module defines states classical on Bob's qubit and classifies the qubit channels on Bob that
map every such state to another one. When neither alternative holds, a flagged input with a
two-valued classical flag on Alice witnesses the failure.

## ii. Key results

- `ClassicalOnBob`: the joint state is classical on Bob's qubit.
- `preserves_classical_iff`: the classification of classicality-preserving qubit channels.
- `flaggedInput`: the equal mixture of two orthogonal flagged inputs.
- `exists_flagged_failure`: a flagged input whose output is not classical on Bob.

## iii. Table of contents

- A. Classical states on Bob
- B. Classifying the channel

## iv. References

- X. Hu, H. Fan, D. L. Zhou and W.-M. Liu, *Necessary and sufficient conditions for local
  creation of quantum correlation*, Phys. Rev. A 85 (2012), 032102, read in arXiv:1112.3141v2.
- A. Streltsov, H. Kampermann and D. Bruß, *Behavior of Quantum Correlations under Local
  Noise*, Phys. Rev. Lett. 107, 170502 (2011), DOI 10.1103/PhysRevLett.107.170502
  (not read; unverified).
- A. Datta, *Studies on the Role of Entanglement in Mixed-state Quantum Computation*,
  arXiv:0807.4490v1 (28 Jul 2008) (not read; unverified).

## A. Classical states on Bob

For a qubit on Bob's side, being classical means that one orthonormal basis on Bob makes
the joint state a sum of positive Alice blocks tensored with Bob's two basis projectors.

## B. Classifying the channel

The images of complementary basis projectors sum to the image of the identity. If that
sum is not scalar, its two eigenspaces determine the only possible common output basis.
A two-valued classical flag on Alice suffices to witness a failure.
-/

noncomputable section
open Matrix Ensemble
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace PhyslibExt.QuantumInfo.ClassicalityPreserving

private abbrev Q := Fin 2
private abbrev O := Matrix Q Q ℂ
private abbrev U := unitaryGroup Q ℂ
/-- Projector onto a column of the basis matrix. -/
private abbrev proj (u : U) (k : Q) := vecMulVec (u.val.col k) (star (u.val.col k))
/-- A normalized basis ket. -/
private abbrev ket (u : U) (k : Q) : Ket Q := ⟨u.val.col k, Matrix.unitaryGroup_row_norm u k⟩
private lemma proj_sum (u : U) : ∑ k, proj u k = 1 := by
  ext i j; exact congrFun₂ (mem_unitaryGroup_iff.mp u.2) i j
private lemma proj_pure (u : U) (i) : (MState.pure (ket u i)).m = proj u i := by ext j k; rfl
/-- Express an observable in the specified basis. -/
private abbrev coord (u : U) := (Unitary.conjStarAlgAut ℂ O u).symm
private lemma diag_comm (u : U) (X Y : O) (hx : (coord u X).IsDiag) (hy : (coord u Y).IsDiag) :
    Commute X Y := by
  apply Commute.of_map (EquivLike.injective (coord u))
  rw [← hx.diagonal_diag, ← hy.diagonal_diag]
  exact commute_diagonal _ _
private lemma equal_eigs (X : O) (h : X.IsHermitian) (same : h.eigenvalues 0 = h.eigenvalues 1) :
    X = (h.eigenvalues 0 : ℂ) • (1 : O) := by
  apply EquivLike.injective (coord h.eigenvectorUnitary)
  rw [map_smul, map_one, coord, Unitary.conjStarAlgAut_symm,
    h.conjStarAlgAut_star_eigenvectorUnitary, Matrix.smul_one_eq_diagonal]
  congr 1
  funext i; fin_cases i <;> simp [same]
private lemma common (S : O) (hs : S.IsHermitian) (diff : hs.eigenvalues 0 ≠ hs.eigenvalues 1)
    (Y : O) (c : Commute S Y) : (coord hs.eigenvectorUnitary Y).IsDiag := by
  let Z := coord hs.eigenvectorUnitary Y
  have h := (c.map (Unitary.conjStarAlgAut ℂ O (star hs.eigenvectorUnitary))).eq
  rw [hs.conjStarAlgAut_star_eigenvectorUnitary, ← Unitary.conjStarAlgAut_symm] at h
  intro i j ne; have e := congrFun₂ h i j
  change (diagonal (fun i ↦ (hs.eigenvalues i : ℂ)) * Z) i j =
    (Z * diagonal (fun i ↦ (hs.eigenvalues i : ℂ))) i j at e
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (Z i j)] at e
  have distinct : (hs.eigenvalues i : ℂ) ≠ hs.eigenvalues j := by
    exact_mod_cast (show hs.eigenvalues i ≠ hs.eigenvalues j by
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm diff])
  exact (mul_eq_mul_right_iff.mp e).resolve_left distinct
private lemma expand (u : U) (X : O) (z : Q → ℂ) :
    coord u X = diagonal z ↔ X = ∑ k, z k • proj u k := by
  rw [coord, StarAlgEquiv.symm_apply_eq]
  refine iff_of_eq (congrArg (X = ·) ?_)
  change u.val * diagonal z * u.valᴴ = _
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, proj, vecMulVec_apply,
    conjTranspose_apply, mul_comm, mul_assoc]

/-- **Classical on Bob's qubit.** One orthonormal basis on Bob decomposes the joint density
state as positive, subnormalized Alice blocks tensored with the basis projectors. The block
traces sum to one because the joint state has trace one. A block may vanish.

Source: X. Hu, H. Fan, D. L. Zhou and W.-M. Liu, *Necessary and sufficient conditions for
local creation of quantum correlation*, Phys. Rev. A 85 (2012), 032102,
[DOI](https://doi.org/10.1103/PhysRevA.85.032102), read in
[arXiv:1112.3141v2, (1), p. 1](https://arxiv.org/pdf/1112.3141v2#page=1).
Hu et al. credit the characterization (1) of states classical on Bob to
A. Datta, *Studies on the Role of Entanglement in Mixed-state Quantum Computation*,
arXiv:0807.4490v1 (28 Jul 2008) (not read; unverified). Here the probability and conditional
Alice state are combined into one positive block, which may be zero. -/
@[expose] public def ClassicalOnBob {A : Type} [Fintype A] [DecidableEq A]
    (ρ : MState (A × Fin 2)) : Prop := ∃ (u : unitaryGroup (Fin 2) ℂ) (R : Fin 2 → Matrix A A ℂ),
      (∀ i, (R i).PosSemidef) ∧ ρ.m = ∑ i, R i ⊗ₖ vecMulVec (u.val.col i) (star (u.val.col i))

private lemma prod_apply {A : Type} [Fintype A] [DecidableEq A] (Λ : CPTPMap Q Q)
    (R : Q → Matrix A A ℂ) (u : U) (ρ : MState (A × Q)) (eq : ρ.m = ∑ i, R i ⊗ₖ proj u i) :
    ((CPTPMap.prod (CPTPMap.id (dIn := A)) Λ) ρ).m = ∑ i, R i ⊗ₖ Λ.map (proj u i) := by
  change (((CPTPMap.id (dIn := A)).map.kron Λ.map) ρ.m) = _
  rw [eq, map_sum]; apply Finset.sum_congr rfl; intro i _
  exact MatrixMap.kron_map_of_kron_state _ _ _ _
private lemma preserves_of_pair {A : Type} [Fintype A] [DecidableEq A] (Λ : CPTPMap Q Q)
    (pairs : ∀ u : U, Commute (Λ.map (proj u 0)) (Λ.map (proj u 1)))
    (ρ : MState (A × Q)) (hc : ClassicalOnBob ρ) :
    ClassicalOnBob (((CPTPMap.id (dIn := A)).prod Λ) ρ) := by
  obtain ⟨u, R, hR, eq⟩ := hc; let X (i) := Λ.map (proj u i)
  have ps (i) : (X i).PosSemidef := (Λ (MState.pure (ket u i))).psd
  let v := sharedEigenvectorUnitary (ps 0).1 (ps 1).1 (pairs u)
  have hd (i : Q) : (coord v (X i)).IsDiag := by
    fin_cases i
    · exact SharedEigenbasis.star_shared_mul_A_mul_IsDiag (ps 0).1 (ps 1).1 (pairs u)
    · exact SharedEigenbasis.star_shared_mul_B_mul_IsDiag (ps 0).1 (ps 1).1 (pairs u)
  -- Regroup the positive Alice blocks with the diagonal probabilities of Bob’s outputs.
  let a i k := ((coord v (X i)) k k).re
  have p i := (ps i).conjTranspose_mul_mul_same v.val
  have nn i k : 0 ≤ a i k := (Complex.nonneg_iff.mp ((p i).diag_nonneg (i := k))).1
  have part i : X i = ∑ k, (a i k : ℂ) • proj v k := by
    rw [← expand]
    refine (hd i).diagonal_diag.symm.trans (congrArg diagonal ?_)
    exact funext fun k ↦ ((p i).1.coe_re_apply_self k).symm
  have pp i k : ((a i k : ℂ) • R i).PosSemidef :=
    (hR i).smul (show (0 : ℂ) ≤ (a i k : ℂ) by exact_mod_cast nn i k)
  refine ⟨v, fun k ↦ ∑ i, (a i k : ℂ) • R i, fun k ↦ by
    change (∑ i : Fin 2, (a i k : ℂ) • R i).PosSemidef
    rw [Fin.sum_univ_two]; exact (pp 0 k).add (pp 1 k), ?_⟩
  rw [prod_apply Λ R u ρ eq]; change (∑ i, R i ⊗ₖ X i) = _
  simp_rw [part]; ext x y
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, Finset.mul_sum,
    Finset.sum_mul, smul_eq_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _; ring


/-- **Two-flag qubit input.** Alice holds an equally weighted classical bit; on label $i$,
Bob holds column $i$ of the unitary basis matrix. Both local pairs are orthonormal.

Source: X. Hu, H. Fan, D. L. Zhou and W.-M. Liu, Phys. Rev. A 85 (2012), 032102,
[DOI](https://doi.org/10.1103/PhysRevA.85.032102), read in
[arXiv:1112.3141v2, (5)–(8), p. 2](https://arxiv.org/pdf/1112.3141v2#page=2).
This specializes the linearly independent Alice states to orthogonal flags. -/
@[expose] public def flaggedInput (u : unitaryGroup (Fin 2) ℂ) : MState (Fin 2 × Fin 2) :=
  mix (toMEnsemble (⟨fun i ↦ (Ket.basis i).prod
    (⟨u.val.col i, Matrix.unitaryGroup_row_norm u i⟩ : Ket (Fin 2)),
    ProbDistribution.uniform⟩ : PEnsemble (Fin 2 × Fin 2) (Fin 2)))
/-- The subnormalized Alice block at a flag. -/
private abbrev flag (i : Q) := (1 / 2 : ℝ) • (MState.pure (Ket.basis i)).m
private lemma flag_ps (i : Q) : (flag i).PosSemidef :=
  (MState.pure (Ket.basis i)).psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
private lemma flag_formula (u : U) : (flaggedInput u).m = ∑ i, flag i ⊗ₖ proj u i := by
  rw [flaggedInput, mix_of]; apply Finset.sum_congr rfl; intro i _
  change (ProbDistribution.uniform i : ℝ) • (MState.pure ((Ket.basis i).prod (ket u i))).m = _
  rw [MState.pure_prod_pure]
  change _ • ((MState.pure (Ket.basis i)).m ⊗ₖ (MState.pure (ket u i)).m) = _
  rw [proj_pure, flag, smul_kronecker]; congr 1
private lemma flag_slice (X : Q → O) (j : Q) :
    (∑ i, flag i ⊗ₖ X i).submatrix (fun k ↦ (j, k)) (fun k ↦ (j, k)) = (1 / 2 : ℂ) • X j := by
  ext i k; fin_cases j <;>
    norm_num [Fin.sum_univ_two, submatrix_apply, kroneckerMap_apply, flag,
      MState.pure_apply, Ket.basis, Ket.apply, Complex.real_smul]
private lemma read_flag (Λ : CPTPMap Q Q) (u : U)
    (out : ClassicalOnBob (((CPTPMap.id (dIn := Q)).prod Λ) (flaggedInput u))) :
    Commute (Λ.map (proj u 0)) (Λ.map (proj u 1)) := by
  obtain ⟨v, A, _, de⟩ := out
  rw [prod_apply Λ flag u _ (flag_formula u)] at de
  -- Reading a diagonal Alice block isolates one output with probability one half.
  have diag (j : Q) : (coord v (Λ.map (proj u j))).IsDiag := by
    have h := congrArg (fun M : Matrix (Q × Q) (Q × Q) ℂ ↦
      M.submatrix (fun k ↦ (j, k)) (fun k ↦ (j, k))) de
    rw [flag_slice] at h
    have b : (1 / 2 : ℂ) • Λ.map (proj u j) = ∑ k, A k j j • proj v k := by
      rw [h]; ext i l; simp [Matrix.sum_apply, submatrix_apply, kroneckerMap_apply, smul_eq_mul]
    rw [← expand, map_smul] at b
    intro i k ne
    have z := congrFun₂ b i k
    rw [Matrix.smul_apply, smul_eq_mul, diagonal_apply_ne _ ne] at z
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  exact diag_comm v _ _ (diag 0) (diag 1)

private lemma image_sum (Λ : CPTPMap Q Q) (u : U) :
    Λ.map (proj u 0) + Λ.map (proj u 1) = Λ.map 1 := by
  rw [← map_add, ← Fin.sum_univ_two, proj_sum]
private lemma from_unital (Λ : CPTPMap Q Q) (h : MatrixMap.Unital Λ.map) (u : U) :
    Commute (Λ.map (proj u 0)) (Λ.map (proj u 1)) := by
  have eq : Λ.map (proj u 1) = 1 - Λ.map (proj u 0) := by rw [← h, ← image_sum Λ u]; abel
  rw [eq]; exact (Commute.one_right _).sub_right (Commute.refl _)
private lemma from_fixed (Λ : CPTPMap Q Q) (v : U)
    (h : ∀ σ : MState Q, (coord v (Λ σ).m).IsDiag) (u : U) :
    Commute (Λ.map (proj u 0)) (Λ.map (proj u 1)) :=
  diag_comm v _ _ (h (MState.pure (ket u 0))) (h (MState.pure (ket u 1)))
private lemma classify (Λ : CPTPMap Q Q)
    (pairs : ∀ u : U, Commute (Λ.map (proj u 0)) (Λ.map (proj u 1))) :
    MatrixMap.Unital Λ.map ∨ ∃ v : U, ∀ σ : MState Q, (coord v (Λ σ).m).IsDiag := by
  classical
  let S := Λ.map (1 : O)
  have herm : S.IsHermitian := (Λ.pos (show (1 : O).PosSemidef from PosSemidef.one)).1
  -- Each pair sums to S, so commuting with the partner is commuting with S.
  have comm (u : U) (i : Q) : Commute S (Λ.map (proj u i)) := by
    change Commute (Λ.map 1) _; rw [← image_sum Λ u]; fin_cases i
    · exact (Commute.refl _).add_left (pairs u).symm
    · exact (pairs u).add_left (Commute.refl _)
  by_cases z : herm.eigenvalues 0 = herm.eigenvalues 1
  · left; have eq := equal_eigs S herm z
    have tr := Λ.TP (1 : O); change S.trace = (1 : O).trace at tr
    rw [eq, trace_smul, trace_one] at tr
    have scalar : (herm.eigenvalues 0 : ℂ) = 1 := by
      norm_num [Fintype.card_fin, smul_eq_mul] at tr ⊢; exact tr
    change S = 1; rw [eq, scalar, one_smul]
  · right; refine ⟨herm.eigenvectorUnitary, fun σ ↦ common S herm z _ ?_⟩
    let u := σ.Hermitian.eigenvectorUnitary
    have dec : σ.m = ∑ i, (σ.Hermitian.eigenvalues i : ℂ) • proj u i := by
      rw [← expand, coord, Unitary.conjStarAlgAut_symm]
      exact σ.Hermitian.conjStarAlgAut_star_eigenvectorUnitary
    change Commute S (Λ.map σ.m); rw [dec, map_sum, Fin.sum_univ_two, map_smul, map_smul]
    exact ((comm u 0).smul_right _).add_right ((comm u 1).smul_right _)

/-- **Qubit channels preserving classicality on Bob.** A local channel preserves every
state classical on Bob, for every finite Alice, if and only if it is unital or all its
output states are diagonal in one fixed orthonormal basis. The second condition is not
merely that each output has some eigenbasis.

Source: X. Hu, H. Fan, D. L. Zhou and W.-M. Liu, *Necessary and sufficient conditions for
local creation of quantum correlation*, Phys. Rev. A 85 (2012), 032102,
[DOI](https://doi.org/10.1103/PhysRevA.85.032102), read in
[arXiv:1112.3141v2, (1), p. 1](https://arxiv.org/pdf/1112.3141v2#page=1),
[Thm. 1, (3)–(10) and Cases 1–2, p. 2](https://arxiv.org/pdf/1112.3141v2#page=2).
They identify the qubit conclusion with the result of
A. Streltsov, H. Kampermann and D. Bruß, *Behavior of Quantum Correlations under Local Noise*,
Phys. Rev. Lett. 107, 170502 (2011), DOI 10.1103/PhysRevLett.107.170502 (not read; unverified). -/
public theorem preserves_classical_iff (Λ : CPTPMap (Fin 2) (Fin 2)) :
    (∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (ρ : MState (A × Fin 2)),
      ClassicalOnBob ρ →
      ClassicalOnBob (((CPTPMap.id (dIn := A)).prod Λ) ρ)) ↔
    MatrixMap.Unital Λ.map ∨ ∃ u : unitaryGroup (Fin 2) ℂ,
      ∀ σ : MState (Fin 2), (u.valᴴ * (Λ σ).m * u.val).IsDiag := by
  constructor
  · intro all; apply classify; intro u
    exact read_flag Λ u (all Q _ ⟨u, flag, flag_ps, flag_formula u⟩)
  · rintro (h|⟨v, h⟩) A _ _ _ ρ hc
    · exact preserves_of_pair Λ (from_unital Λ h) ρ hc
    · exact preserves_of_pair Λ (from_fixed Λ v h) ρ hc

/-- **A two-flag witness.** If a local qubit channel is neither unital nor diagonal-output
in a fixed basis, some equal mixture of two flagged orthogonal kets is classical on Bob
before the channel and not classical on Bob afterwards.

Source: Hu, Fan, Zhou and Liu, Phys. Rev. A 85 (2012), 032102,
[DOI](https://doi.org/10.1103/PhysRevA.85.032102), read in
[arXiv:1112.3141v2, Thm. 1 and (4)–(8), p. 2](https://arxiv.org/pdf/1112.3141v2#page=2).
Here (5) is specialized to two orthogonal Alice flags with weights $1/2,1/2$. -/
public theorem exists_flagged_failure (Λ : CPTPMap (Fin 2) (Fin 2)) (hu : ¬ MatrixMap.Unital Λ.map)
    (hd : ¬ ∃ u : unitaryGroup (Fin 2) ℂ, ∀ σ : MState (Fin 2), (u.valᴴ * (Λ σ).m * u.val).IsDiag) :
    ∃ u : unitaryGroup (Fin 2) ℂ, ClassicalOnBob (flaggedInput u) ∧
      ¬ ClassicalOnBob (((CPTPMap.id (dIn := Fin 2)).prod Λ) (flaggedInput u)) := by
  classical
  by_contra! h; apply hd
  exact (classify Λ
    (fun u ↦ read_flag Λ u (h u ⟨u, flag, flag_ps, flag_formula u⟩))).resolve_left hu

end PhyslibExt.QuantumInfo.ClassicalityPreserving
