/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Quantum.BlockEncoding
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Matrix.Block

/-! # PREPARE and SELECT for a linear combination of unitaries -/

public section

open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator

namespace MathlibExt.Quantum.LCU

open BlockEncoding

-- A `b`-qubit ancilla register in its computational basis, with reference index zero.
abbrev Register (b : ℕ) := Fin (2 ^ b)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m b : ℕ}

/-- A linear combination of unitaries has a positive number of terms, a positive real coefficient
for each term, and a unitary on the same finite complex register for each term.

Source: [D. Berry et al., *Simulating Hamiltonian dynamics with a truncated Taylor series*
(eq. (6), arXiv version p. 2)][berry2015taylor]. -/
structure Decomposition (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) where
  /-- The number of terms is positive. -/
  size_pos : 0 < m
  /-- The real coefficient of each term. -/
  weight : Fin m → ℝ
  /-- Every coefficient is strictly positive. -/
  weight_pos (j : Fin m) : 0 < weight j
  /-- The system unitary in each summand. -/
  term : Fin m → Matrix.unitaryGroup ι ℂ

namespace Decomposition

variable (D : Decomposition ι m)

/-- For a finite family with positive real coefficients $\alpha_j$, the LCU normalization
is $\sum_j \alpha_j$.

Source: [D. Berry et al., *Simulating Hamiltonian dynamics with a truncated Taylor series*
(the normalization following eq. (8), arXiv version p. 2)][berry2015taylor]. -/
noncomputable def scale : ℝ := ∑ j, D.weight j

-- There is at least one positively weighted term.
theorem scale_pos : 0 < D.scale := by
  let : Nonempty (Fin m) := ⟨⟨0, D.size_pos⟩⟩
  exact Finset.sum_pos (fun j _ ↦ D.weight_pos j) Finset.univ_nonempty

/-- For unitary matrices $U_j$ on a common register and positive real weights $\alpha_j$, the
target of the linear combination is $\sum_j \alpha_j U_j$.

Source: [D. Berry et al., *Simulating Hamiltonian dynamics with a truncated Taylor series*
(eq. (6), arXiv version p. 2)][berry2015taylor]. -/
noncomputable def target : Matrix ι ι ℂ := ∑ j, (D.weight j : ℂ) • (D.term j).val

-- `Nat.clog 2 m` is the least qubit count that fits the term indices.
theorem fits_register_iff (m b : ℕ) : m ≤ 2 ^ b ↔ Nat.clog 2 m ≤ b :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).symm

/-- The prepared state's amplitude at ancilla index `a` is $\sqrt{\alpha_a/\sum_j\alpha_j}$
when `a` indexes one of the positive weights, and zero otherwise.

Source: [D. Berry et al., *Simulating Hamiltonian dynamics with a truncated Taylor series*
(eq. (8), arXiv version p. 2)][berry2015taylor]. -/
noncomputable def amplitude (a : Register b) : ℂ :=
  if h : a.val < m then ↑(Real.sqrt (D.weight ⟨a.val, h⟩ / D.scale)) else 0

/-- **PREPARE oracle.** A unitary `P` on a `b`-qubit ancilla, with room for all terms, is a
PREPARE oracle if its zero column has amplitude $\sqrt{\alpha_j/\sum_k\alpha_k}$ on the term
indices and zero on every padding index. The other columns are not specified.

Source: [D. Berry et al., *Simulating Hamiltonian dynamics with a truncated Taylor series*
(eq. (8), arXiv version p. 2)][berry2015taylor] and [A. Childs and N. Wiebe,
*Hamiltonian simulation using linear combinations of unitary operations*
(§II, Lemma 2, eqs. (2)–(3), the two-term case)][childs2012lcu]. -/
def IsPrepare (P : Matrix.unitaryGroup (Register b) ℂ) : Prop :=
  m ≤ 2 ^ b ∧ ∀ a : Register b, P.val a 0 = D.amplitude a

-- Extend the active terms to the entire ancilla basis using the identity on padding.
def paddedTerm (a : Register b) : Matrix.unitaryGroup ι ℂ :=
  if h : a.val < m then D.term ⟨a.val, h⟩ else 1

/-- **SELECT oracle.** The register has room for all terms, `m ≤ 2 ^ b`, and for every term index
`j` this unitary preserves the ancilla basis index `j` and applies `D.term j` on the system. The
condition specifies all columns with active ancilla, without prescribing the action on unused
ancilla indices.

Source: [D. Berry et al., *Simulating Hamiltonian dynamics with a truncated Taylor series*
(eq. (7), arXiv version p. 2)][berry2015taylor]. -/
def IsSelect (S : Matrix.unitaryGroup (Register b × ι) ℂ) : Prop :=
  ∃ h : m ≤ 2 ^ b, ∀ (j : Fin m) (a : Register b) (u v : ι),
    S.val (a, u) (Fin.castLE h j, v) = if a = Fin.castLE h j then (D.term j).val u v else 0

/-- For a family of system unitaries $U_j$, the canonical selector matrix is block diagonal
in the ancilla index. Its block at a term index `j` is $U_j$; at every unused index it is
the identity on the system register.

Source: [A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and
beyond* (the formula for the selector in Lemma 52, arXiv v1 p. 46)][gilyen2019qsvt]. -/
def select : Matrix (Register b × ι) (Register b × ι) ℂ :=
  (Matrix.blockDiagonal fun a : Register b ↦ (D.paddedTerm a).val).submatrix
    (Equiv.prodComm (Register b) ι) (Equiv.prodComm (Register b) ι)

-- The block-diagonal expression uses ancilla-first indexing, as in `ancillaBlock`.
theorem select_apply (a c : Register b) (u v : ι) :
    D.select (a, u) (c, v) = if a = c then (D.paddedTerm a).val u v else 0 := by
  unfold select
  exact Matrix.blockDiagonal_apply' (fun r : Register b ↦ (D.paddedTerm r).val) u a v c

-- Each system block is unitary, including the identity on padding.
theorem select_mem_unitaryGroup : D.select (b := b) ∈ Matrix.unitaryGroup (Register b × ι) ℂ := by
  unfold select
  apply Matrix.submatrix_equiv_mem_unitary.mpr
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  have h (a : Register b) : ((D.paddedTerm a).val)ᴴ * (D.paddedTerm a).val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (D.paddedTerm a).prop
  simp_rw [h]
  exact Matrix.blockDiagonal_one

-- The canonical selector is a SELECT oracle whenever all the terms fit into the register.
theorem isSelect_select (h : m ≤ 2 ^ b) :
    D.IsSelect ⟨D.select (b := b), D.select_mem_unitaryGroup⟩ := by
  refine ⟨h, fun j a u v ↦ ?_⟩
  change D.select (a, u) (Fin.castLE h j, v) = _
  rw [select_apply]
  split_ifs with ha
  · subst a
    simp only [paddedTerm, Fin.val_castLE, dite_eq_left j.isLt, Fin.eta]
  · rfl

private def lift (P : Matrix (Register b) (Register b) ℂ) :
    Matrix (Register b × ι) (Register b × ι) ℂ := P ⊗ₖ (1 : Matrix ι ι ℂ)

omit [Fintype ι] in
private theorem lift_apply (P : Matrix (Register b) (Register b) ℂ)
    (a c : Register b) (i j : ι) : lift P (a, i) (c, j) = if i = j then P a c else 0 := by
  rw [lift, Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]

private theorem lift_unitary (P : Matrix.unitaryGroup (Register b) ℂ) :
    (lift P.val : Matrix (Register b × ι) (Register b × ι) ℂ) ∈
      Matrix.unitaryGroup (Register b × ι) ℂ := by
  have hP : P.valᴴ * P.val = 1 := Matrix.mem_unitaryGroup_iff'.mp P.prop
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose, lift, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, hP, Matrix.conjTranspose_one, one_mul, Matrix.one_kronecker_one]

/-- The two-sided selector circuit applies `P_R` on the ancilla, then the canonical selector
`select`, which acts as the identity on padding, on both registers, then the adjoint of `P_L` on
the ancilla. The system register is unchanged by the outer factors.

Source: [D. Berry et al., *Simulating Hamiltonian dynamics with a truncated Taylor series*
(eq. (9), arXiv version p. 2, with the same preparation on both sides)][berry2015taylor]. -/
def preparedSelect (P_L P_R : Matrix.unitaryGroup (Register b) ℂ) :
    Matrix (Register b × ι) (Register b × ι) ℂ :=
  (lift P_L.val)ᴴ * D.select * lift P_R.val

private theorem adjoint_mul_select_apply (P : Matrix.unitaryGroup (Register b) ℂ)
    (a c : Register b) (i j : ι) :
    ((lift (ι := ι) P.val)ᴴ * D.select (b := b)) (a, i) (c, j) =
      star (P.val c a) * (D.paddedTerm c).val i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ r : Register b, if r = c then star (P.val c a) * (D.paddedTerm c).val i j else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r = c
      · subst r
        simp only [Matrix.conjTranspose_apply, lift_apply, select_apply, ite_true,
          apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, Fintype.sum_ite_eq']
      · simp [select_apply, hr]
    _ = _ := by simp

-- Compressing to the zero ancilla picks the left and right zero-column amplitudes.
theorem ancillaBlock_preparedSelect_apply (P_L P_R : Matrix.unitaryGroup (Register b) ℂ)
    (i j : ι) : ancillaBlock (0 : Register b) (D.preparedSelect P_L P_R) i j =
    ∑ a : Register b, star (P_L.val a 0) * (D.paddedTerm a).val i j * P_R.val a 0 := by
  change ((lift (ι := ι) P_L.val)ᴴ * D.select (b := b) * lift (ι := ι) P_R.val) (0, i) (0, j) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [adjoint_mul_select_apply, lift_apply, mul_ite, mul_zero, Fintype.sum_ite_eq']

private theorem sum_active (h : m ≤ 2 ^ b) (f : Register b → ℂ)
    (hz : ∀ a, m ≤ a.val → f a = 0) :
    (∑ a, f a) = ∑ j : Fin m, f (Fin.castLE h j) := by
  calc
    (∑ a, f a) = ∑ a ∈ Finset.univ.image (Fin.castLE h), f a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      apply hz a
      apply Nat.le_of_not_gt
      intro hlt
      exact ha (Finset.mem_image.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    _ = _ := Finset.sum_image (Fin.castLEEmb h).injective.injOn

private theorem active_coefficient (P : Matrix.unitaryGroup (Register b) ℂ)
    (hP : D.IsPrepare P) (j : Fin m) (i k : ι) :
    star (P.val (Fin.castLE hP.1 j) 0) * (D.paddedTerm (Fin.castLE hP.1 j)).val i k *
        P.val (Fin.castLE hP.1 j) 0 =
      (↑(D.weight j / D.scale) : ℂ) * (D.term j).val i k := by
  rw [hP.2]
  simp only [amplitude, paddedTerm, Fin.val_castLE, dite_eq_left j.isLt, Fin.eta,
    Complex.star_def, Complex.conj_ofReal]
  rw [mul_comm _ (↑(Real.sqrt (D.weight j / D.scale)) : ℂ), ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (D.weight_pos j).le D.scale_pos.le)]

-- Exact PREPARE and canonical SELECT block-encode the weighted sum with normalization `scale`.
theorem isBlockEncoding_preparedSelect (P : Matrix.unitaryGroup (Register b) ℂ)
    (hP : D.IsPrepare P) : IsBlockEncoding D.target D.scale 0 (0 : Register b)
      (D.preparedSelect P P) := by
  have hu : D.preparedSelect P P ∈ Matrix.unitaryGroup (Register b × ι) ℂ :=
    (Matrix.unitaryGroup _ _).mul_mem
      ((Matrix.unitaryGroup _ _).mul_mem (Unitary.star_mem (lift_unitary P))
        D.select_mem_unitaryGroup) (lift_unitary P)
  have hscale : (D.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.scale_pos.ne'
  have hblock : (D.scale : ℂ) • ancillaBlock (0 : Register b) (D.preparedSelect P P) =
      D.target := by
    ext i k
    simp only [Matrix.smul_apply, smul_eq_mul, ancillaBlock_preparedSelect_apply, target,
      Matrix.sum_apply, Finset.mul_sum]
    rw [sum_active hP.1 _]
    · apply Finset.sum_congr rfl
      intro j _
      rw [D.active_coefficient P hP, Complex.ofReal_div, ← mul_assoc,
        mul_div_cancel₀ _ hscale]
    · intro a ha
      rw [hP.2 a]
      simp [amplitude, Nat.not_lt.mpr ha]
  exact ⟨hu, by rw [hblock, sub_self, norm_zero], D.scale_pos.le, le_rfl⟩

end Decomposition

/-- **State-preparation pair.** For `m` complex coefficients $y_j$ and two `b`-qubit unitaries
`P_L` and `P_R`, this condition holds when the term indices fit (`m ≤ 2^b`), the sum of the
coefficient norms is at most `β`, the sum of the errors $|\beta\,\overline c_j d_j-y_j|$ on the
term indices is at most `ε`, and $\overline c_j d_j=0$ on the unused indices. Here $c$ and $d$
are the zero columns of `P_L` and `P_R`, respectively.

Source: [A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and
beyond* (Definition 51, arXiv v1 p. 46)][gilyen2019qsvt]. -/
def IsStatePreparationPair (y : Fin m → ℂ) (β ε : ℝ)
    (P_L P_R : Matrix.unitaryGroup (Register b) ℂ) : Prop :=
  ∃ h : m ≤ 2 ^ b,
    (∑ j, ‖y j‖) ≤ β ∧
    (∑ j, ‖(β : ℂ) * (star (P_L.val (Fin.castLE h j) 0) * P_R.val (Fin.castLE h j) 0) - y j‖)
      ≤ ε ∧
    (∀ a : Register b, m ≤ a.val → star (P_L.val a 0) * P_R.val a 0 = 0)

end MathlibExt.Quantum.LCU
