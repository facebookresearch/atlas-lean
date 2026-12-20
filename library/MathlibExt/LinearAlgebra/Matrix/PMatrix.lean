/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# P-matrices and P₀-matrices

A real square matrix is a **P-matrix** if every one of its principal minors is positive, and a
**P₀-matrix** if every principal minor is nonnegative. P-matrices are used throughout Gale and
Nikaido's study of global univalence; Soulé's criterion for multistationarity is stated in terms
of P₀-matrices.

## Main definitions

* `Matrix.IsPMatrix`, `Matrix.IsP0Matrix`: every principal minor, indexed by an arbitrary
  injective map from a finite type into the index type, is positive (resp. nonnegative).

## Main results

* `Matrix.IsP0Matrix.add_smul_one_isPMatrix`: a P₀-matrix plus any positive multiple of the
  identity is a (strict) P-matrix, via the expansion of `det (B + μ • 1)` as a sum over `k` of
  `μ ^ (d - k)` times the sum of the `k × k` principal minors of `B`
  (`Matrix.det_add_smul_one_eq_sum_minors`).
* `Matrix.isP0Matrix_of_forall_finset`: a matrix all of whose `Finset`-indexed principal minors
  are nonnegative is a P₀-matrix.

## References

* D. Gale and H. Nikaido, *The Jacobian matrix and global univalence of mappings*,
  Math. Ann. 159 (1965) 81–93, §2.1 (p. 82), §6.1–6.2 (pp. 89–90).
* C. Soulé, *Graphic requirements for multistationarity*, arXiv:q-bio/0403033v1, Theorem 1′
  (§3.1, p. 10), (4) (p. 6), §3.2 (p. 10).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace Matrix

variable {ι : Type}

/-- **P₀-matrix.** A real square matrix $A$ indexed by a type $\iota$ is a P₀-matrix
when every principal minor of $A$ is nonnegative: $\det(A_{f(i)\,f(j)})_{i,j} \ge 0$ for every
finite type $\iota'$ and every injective map $f : \iota' \to \iota$. The empty minor is $1$.

Source: introduced here; C. Soulé, *Graphic requirements for multistationarity*,
arXiv:q-bio/0403033v1, Theorem 1′ (§3.1, p. 10), assumes this of $-J(a)$. -/
def IsP0Matrix (A : Matrix ι ι ℝ) : Prop :=
  ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'] (f : ι' → ι), Function.Injective f →
    0 ≤ (A.submatrix f f).det

/-- **P-matrix.** `A` is a (strict) P-matrix: every principal minor of `A` is positive.

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, §2.1 (p. 82). -/
def IsPMatrix (A : Matrix ι ι ℝ) : Prop :=
  ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'] (f : ι' → ι), Function.Injective f →
    0 < (A.submatrix f f).det

/-- **A P₀-matrix characterized by `Finset`-indexed minors.** A real square matrix $A$ indexed
by a type $\iota$ with decidable equality is a P₀-matrix if every principal minor indexed by a
`Finset` $I \subseteq \iota$ is nonnegative: $\det A_I \ge 0$ for every finite $I \subseteq \iota$.

Source: derived here. -/
theorem isP0Matrix_of_forall_finset [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : ∀ I : Finset ι, 0 ≤ (A.submatrix (fun i : I => (i : ι)) (fun i : I => (i : ι))).det) :
    IsP0Matrix A := by
  classical
  intro ι' _ _ f hf
  set I : Finset ι := Finset.univ.image f with hI_def
  have hmem : ∀ i : ι', f i ∈ I := fun i => by simp [hI_def]
  set g : ι' → ↥I := fun i => ⟨f i, hmem i⟩ with hg_def
  have hg_inj : Function.Injective g := by
    intro i j hij
    exact hf (congrArg Subtype.val hij)
  have hg_surj : Function.Surjective g := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.2
    exact ⟨i, by simp [hg_def, hi]⟩
  set e : ι' ≃ ↥I := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩ with he_def
  have hmat_eq : (A.submatrix f f) =
      (A.submatrix (fun i : I => (i : ι)) (fun i : I => (i : ι))).submatrix e e := by
    ext i j
    simp only [Matrix.submatrix_apply, he_def, Equiv.ofBijective_apply, hg_def]
  rw [hmat_eq, Matrix.det_submatrix_equiv_self]
  exact h I

-- `det (B + μ • 1)` equals `charpoly B` evaluated at `-μ`, up to the sign `(-1) ^ card ι'`.
private theorem det_add_smul_one {ι' : Type} [Fintype ι'] [DecidableEq ι'] (B : Matrix ι' ι' ℝ)
    (μ : ℝ) :
    (B + μ • (1 : Matrix ι' ι' ℝ)).det = (-1) ^ Fintype.card ι' * B.charpoly.eval (-μ) := by
  rw [Matrix.eval_charpoly]
  have hneg : Matrix.scalar ι' (-μ) - B = -(B + μ • (1 : Matrix ι' ι' ℝ)) := by
    ext i j
    simp only [Matrix.scalar_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.neg_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]; ring
  rw [hneg, Matrix.det_neg]
  have hone : (-1:ℝ) ^ Fintype.card ι' * (-1) ^ Fintype.card ι' = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [← mul_assoc, hone, one_mul]

/-- **Principal-minor expansion of $\det(B + \mu I)$.** For a real square matrix $B$ indexed by a
finite type with $d$ elements and every real $\mu$,
$\det(B + \mu I) = \sum_{k=0}^{d} \mu^{d-k} \sum_{|s| = k} \det B_s$, the inner sum over the
$k$-element index sets $s$, with $B_s$ the principal submatrix on $s$.

Source: C. Soulé, arXiv:q-bio/0403033v1, (4) (p. 6), with $D = \mu I$; D. Gale and H. Nikaido,
Math. Ann. 159 (1965) 81–93, (10) (§6.2, p. 90). -/
theorem det_add_smul_one_eq_sum_minors {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (B : Matrix ι' ι' ℝ) (μ : ℝ) :
    (B + μ • (1 : Matrix ι' ι' ℝ)).det =
      ∑ k ∈ Finset.range (Fintype.card ι' + 1),
        μ ^ (Fintype.card ι' - k) *
          ∑ s ∈ (Finset.univ : Finset ι').powersetCard k,
            (B.submatrix (Subtype.val : s → ι') (Subtype.val : s → ι')).det := by
  set d := Fintype.card ι' with hd
  have hdeg : B.charpoly.natDegree = d := B.charpoly_natDegree_eq_dim
  have hsum : B.charpoly.eval (-μ) = ∑ j ∈ Finset.range (d + 1), B.charpoly.coeff j * (-μ) ^ j := by
    apply Polynomial.eval_eq_sum_range'
    omega
  have hcoeff : ∀ j ∈ Finset.range (d + 1), B.charpoly.coeff j =
      (-1) ^ (d - j) * ∑ s ∈ (Finset.univ : Finset ι').powersetCard (d - j),
        (B.submatrix (Subtype.val : s → ι') (Subtype.val : s → ι')).det := by
    intro j hj
    have hjd : j ≤ d := by
      have := Finset.mem_range.mp hj
      omega
    have h := B.charpoly_coeff_eq_sum_minors (d - j) (by omega)
    rwa [show d - (d - j) = j by omega] at h
  rw [det_add_smul_one, hsum, Finset.mul_sum]
  have step1 : ∀ j ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ d * (B.charpoly.coeff j * (-μ) ^ j) =
      μ ^ j * ∑ s ∈ (Finset.univ : Finset ι').powersetCard (d - j),
        (B.submatrix (Subtype.val : s → ι') (Subtype.val : s → ι')).det := by
    intro j hj
    have hjd : j ≤ d := by
      have := Finset.mem_range.mp hj
      omega
    rw [hcoeff j hj]
    set S := ∑ s ∈ (Finset.univ : Finset ι').powersetCard (d - j),
        (B.submatrix (Subtype.val : s → ι') (Subtype.val : s → ι')).det with hS
    have hsign : (-1:ℝ)^d * (-1)^(d-j) * (-1)^j = 1 := by
      rw [← pow_add, ← pow_add]
      have heq : d + (d - j) + j = 2 * d := by omega
      rw [heq, pow_mul]
      norm_num
    have hnegpow : (-μ) ^ j = (-1:ℝ) ^ j * μ ^ j := by
      rw [neg_pow]
    rw [hnegpow]
    linear_combination (S * μ ^ j) * hsign
  rw [Finset.sum_congr rfl step1]
  have hreflect := (Finset.sum_range_reflect
    (fun k => μ ^ k * ∑ s ∈ (Finset.univ : Finset ι').powersetCard (d - k),
      (B.submatrix (Subtype.val : s → ι') (Subtype.val : s → ι')).det) (d + 1))
  simp only [Nat.add_sub_cancel] at hreflect
  rw [← hreflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by
    have := Finset.mem_range.mp hj
    omega
  have hcard : d - (d - j) = j := by omega
  rw [hcard]

/-- **A P₀-matrix plus a positive multiple of the identity is a P-matrix.** If every principal
minor of the real square matrix $A$ is nonnegative, then every principal minor of
$A + \varepsilon I$ is positive, for every $\varepsilon > 0$.

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, §6.2, (10) (p. 90); C. Soulé,
arXiv:q-bio/0403033v1, §3.2 (p. 10). -/
theorem IsP0Matrix.add_smul_one_isPMatrix {A : Matrix ι ι ℝ} [DecidableEq ι] (hA : IsP0Matrix A)
    {ε : ℝ} (hε : 0 < ε) : IsPMatrix (A + ε • (1 : Matrix ι ι ℝ)) := by
  classical
  intro ι' _ _ f hf
  have hsub : (A + ε • (1 : Matrix ι ι ℝ)).submatrix f f =
      A.submatrix f f + ε • (1 : Matrix ι' ι' ℝ) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h, hf.ne h]
  rw [hsub, det_add_smul_one_eq_sum_minors (A.submatrix f f) ε]
  have hminor : ∀ (s : Finset ι'),
      0 ≤ ((A.submatrix f f).submatrix (Subtype.val : s → ι') (Subtype.val : s → ι')).det := by
    intro s
    rw [Matrix.submatrix_submatrix]
    exact hA ↥s (f ∘ Subtype.val) (hf.comp Subtype.val_injective)
  have hpos0 : 0 < ε ^ Fintype.card ι' *
      ∑ s ∈ (Finset.univ : Finset ι').powersetCard 0,
        ((A.submatrix f f).submatrix (Subtype.val : s → ι') (Subtype.val : s → ι')).det := by
    have hcard0 : (Finset.univ : Finset ι').powersetCard 0 = {∅} :=
      Finset.powersetCard_zero Finset.univ
    rw [hcard0]
    simp only [Finset.sum_singleton]
    have hdet1 : ((A.submatrix f f).submatrix (Subtype.val : (∅ : Finset ι') → ι')
        (Subtype.val : (∅ : Finset ι') → ι')).det = 1 := Matrix.det_isEmpty
    rw [hdet1, mul_one]
    exact pow_pos hε _
  have h0mem : (0 : ℕ) ∈ Finset.range (Fintype.card ι' + 1) := by
    simp
  calc (0:ℝ) < ε ^ (Fintype.card ι' - 0) *
      ∑ s ∈ (Finset.univ : Finset ι').powersetCard 0,
        ((A.submatrix f f).submatrix (Subtype.val : s → ι') (Subtype.val : s → ι')).det := by
        rwa [Nat.sub_zero]
    _ ≤ ∑ k ∈ Finset.range (Fintype.card ι' + 1),
        ε ^ (Fintype.card ι' - k) *
          ∑ s ∈ (Finset.univ : Finset ι').powersetCard k,
            ((A.submatrix f f).submatrix (Subtype.val : s → ι') (Subtype.val : s → ι')).det := by
        apply Finset.single_le_sum (f := fun k => ε ^ (Fintype.card ι' - k) *
          ∑ s ∈ (Finset.univ : Finset ι').powersetCard k,
            ((A.submatrix f f).submatrix (Subtype.val : s → ι') (Subtype.val : s → ι')).det)
        · intro k _
          exact mul_nonneg (le_of_lt (pow_pos hε _)) (Finset.sum_nonneg fun s _ => hminor s)
        · exact h0mem

end Matrix
