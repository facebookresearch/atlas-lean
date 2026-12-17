/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Frobenius-best Kronecker product that is poor in spectral norm

Taking complementary diagonal projections gives a target with two orthogonal product terms.
A completed-square identity characterizes all Frobenius minimizers as matrices, without
assuming that the competing factors are diagonal. The spectral norm sees the two diagonal
blocks separately.
-/

open Matrix Finset
open scoped Kronecker Matrix.Norms.Frobenius

namespace Matrix.KroneckerApproximation

private abbrev Ixd (d : ℕ) := Fin (d+1)
private abbrev Sm (d : ℕ) := Matrix (Ixd d) (Ixd d) ℝ
private abbrev Big (d : ℕ) := Matrix (Ixd d × Ixd d) (Ixd d × Ixd d) ℝ
private noncomputable def E (d : ℕ) : Sm d := diagonal (fun i ↦ if i = 0 then 1 else 0)
private noncomputable def P (d : ℕ) : Sm d := 1 - E d
private noncomputable def lead (d : ℕ) : Big d := (2 / (d:ℝ)) • (P d ⊗ₖ P d)
private noncomputable def target (d : ℕ) : Big d := (E d ⊗ₖ E d) + lead d
private noncomputable def br {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j
private noncomputable def spectral {t : Type*} [Fintype t] [DecidableEq t] (A : Matrix t t ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

section

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

private lemma br_add_left (A B C : Matrix m n ℝ) : br (A + B) C = br A C + br B C := by
  simp only [br, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma br_add_right (A B C : Matrix m n ℝ) : br A (B + C) = br A B + br A C := by
  simp only [br, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma br_sub_left (A B C : Matrix m n ℝ) : br (A - B) C = br A C - br B C := by
  simp only [br, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma br_sub_right (A B C : Matrix m n ℝ) : br A (B - C) = br A B - br A C := by
  simp only [br, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma br_comm (A B : Matrix m n ℝ) : br A B = br B A := by
  simp [br, mul_comm]

private lemma br_smul_left (r : ℝ) (A B : Matrix m n ℝ) : br (r • A) B = r * br A B := by
  simp only [br, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma br_smul_right (r : ℝ) (A B : Matrix m n ℝ) : br A (r • B) = r * br A B := by
  rw [br_comm, br_smul_left, br_comm B A]

private lemma br_self (A : Matrix m n ℝ) : br A A = ‖A‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [br, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← sq]
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Real.rpow_nonneg (norm_nonneg (A i j)) _

private lemma br_kronecker (A : Matrix m n ℝ) (B : Matrix p q ℝ) (C : Matrix m n ℝ)
    (D : Matrix p q ℝ) : br (A ⊗ₖ B) (C ⊗ₖ D) = br A C * br B D := by
  have h (i : m) (k : p) (j : n) (l : q) :
      A i j * B k l * (C i j * D k l) = A i j * C i j * (B k l * D k l) :=
    mul_mul_mul_comm ..
  simp only [br, Fintype.sum_prod_type, kronecker_apply, Finset.sum_mul_sum, h]

private lemma br_E_left (d : ℕ) (A : Sm d) : br (E d) A = A 0 0 := by
  simp [br, E, diagonal_apply, ite_mul]

private lemma br_E_E (d : ℕ) : br (E d) (E d) = 1 := by
  rw [br_E_left]
  simp [E]

private lemma br_E_P (d : ℕ) : br (E d) (P d) = 0 := by
  rw [br_E_left]
  simp [P, E, Matrix.sub_apply]

private lemma br_P_E (d : ℕ) : br (P d) (E d) = 0 := by
  rw [br_comm, br_E_P]

private lemma br_P_P (d : ℕ) : br (P d) (P d) = (d : ℝ) := by
  calc
    br (P d) (P d) = br (P d) 1 - br (P d) (E d) := br_sub_right ..
    _ = br (1 : Sm d) 1 - br (E d) 1 := by rw [br_P_E, sub_zero, P, br_sub_left]
    _ = (d : ℝ) := by
      rw [br_E_left]
      simp [br, Matrix.one_apply, Ixd]

end

section

private lemma P_diag (d : ℕ) : P d = diagonal (fun i : Fin (d+1) ↦ if i = 0 then 0 else 1) := by
  ext i j
  by_cases hij : i = j
  · subst j; by_cases hi : i = 0 <;> simp [P, E, hi]
  · simp [P, E, hij]

private lemma proj_ranks (d : ℕ) : (E d).rank = 1 ∧ (P d).rank = d := by
  rw [E, P_diag, rank_diagonal, rank_diagonal]
  constructor
  · rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
    simp
  · rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
    simp

private lemma lead_is_product (d : ℕ) : ((2 / (d : ℝ)) • P d) ⊗ₖ P d = lead d := by
  ext ⟨i, k⟩ ⟨j, l⟩
  change ((2 / (d : ℝ)) * P d i j) * P d k l = (2 / (d : ℝ)) * (P d i j * P d k l)
  exact mul_assoc _ _ _

end

section

variable {d : ℕ}

/- The two orthogonal summands of the target have squared norms one and four. -/
private theorem frob_target_sq (hd : 0 < d) : ‖target d‖ ^ 2 = 5 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← br_self]
  simp only [target, lead, br_add_left, br_add_right, br_smul_left, br_smul_right,
    br_kronecker, br_E_E, br_E_P, br_P_E, br_P_P]
  field_simp [hd']
  ring

/- Subtracting the leading product leaves a spike of Frobenius norm one. -/
private theorem frob_target_sub_lead (d : ℕ) : ‖target d - lead d‖ = 1 := by
  rw [target, add_sub_cancel_right]
  have h : ‖E d ⊗ₖ E d‖ ^ 2 = 1 := by rw [← br_self, br_kronecker, br_E_E, one_mul]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using congrArg Real.sqrt h

/- Expansion of the squared error, without dividing by the norm of either factor. -/
private theorem frob_error_expansion (hd : 0 < d) (A B : Sm d) :
    ‖target d - (A ⊗ₖ B)‖ ^ 2 = 5 + br A A * br B B -
      2 * (br (E d) A * br (E d) B + 2 / (d : ℝ) * br (P d) A * br (P d) B) := by
  have hnorm : br (target d) (target d) = 5 := by rw [br_self, frob_target_sq hd]
  rw [← br_self, br_sub_left, br_sub_right, br_sub_right, hnorm,
    br_comm (A ⊗ₖ B) (target d)]
  simp only [target, lead, br_add_left, br_smul_left, br_kronecker]
  ring

/- Completing the square splits the excess squared error into three nonnegative terms. -/
private theorem frob_defect (hd : 0 < d) (A B : Sm d) :
    let bb := br B B
    let u := br (E d) B
    let v := br (P d) B
    let z := u • E d + ((2 / (d : ℝ)) * v) • P d
    let res := B - u • E d - (v / (d : ℝ)) • P d
    bb * (‖target d - (A ⊗ₖ B)‖ ^ 2 - 1) =
      br (bb • A - z) (bb • A - z) + 3 * u ^ 2 + 4 * br res res := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  dsimp only
  rw [frob_error_expansion hd]
  simp only [br_sub_left, br_sub_right, br_add_left, br_add_right, br_smul_left,
    br_smul_right, br_E_E, br_E_P, br_P_E, br_P_P, br_comm A (E d), br_comm A (P d),
    br_comm B (E d), br_comm B (P d)]
  field_simp [hd']
  ring

end

section

/- The completed-square identity bounds the error from below, with equality precisely
at the leading Kronecker product. The individual factors need not be unique. -/
private theorem frobenius_rigidity {d : ℕ} (hd : 0 < d) (A B : Sm d) :
    1 ≤ ‖target d - (A ⊗ₖ B)‖ ∧ (‖target d - (A ⊗ₖ B)‖ = 1 ↔ A ⊗ₖ B = lead d) := by
  have backwards (h : A ⊗ₖ B = lead d) : ‖target d - (A ⊗ₖ B)‖ = 1 := by
    rw [h, frob_target_sub_lead]
  by_cases hB : B = 0
  · have hgt : 1 < ‖target d - (A ⊗ₖ B)‖ := by
      rw [hB, kronecker_zero, sub_zero, ← one_lt_sq_iff₀ (norm_nonneg _), frob_target_sq hd]
      norm_num
    exact ⟨hgt.le, fun h => (hgt.ne' h).elim, backwards⟩
  let bb := br B B
  let u := br (E d) B
  let v := br (P d) B
  let z := u • E d + ((2 / (d : ℝ)) * v) • P d
  let res := B - u • E d - (v / (d : ℝ)) • P d
  have hbb : 0 < bb := by
    change 0 < br B B
    rw [br_self]
    exact pow_pos (norm_pos_iff.mpr hB) 2
  have hdef := frob_defect hd A B
  change bb * (‖target d - (A ⊗ₖ B)‖ ^ 2 - 1) =
    br (bb • A - z) (bb • A - z) + 3 * u ^ 2 + 4 * br res res at hdef
  simp only [br_self] at hdef
  have hApos := sq_nonneg ‖bb • A - z‖
  have hupos := sq_nonneg u
  have hrespos := sq_nonneg ‖res‖
  constructor
  · apply (one_le_sq_iff₀ (norm_nonneg _)).mp
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hbb
    rw [hdef]
    linarith only [hApos, hupos, hrespos]
  refine ⟨?_, backwards⟩
  intro heq
  rw [heq] at hdef
  norm_num at hdef
  have hu2 : u ^ 2 = 0 := by linarith only [hdef, hApos, hupos, hrespos]
  have hres2 : ‖res‖ ^ 2 = 0 := by linarith only [hdef, hApos, hupos, hrespos]
  have hA2 : ‖bb • A - z‖ ^ 2 = 0 := by linarith only [hdef, hApos, hupos, hrespos]
  have hu : u = 0 := by simpa using hu2
  have hres : res = 0 := by simpa using hres2
  have hAz : bb • A - z = 0 := by simpa using hA2
  have hBform : B = (v / (d : ℝ)) • P d := sub_eq_zero.mp (by
    simpa only [res, hu, zero_smul, sub_zero] using hres)
  have hAform : bb • A = ((2 / (d : ℝ)) * v) • P d := by
    simpa only [z, hu, zero_smul, zero_add] using sub_eq_zero.mp hAz
  have hbbform : bb = (v / (d : ℝ)) * v := calc
    bb = br ((v / (d : ℝ)) • P d) B := congrArg (br · B) hBform
    _ = (v / (d : ℝ)) * v := br_smul_left ..
  have hscaled : bb • (A ⊗ₖ B) = bb • lead d := calc
    bb • (A ⊗ₖ B) = (bb • A) ⊗ₖ B := (smul_kronecker ..).symm
    _ = (((2 / (d : ℝ)) * v) • P d) ⊗ₖ ((v / (d : ℝ)) • P d) := by rw [hAform, hBform]
    _ = bb • lead d := by
      rw [smul_kronecker, kronecker_smul, lead, smul_smul, smul_smul, hbbform]
      congr 1
      ring
  simpa only [smul_smul, inv_mul_cancel₀ hbb.ne', one_smul] using
    congrArg (fun X : Big d => bb⁻¹ • X) hscaled

end

section

/- The two Kronecker projections occupy disjoint parts of the diagonal, and both
parts are nonempty. The mixed indices contribute only zeros. -/
private lemma spectral_blocks (d : ℕ) (hd : 3 ≤ d) (a b : ℝ) :
    spectral (a • (E d ⊗ₖ E d) + b • (P d ⊗ₖ P d)) = max |a| |b| := by
  let e : Ixd d → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hP : P d = diagonal (fun i ↦ 1 - e i) := diagonal_sub (fun _ ↦ 1) e
  let f : Ixd d × Ixd d → ℝ := fun (i, j) ↦
    if i = 0 then (if j = 0 then a else 0) else (if j = 0 then 0 else b)
  have hdiag : a • (E d ⊗ₖ E d) + b • (P d ⊗ₖ P d) = diagonal f := by
    change a • (diagonal e ⊗ₖ diagonal e) + b • (P d ⊗ₖ P d) = _
    simp only [hP, diagonal_kronecker_diagonal, ← diagonal_smul, diagonal_add]
    apply congrArg diagonal
    funext ⟨i, j⟩
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [e, f, hi, hj]
  rw [hdiag]
  calc
    spectral (diagonal f) = ‖f‖ := l2_opNorm_diagonal f
    _ = max |a| |b| := by
      apply le_antisymm
      · apply (pi_norm_le_iff_of_nonempty f).mpr
        rintro ⟨i, j⟩
        have h0 : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
        by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
          simp [f, hi, hj, Real.norm_eq_abs, h0]
      · let k : Ixd d := ⟨1, by omega⟩
        have hk : k ≠ 0 := by simp [k, Fin.ext_iff]
        exact max_le (by simpa [f, Real.norm_eq_abs] using norm_le_pi_norm f (0, 0))
          (by simpa [f, hk, Real.norm_eq_abs] using norm_le_pi_norm f (k, k))

/- Rescaling the leading term leaves the unit corner unchanged and multiplies the
complementary block by `1 - t`. -/
private theorem spectral_rescale (d : ℕ) (hd : 3 ≤ d) (t : ℝ) :
    spectral (target d - t • lead d) = max 1 (|1 - t| * (2 / (d : ℝ))) := by
  have h : target d - t • lead d =
      (1 : ℝ) • (E d ⊗ₖ E d) + ((1 - t) * (2 / (d : ℝ))) • (P d ⊗ₖ P d) := by
    rw [← smul_smul, ← lead, sub_smul, one_smul, one_smul, target, add_sub_assoc]
  rw [h, spectral_blocks d hd, abs_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (d : ℝ))]

/- Subtracting the corner projection leaves exactly the complementary block. -/
private theorem spectral_alternative (d : ℕ) (hd : 3 ≤ d) :
    spectral (target d - (E d ⊗ₖ E d)) = 2 / (d : ℝ) := by
  have h := spectral_blocks d hd 0 (2 / (d : ℝ))
  simpa [target, lead, abs_of_nonneg (by positivity : 0 ≤ 2 / (d : ℝ)),
    max_eq_right (by positivity : 0 ≤ 2 / (d : ℝ))] using h

end

/-- **The unique Frobenius-best Kronecker product can be poor in spectral norm.**

Take $d\ge3$ and let $E=\operatorname{diag}(1,0,\ldots,0)$ and $P=I-E$ on $\mathbb R^{d+1}$.
Thus $E$ has rank one and $P$ has rank $d$. Put $L=(2/d)P\otimes P$ and $T=E\otimes E+L$.
Among all real Kronecker products $A\otimes B$ with both factors of size $(d+1)\times(d+1)$,
the minimum Frobenius error is one, attained exactly when $A\otimes B=L$. This does not
assert uniqueness of the factors. For every real $t$, the spectral error of $tL$ equals
$\max(1,(2/d)|1-t|)$; the single product $E\otimes E$ instead gives spectral error $2/d<1$.

Source: M. Dressler, A. Uschmajew and V. Chandrasekaran, *Kronecker Product Approximation of
Operators in Spectral Norm via Alternating SDP*, SIAM Journal on Matrix Analysis and Applications
44 (2023), no. 4, 1693–1708, [DOI](https://doi.org/10.1137/22M1509953), read in
[arXiv:2207.03186v2](https://arxiv.org/pdf/2207.03186v2#page=4), Algorithm 1 and Example 2.1,
(2.1)–(2.2), pp. 4–5. The authors credit the rearranged-SVD algorithm to Van Loan and
Pitsianis [VLP93], not consulted here. The example is specialized to equal local dimensions
and leading coefficient two. Product uniqueness and the exact rescaling formula are proved here. -/
public theorem frobenius_spectral_gap (d : ℕ) (hd : 3 ≤ d) :
    let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := diagonal (fun i ↦ if i = 0 then 1 else 0)
    let P := 1 - E
    let L := (2 / (d : ℝ)) • (P ⊗ₖ P)
    let T := E ⊗ₖ E + L
    let op := fun X : Matrix (Fin (d + 1) × Fin (d + 1)) (Fin (d + 1) × Fin (d + 1)) ℝ ↦
      ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖
    E.rank = 1 ∧ P.rank = d ∧ ((2 / (d : ℝ)) • P) ⊗ₖ P = L ∧ ‖T - L‖ = 1 ∧
      (∀ A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
        1 ≤ ‖T - A ⊗ₖ B‖ ∧ (‖T - A ⊗ₖ B‖ = 1 ↔ A ⊗ₖ B = L)) ∧
      (∀ t : ℝ, op (T - t • L) = max 1 (|1 - t| * (2 / (d : ℝ)))) ∧
      op (T - E ⊗ₖ E) = 2 / (d : ℝ) ∧ 2 / (d : ℝ) < 1 := by
  have hpos : 0 < d := by omega
  have hj := proj_ranks d
  refine ⟨hj.1, hj.2, lead_is_product d, frob_target_sub_lead d, ?_, spectral_rescale d hd,
    spectral_alternative d hd, ?_⟩
  · intro A B
    exact frobenius_rigidity hpos A B
  · have hreal : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
    exact (div_lt_one (by linarith : 0 < (d : ℝ))).mpr hreal

end Matrix.KroneckerApproximation
