/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Unitary intertwiners of partial-isometric extensions

The extension of a contraction has the same final projection for every input. Thus a unitary
intertwiner preserves the two summands, and its second block is determined on the range of
the defect operator.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix.PartialExtension

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The partial-isometric block extension of a complex contraction.**

For a matrix $A$ of Euclidean operator norm at most one, put $D_A=(I-AA^*)^{1/2}$.
This is the two-by-two block matrix with top row $A,D_A$ and bottom row zero.

Source: S. R. Garcia, M. O. Patterson and W. T. Ross, *Partially isometric matrices: a brief
and selective survey*, [arXiv:1903.11648v1](https://arxiv.org/pdf/1903.11648v1#page=14) (2019;
also published in *#operatortheory27*, Theta Series in Advanced Mathematics 23, 2020), §5.1,
definition before (5.1), p. 14, following P. R. Halmos and J. E. McLaughlin, *Partial
isometries*, Pacific J. Math. 13 (1963), 585–596, Theorem 1 (not read; unverified). -/
@[expose] public noncomputable def block (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) 0 0

private abbrev Mat (ι : Type*) := Matrix ι ι ℂ
private abbrev F (U : unitaryGroup ι ℂ) := Unitary.conjStarAlgAut ℂ (Mat ι) U
private noncomputable abbrev D (A : Mat ι) := CFC.sqrt (1 - A * Aᴴ)
private abbrev P (ι : Type*) [DecidableEq ι] : Mat (ι ⊕ ι) := fromBlocks 1 0 0 0
private abbrev diag2 (U V : Mat ι) : Mat (ι ⊕ ι) := fromBlocks U 0 0 V

private lemma defect_nonneg {A : Mat ι} (h : ‖A‖ ≤ 1) : 0 ≤ 1 - A * Aᴴ := by
  apply sub_nonneg.mpr
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_self_mul_conjTranspose A).nonneg).mp
  change ‖A * star A‖ ≤ 1; rw [CStarRing.norm_self_mul_star]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg A) zero_le_one)]

private lemma defect_hermitian (A : Mat ι) : (D A)ᴴ = D A :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq

private lemma final_proj {A : Mat ι} (h : ‖A‖ ≤ 1) : block A * (block A)ᴴ = P ι := by
  have sq : D A * D A = 1 - A * Aᴴ := CFC.sqrt_mul_sqrt_self _ (defect_nonneg h)
  change fromBlocks A (D A) 0 0 * (fromBlocks A (D A) 0 0)ᴴ = P ι
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, defect_hermitian, sq, add_sub_cancel, P]

private lemma partial_eq {A : Mat ι} (h : ‖A‖ ≤ 1) : block A * (block A)ᴴ * block A = block A := by
  rw [final_proj h]; simp [block, P, fromBlocks_multiply]

private lemma conj_iff (U : unitaryGroup ι ℂ) (A B : Mat ι) :
    F U A = B ↔ U.val * A = B * U.val := by
  change U.val * A * U.valᴴ = B ↔ _
  constructor
  · intro eq; rw [← eq, Matrix.mul_assoc _ U.valᴴ, show U.valᴴ * U.val = 1 from U.property.1,
      Matrix.mul_one]
  · intro eq; rw [eq, Matrix.mul_assoc, show U.val * U.valᴴ = 1 from U.property.2, Matrix.mul_one]

private lemma defect_intertwine {A B : Mat ι} (hA : ‖A‖ ≤ 1) (U : unitaryGroup ι ℂ)
    (eq : U.val * A = B * U.val) : U.val * D A = D B * U.val := by
  have mapA := (conj_iff U A B).2 eq
  have base : F U (1 - A * Aᴴ) = 1 - B * Bᴴ := by
    change F U (1 - A * star A) = 1 - B * star B; rw [map_sub, map_one, map_mul, map_star, mapA]
  have ps : 0 ≤ F U (D A) :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).mul_mul_conjTranspose_same U.val |>.nonneg
  apply (conj_iff ..).1; apply Eq.symm; apply CFC.sqrt_unique _ ps
  rw [← map_mul, CFC.sqrt_mul_sqrt_self _ (defect_nonneg hA), base]

private lemma fixed_iff {A : Mat ι} (Z : unitaryGroup ι ℂ) :
    D A * Z.val = D A ↔ ∀ x ∈ LinearMap.range (D A).mulVecLin, Z.val *ᵥ x = x := by
  have trans : D A * Z.val = D A ↔ Z.val * D A = D A := by
    constructor
    · intro e; have d := congrArg conjTranspose e; rw [conjTranspose_mul, defect_hermitian] at d
      calc Z.val * D A = Z.val * (Z.valᴴ * D A) := by rw [d]
           _ = D A := by rw [← Matrix.mul_assoc, show Z.val * Z.valᴴ = 1 from Z.property.2,
               Matrix.one_mul]
    · intro e; have d := congrArg conjTranspose e; rw [conjTranspose_mul, defect_hermitian] at d
      calc D A * Z.val = D A * Z.valᴴ * Z.val := by rw [d]
           _ = D A := by rw [Matrix.mul_assoc, show Z.valᴴ * Z.val = 1 from Z.property.1,
               Matrix.mul_one]
  rw [trans, Matrix.ext_iff_mulVec]; constructor
  · intro h x hx; obtain ⟨v, hv⟩ := hx; rw [← hv]; exact (mulVec_mulVec _ _ _).trans (h v)
  · intro h x; rw [← mulVec_mulVec]; exact h _ ⟨x, rfl⟩

private lemma diag_unit (U V : unitaryGroup ι ℂ) : diag2 U.val V.val ∈ unitaryGroup (ι ⊕ ι) ℂ := by
  apply mem_unitaryGroup_iff'.mpr; change (diag2 U.val V.val)ᴴ * diag2 U.val V.val = 1
  simp [diag2, fromBlocks_conjTranspose, fromBlocks_multiply, show U.valᴴ * U.val = 1 from
    U.property.1, show V.valᴴ * V.val = 1 from V.property.1]

private lemma classify {A B : Mat ι} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (W : Mat (ι ⊕ ι)) :
    W ∈ unitaryGroup (ι ⊕ ι) ℂ ∧ W * block A = block B * W ↔ ∃ U Z : unitaryGroup ι ℂ,
      U.val * A = B * U.val ∧ (∀ x ∈ LinearMap.range (D A).mulVecLin, Z.val *ᵥ x = x) ∧
        W = diag2 U.val (U.val * Z.val) := by
  constructor
  · rintro ⟨hw, wm⟩; let K : unitaryGroup (ι ⊕ ι) ℂ := ⟨W, hw⟩
    have conj : F K (block A) = block B := (conj_iff ..).2 wm
    have proj : F K (P ι) = P ι := calc
      _ = F K (block A * star (block A)) := congrArg (F K) (final_proj ha).symm
      _ = block B * star (block B) := by rw [map_mul, map_star, conj]
      _ = P ι := final_proj hb
    -- Commutation with the same final projection kills both off-diagonal blocks.
    have comm := (conj_iff K _ _).1 proj
    change W * P ι = P ι * W at comm; rw [← W.fromBlocks_toBlocks] at comm
    simp only [P, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, fromBlocks_inj] at comm
    have form : W = diag2 W.toBlocks₁₁ W.toBlocks₂₂ := by
      conv_lhs => rw [← W.fromBlocks_toBlocks]; rw [comm.2.1.symm, comm.2.2.1]
    let u := W.toBlocks₁₁; let v := W.toBlocks₂₂
    have uu := hw.1; change Wᴴ * W = 1 at uu
    conv_lhs at uu => rw [form]
    rw [← fromBlocks_one (l := ι) (m := ι)] at uu
    simp only [diag2, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, fromBlocks_inj] at uu
    let U : unitaryGroup ι ℂ := ⟨u, mem_unitaryGroup_iff'.mpr uu.1⟩
    let V : unitaryGroup ι ℂ := ⟨v, mem_unitaryGroup_iff'.mpr uu.2.2.2⟩
    let Z := (star U) * V
    have wz : U.val * Z.val = V.val := by
      change U.val * (U.valᴴ * V.val) = _
      rw [← Matrix.mul_assoc, show U.val * U.valᴴ = 1 from U.property.2, Matrix.one_mul]
    rw [form] at wm
    simp only [diag2, block, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, fromBlocks_inj] at wm
    have ua : U.val * A = B * U.val := wm.1
    have dx : U.val * D A = D B * V.val := wm.2.1
    have dz : D A * Z.val = D A := by
      apply (Unitary.isUnit_coe (U := U)).mul_right_inj.mp
      rw [← Matrix.mul_assoc, defect_intertwine ha U ua, Matrix.mul_assoc, wz, ← dx]
      exact defect_intertwine ha U ua
    exact ⟨U, Z, ua, (fixed_iff Z).1 dz, by rw [wz]; exact form⟩
  · rintro ⟨U, Z, ua, hz, rfl⟩
    refine ⟨diag_unit U (U * Z), ?_⟩
    have dz := (fixed_iff Z).2 hz
    have d : U.val * D A = D B * (U.val * Z.val) := by
      rw [← Matrix.mul_assoc, ← defect_intertwine ha U ua, Matrix.mul_assoc, dz]
    change diag2 U.val (U.val * Z.val) * fromBlocks A (D A) 0 0 =
      fromBlocks B (D B) 0 0 * diag2 U.val (U.val * Z.val)
    simp only [diag2, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      fromBlocks_inj]; exact ⟨ua, d, trivial, trivial⟩

private lemma equiv {A B : Mat ι} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    (∃ U : unitaryGroup ι ℂ, U.val * A = B * U.val) ↔
      ∃ W : unitaryGroup (ι ⊕ ι) ℂ, W.val * block A = block B * W.val := by
  constructor
  · rintro ⟨U, ua⟩; let W := diag2 U.val U.val
    have h := (classify ha hb W).2 ⟨U, 1, ua, fun _ _ ↦ one_mulVec _, by simp [W]⟩
    exact ⟨⟨W, h.1⟩, h.2⟩
  · rintro ⟨W, wm⟩; obtain ⟨U, _, ua, _⟩ := (classify ha hb W.val).1 ⟨W.property, wm⟩
    exact ⟨U, ua⟩

/-- **Unitary similarity of contractions is equivalent to unitary similarity of their extensions.**

For complex contractions $A,B$ put $D_A=(I-AA^*)^{1/2}$ and let $M(A)$ have top block row
$A,D_A$ and bottom block row zero. Its final projection is $P=\operatorname{diag}(I,0)$;
in particular $M(A)M(A)^*M(A)=M(A)$, so $M(A)$ is a partial isometry.

Precisely the following matrices are unitary and satisfy $WM(A)=M(B)W$:

$$W=\operatorname{diag}(U,UZ),\qquad UA=BU,\qquad Zx=x\ \ (x\in\operatorname{ran}D_A),$$

where $U,Z$ are unitary. In particular every intertwining unitary $U$ for $A,B$ lifts by
taking $Z=I$. The range condition is pointwise, not merely invariance of the range.

Source: S. R. Garcia, M. O. Patterson and W. T. Ross, *Partially isometric matrices: a brief
and selective survey*, [arXiv:1903.11648v1](https://arxiv.org/pdf/1903.11648v1#page=14) (2019;
also published in *#operatortheory27*, Theta Series in Advanced Mathematics 23, 2020), §5.1,
(5.1) and Theorem 5.2, pp. 14–15. Remark 5.3, p. 15, credits the forward implication, and the
converse when an input is invertible, to P. R. Halmos and J. E. McLaughlin, *Partial
isometries*, Pacific J. Math. 13 (1963), 585–596, Theorem 1 (not read; unverified). The
classification of all intertwiners is derived here from (5.1). -/
public theorem similarity_iff_and_intertwiners (A B : Matrix ι ι ℂ) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    block A * (block A)ᴴ = fromBlocks 1 0 0 0 ∧ block A * (block A)ᴴ * block A = block A ∧
    ((∃ U : unitaryGroup ι ℂ, U.val * A = B * U.val) ↔
      ∃ W : unitaryGroup (ι ⊕ ι) ℂ, W.val * block A = block B * W.val) ∧
    ∀ W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      W ∈ unitaryGroup (ι ⊕ ι) ℂ ∧ W * block A = block B * W ↔
        ∃ U Z : unitaryGroup ι ℂ, U.val * A = B * U.val ∧
          (∀ x ∈ LinearMap.range (CFC.sqrt (1 - A * Aᴴ)).mulVecLin, Z.val *ᵥ x = x) ∧
          W = fromBlocks U.val 0 0 (U.val * Z.val) := by
  exact ⟨final_proj ha, partial_eq ha, equiv ha hb, classify ha hb⟩

end Matrix.PartialExtension
