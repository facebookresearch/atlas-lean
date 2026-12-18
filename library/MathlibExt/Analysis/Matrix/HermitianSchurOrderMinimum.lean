/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import MathlibExt.Analysis.Matrix.SchurMultiplierFactorization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hermitian Schur multipliers and the order minimum

The norm on matrices below is the Euclidean operator norm. The norm of a diagonal vector,
on the other hand, is its ordinary supremum norm. The Schur multiplier norm of a symbol need
not equal the operator norm of the symbol itself.
-/

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Matrix.HermitianSchur

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Schur multiplier acts on matrices by entrywise multiplication.**

For a complex $\iota\times\iota$ matrix $X$, this is the continuous linear map $Y\mapsto X\odot Y$
on complex $\iota\times\iota$ matrices. Its operator norm, for matrices equipped with the
Euclidean operator norm, is the Schur multiplier norm of the symbol $X$.

Source: E. Christensen, *The Schur multiplier norm and its dual norm*, Linear Algebra Appl.
743 (2026), 87–101, [DOI](https://doi.org/10.1016/j.laa.2026.04.022), read in
[arXiv:2505.24670v1](https://arxiv.org/pdf/2505.24670v1#page=1), §1, p. 1. Section and page
numbers are those of arXiv v1. -/
@[expose] public noncomputable def multiplier (X : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ X ⊙ Y
      map_add' := fun Y Z ↦ hadamard_add X Y Z
      map_smul' := fun c Y ↦ hadamard_smul X Y c }

private abbrev M (ι : Type*) := Matrix ι ι ℂ
private abbrev E (ι : Type*) := EuclideanSpace ℂ ι
private noncomputable abbrev sn (X : M ι) := ‖multiplier X‖

private lemma hom (X : M ι) (r : ℝ) : sn (r • X) = |r| * sn X := by
  have eq : multiplier (r • X) = r • multiplier X := by ext Y : 1; exact smul_hadamard X Y r
  rw [sn, eq, norm_smul, Real.norm_eq_abs]

private lemma norm_zero_imp {X : M ι} (e : sn X = 0) : X = 0 := by
  have z : multiplier X = 0 := by
    apply ContinuousLinearMap.ext; intro Y; apply norm_le_zero_iff.mp
    simpa only [show ‖multiplier X‖ = 0 from e, zero_mul] using (multiplier X).le_opNorm Y
  have g := congrArg (fun T : M ι →L[ℂ] M ι ↦ T (of fun _ _ ↦ 1)) z
  ext i j; have h := congrArg (fun A : M ι ↦ A i j) g; change X i j * 1 = 0 at h; simpa using h

private lemma unit (X : M ι) : sn X ≤ 1 ↔ ∃ a b : ι → E (ι ⊕ ι),
    (∀ i, ‖a i‖ ≤ 1) ∧ (∀ i, ‖b i‖ ≤ 1) ∧ ∀ i j, X i j = inner ℂ (a i) (b j) := by
  rw [← hadamard_contractive_iff_exists_inner, sn, ContinuousLinearMap.opNorm_le_iff zero_le_one]
  simp only [one_mul]; rfl

private abbrev sand (P X : M ι) := (P + X).PosSemidef ∧ (P - X).PosSemidef

omit [DecidableEq ι] in
private lemma getGram (Q : M ι) (p : Q.PosSemidef) :
    ∃ a : ι → E ι, ∀ i j, inner ℂ (a i) (a j) = Q i j := by
  classical
  let T := CFC.sqrt Q; let a (i : ι) := WithLp.toLp 2 (T.col i)
  have g : Tᴴ * T = Q := by
    rw [show Tᴴ = T from (CFC.sqrt_nonneg Q).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ p.nonneg
  refine ⟨a, fun i j ↦ ?_⟩; rw [← g, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl

private def join (x y : E ι) : E (ι ⊕ ι) := WithLp.toLp 2 (Sum.elim (⇑x) (⇑y))

omit [DecidableEq ι] in
private lemma join_inner (a b c d : E ι) :
    inner ℂ (join a b) (join c d) = inner ℂ a c + inner ℂ b d := by
  change (∑ i, _) = (∑ j : ι, _) + (∑ j : ι, _); rw [Fintype.sum_sum_type]; rfl

omit [DecidableEq ι] in
private lemma inner_self' (v : E ι) : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

private lemma realize {P X : M ι} (p : sand P X) (d : ‖P.diag‖ ≤ 1) : sn X ≤ 1 := by
  let Q := (1 / 2 : ℝ) • (P + X); let R := (1 / 2 : ℝ) • (P - X)
  obtain ⟨a, ae⟩ := getGram Q (p.1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  obtain ⟨b, be⟩ := getGram R (p.2.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have qr (i j) : Q i j + R i j = P i j ∧ Q i j - R i j = X i j := by
    dsimp [Q, R, smul_apply, Complex.real_smul]; push_cast; constructor <;> ring
  -- The sign change recovers X from the cross terms, but does not change either squared norm.
  let u := fun i ↦ join (a i) (b i); let v := fun i ↦ join (a i) (-b i)
  have ueq i : inner ℂ (u i) (u i) = P i i := by
    dsimp only [u]; rw [join_inner, ae, be]; exact (qr ..).1
  have veq i : inner ℂ (v i) (v i) = P i i := by
    dsimp only [v]; rw [join_inner, inner_neg_left, inner_neg_right, neg_neg, ae, be]
    exact (qr ..).1
  have bound (i) (x : E (ι ⊕ ι)) (h : inner ℂ x x = P i i) : ‖x‖ ≤ 1 := by
    rw [inner_self' x] at h
    have le : ‖P i i‖ ≤ 1 := (norm_le_pi_norm (f := P.diag) i).trans d
    rw [← h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at le
    nlinarith [norm_nonneg x]
  refine (unit _).mpr ⟨u, v, fun i ↦ bound i _ (ueq i), fun i ↦ bound i _ (veq i), fun i j ↦ ?_⟩
  dsimp only [u, v]; rw [join_inner, inner_neg_right, ae, be]
  exact (qr i j).2.symm.trans (sub_eq_add_neg ..)

private lemma attain_unit (X : M ι) (hx : X.IsHermitian) (h : sn X ≤ 1) :
    ∃ P : M ι, sand P X ∧ ‖P.diag‖ ≤ 1 := by
  obtain ⟨a, b, ha, hb, eq⟩ := (unit X).mp h
  have eq' (i j) : inner ℂ (b i) (a j) = X i j := by
    rw [← inner_conj_symm, ← eq]; exact hx.apply i j
  let P := (1 / 2 : ℝ) • (gram ℂ a + gram ℂ b)
  have pos : P + X = (1 / 2 : ℝ) • gram ℂ (fun i ↦ a i + b i) := by
    ext i j; change ((1 / 2 : ℝ) : ℂ) * (inner ℂ (a i) (a j) + inner ℂ (b i) (b j)) + X i j =
      ((1 / 2 : ℝ) : ℂ) * inner ℂ (a i + b i) (a j + b j)
    simp only [inner_add_left, inner_add_right, eq', ← eq]; push_cast; ring
  have neg : P - X = (1 / 2 : ℝ) • gram ℂ (fun i ↦ a i - b i) := by
    ext i j; change ((1 / 2 : ℝ) : ℂ) * (inner ℂ (a i) (a j) + inner ℂ (b i) (b j)) - X i j =
      ((1 / 2 : ℝ) : ℂ) * inner ℂ (a i - b i) (a j - b j)
    simp only [inner_sub_left, inner_sub_right, eq', ← eq]; push_cast; ring
  refine ⟨P, ⟨pos ▸ (posSemidef_gram ℂ _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    neg ▸ (posSemidef_gram ℂ _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)⟩, ?_⟩
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro i
  change ‖(1 / 2 : ℝ) • (inner ℂ (a i) (a i) + inner ℂ (b i) (b i))‖ ≤ 1
  rw [inner_self', inner_self', ← Complex.ofReal_add, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  nlinarith [mul_self_le_mul_self (norm_nonneg _) (ha i),
    mul_self_le_mul_self (norm_nonneg _) (hb i)]

omit [Fintype ι] [DecidableEq ι] in
private lemma scale_sand {P X : M ι} (h : sand P X) {r : ℝ} (hr : 0 ≤ r) :
    sand (r • P) (r • X) := by
  constructor
  · rw [← smul_add]; exact h.1.smul hr
  · rw [← smul_sub]; exact h.2.smul hr

private lemma lower {P X : M ι} (h : sand P X) : sn X ≤ ‖P.diag‖ := by
  by_contra! strict
  let r := (sn X + ‖P.diag‖) / 2
  have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg P.diag]
  have hd : ‖P.diag‖ ≤ r := by dsimp [r]; linarith
  have u := realize (scale_sand h (inv_nonneg.mpr hr.le)) (by
    rw [diag_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    simpa only [inv_mul_cancel₀ hr.ne'] using mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hr.le))
  rw [hom, abs_of_pos (inv_pos.mpr hr)] at u
  have m := mul_le_mul_of_nonneg_left u hr.le
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at m; dsimp [r] at m; linarith

private lemma minimum (X : M ι) (hx : X.IsHermitian) :
    IsLeast {r : ℝ | ∃ P : M ι, sand P X ∧ ‖P.diag‖ = r} (sn X) := by
  refine ⟨?_, fun r ⟨P, h, e⟩ ↦ (lower h).trans_eq e⟩
  by_cases h : sn X = 0
  · have e := norm_zero_imp h; rw [h, e]; refine ⟨0, ?_, ?_⟩
    · simp [sand, PosSemidef.zero]
    · simp
  -- Only the global multiplier norm is inverted, never an individual row norm.
  have pos : 0 < sn X := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  let r := sn X
  have normed : sn (r⁻¹ • X) ≤ 1 := by
    rw [hom, abs_of_pos (inv_pos.mpr pos)]; exact (inv_mul_cancel₀ h).le
  obtain ⟨Q, hq, dq⟩ := attain_unit _ (hx.smul (show IsSelfAdjoint (r⁻¹) by simp [IsSelfAdjoint]))
    normed
  have g := scale_sand hq pos.le; rw [smul_smul, mul_inv_cancel₀ h, one_smul] at g
  refine ⟨r • Q, g, le_antisymm ?_ (lower g)⟩
  rw [diag_smul, norm_smul, Real.norm_eq_abs, abs_of_pos pos]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left dq pos.le

private lemma positive_norm (Q : M ι) (h : Q.PosSemidef) : sn Q = ‖Q.diag‖ := by
  apply le_antisymm (lower (P := Q) ⟨h.add h, by rw [sub_self]; exact PosSemidef.zero⟩)
  cases isEmpty_or_nonempty ι with
  | inl h' => simp [Subsingleton.elim Q (0 : M ι), sn, multiplier]
  | inr h' =>
    have e := (multiplier Q).le_opNorm (1 : M ι); change ‖Q ⊙ 1‖ ≤ sn Q * ‖(1 : M ι)‖ at e
    simpa only [hadamard_one, l2_opNorm_diagonal, norm_one, mul_one] using e

/-- **The Hermitian Schur multiplier norm is the attained minimum over order bounds.**

For a Hermitian complex matrix $X$, write $\|X\|_{\rm S}$ for the norm of the Schur multiplier
$Y\mapsto X\odot Y$ on matrices with the Euclidean operator norm. Over all $P$ such that $P+X$
and $P-X$ are positive semidefinite, equivalently $-P\le X\le P$,

$$\|X\|_{\rm S}=\min_{-P\le X\le P}\|\operatorname{diag} P\|_\infty,$$

where $\|\operatorname{diag} P\|_\infty$ is the supremum norm of the diagonal of $P$.

The minimum is attained without any invertibility or nonzero-row requirement.

Source: E. Christensen, *The Schur multiplier norm and its dual norm*, Linear Algebra Appl.
743 (2026), 87–101, [DOI](https://doi.org/10.1016/j.laa.2026.04.022), read in
[arXiv:2505.24670v1](https://arxiv.org/pdf/2505.24670v1#page=1), abstract p. 1 and
Theorem 1.6, p. 4, proof pp. 5–6. For attainment Christensen invokes Ando and Okubo [1,
p. 183] (as attributed, not read); here the proof uses finite Schur multiplier factorization.
Theorem and page numbers are those of arXiv v1. -/
public theorem isLeast_diag_norm (X : Matrix ι ι ℂ) (hx : X.IsHermitian) :
    IsLeast {r : ℝ | ∃ P : Matrix ι ι ℂ,
      (P + X).PosSemidef ∧ (P - X).PosSemidef ∧ ‖P.diag‖ = r} ‖multiplier X‖ := by
  simpa only [sand, and_assoc] using minimum X hx

/-- **A difference criterion for Hermitian Schur contractions.**

For a finite Hermitian complex matrix $X$, $\|M_X\|\le1$ if and only if $X=A-B$ for positive
semidefinite $A,B$ with $\|M_{A+B}\|\le1$. Here $M_Q(Y)=Q\odot Y$, and the matrices it acts on
carry the Euclidean operator norm.

Source: E. Christensen, *The Schur multiplier norm and its dual norm*, Linear Algebra Appl.
743 (2026), 87–101, [DOI](https://doi.org/10.1016/j.laa.2026.04.022), read in
[arXiv:2505.24670v1](https://arxiv.org/pdf/2505.24670v1#page=4), Corollary 1.7, p. 4,
using Theorem 1.6, pp. 4–6, and Theorem 1.1, p. 1 (Schur [15, Satz V], as attributed, not read).
Theorem and page numbers are those of arXiv v1. -/
public theorem contractive_iff_positive_difference (X : Matrix ι ι ℂ) (hx : X.IsHermitian) :
    ‖multiplier X‖ ≤ 1 ↔ ∃ A B : Matrix ι ι ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      X = A - B ∧ ‖multiplier (A + B)‖ ≤ 1 := by
  constructor
  · intro h; obtain ⟨P, hp, d⟩ := attain_unit X hx h
    let A := (1 / 2 : ℝ) • (P + X); let B := (1 / 2 : ℝ) • (P - X)
    have ap : A.PosSemidef := hp.1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have bp : B.PosSemidef := hp.2.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have eqs : A + B = P ∧ A - B = X := by
      constructor <;> ext i j <;> dsimp [A, B, smul_apply, Complex.real_smul] <;> push_cast <;> ring
    refine ⟨A, B, ap, bp, eqs.2.symm, ?_⟩
    change sn (A + B) ≤ 1; rw [positive_norm _ (ap.add bp), eqs.1]; exact d
  · rintro ⟨A, B, a, b, rfl, h⟩
    have p : sand (A + B) (A - B) := by
      constructor
      · rw [show (A + B) + (A - B) = A + A by abel]; exact a.add a
      · rw [show (A + B) - (A - B) = B + B by abel]; exact b.add b
    exact (lower p).trans ((positive_norm _ (a.add b)) ▸ h)

end Matrix.HermitianSchur
