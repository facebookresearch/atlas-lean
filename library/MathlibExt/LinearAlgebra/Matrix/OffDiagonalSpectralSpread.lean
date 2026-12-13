/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.HermitianDilation
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
import MathlibExt.Analysis.InnerProductSpace.KyFan
import MathlibExt.LinearAlgebra.Matrix.ComplexSVD
import Mathlib.Tactic

/-! # Spectral spread and off-diagonal singular values

For a complex Hermitian matrix with a rectangular off-diagonal block, the sum of the
outermost eigenvalue gaps bounds twice the corresponding singular-value prefix.
The proof identifies the full ordered dilation spectrum by pairing left and right
singular vectors, then applies the additive Ky Fan inequality to a signature reflection.
-/

public noncomputable section
namespace Matrix.OffDiagonalSpread
open Finset Polynomial Matrix
open MathlibExt.Analysis.InnerProductSpace.KyFanWanted
open MathlibExt.LinearAlgebra.Matrix.HermitianDilation
open scoped BigOperators Matrix Polynomial ComplexConjugate

private abbrev M (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

private abbrev S (m n : ℕ) := Fin m ⊕ Fin n

private abbrev pack {k r} (A : Matrix (S k r) (S k r) ℂ) : M (k + r) (k + r) :=
  reindex finSumFinEquiv finSumFinEquiv A

private abbrev spec {n} {A : M n n} (h : A.IsHermitian) :=
  (isSymmetric_toEuclideanLin_iff.mpr h).eigenvalues finrank_euclideanSpace_fin

private def rootsPoly {ι : Type*} [Fintype ι] (s : ι → ℝ) : ℂ[X] := ∏ i, (X - C (s i : ℂ))

private lemma charLin {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    A.toEuclideanLin.charpoly = A.charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun ι ℂ).toBasis]
  simp [toEuclideanLin_eq_toLin_orthonormal]

private lemma ordered {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
    {n} {T : E →ₗ[ℂ] E} (h : T.IsSymmetric) (hn : Module.finrank ℂ E = n) (d : Fin n → ℝ)
    (anti : Antitone d) (char : T.charpoly = rootsPoly d) : h.eigenvalues hn = d := by
  have roots := h.roots_charpoly_eq_eigenvalues hn
  rw [char, rootsPoly, Polynomial.roots_prod _ _ (by simp [prod_ne_zero_iff,
    Polynomial.X_sub_C_ne_zero])] at roots
  have e := congrArg (Multiset.map Complex.re) roots
  simp [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def] at e
  exact List.ofFn_inj.mp (e.symm.eq_of_sortedGE
    (h.eigenvalues_antitone hn).sortedGE_ofFn anti.sortedGE_ofFn)

private lemma sorted {n} {A : M n n} (h : A.IsHermitian) (d : Fin n → ℝ) (anti : Antitone d)
    (char : A.charpoly = rootsPoly d) : spec h = d :=
  ordered _ _ _ anti ((charLin A).trans char)

private lemma similar {ι : Type*} [Fintype ι] [DecidableEq ι] {A B W : Matrix ι ι ℂ}
    (hw : IsUnit W) (h : A * W = W * B) : A.charpoly = B.charpoly := by
  obtain ⟨u, rfl⟩ := hw
  have e : A = (u : Matrix ι ι ℂ) * B * (↑u⁻¹ : Matrix ι ι ℂ) := by rw [← h, Matrix.mul_assoc]; simp
  rw [e, charpoly_mul_comm, ← Matrix.mul_assoc]; simp

private def rect (k r : ℕ) (f : ℕ → ℝ) : M k r := of fun i j ↦ if i.val = j.val then (f i.val :
  ℂ) else 0

private lemma rect_star (k r) (f : ℕ → ℝ) : (rect k r f)ᴴ = rect r k f := by
  ext i j; simp only [conjTranspose_apply, rect, of_apply]; by_cases e : i.val = j.val
  · simp [e]
  · simp [e, Ne.symm e]

private lemma rect_mul (k r) (f g : ℕ → ℝ) : rect k r f * rect r k g=
    diagonal (fun i ↦ if i.val < r then ((f i.val * g i.val : ℝ) : ℂ) else 0) := by
  ext i j; by_cases eq : i = j
  · subst j; rw [diagonal_apply_eq, Matrix.mul_apply]; by_cases h : i.val < r
    · rw [sum_eq_single (⟨i.val, h⟩ : Fin r)]; · simp [rect, h]
      · intro b _ ne; have neq : b.val ≠ i.val := fun e ↦ ne (Fin.ext e)
        simp [rect, neq, Ne.symm neq]
      · simp
    · rw [ite_eq_right h]; apply sum_eq_zero; intro b _
      simp [rect, show i.val ≠ b.val by have := b.isLt; omega]
  · rw [diagonal_apply_ne _ eq, Matrix.mul_apply]; apply sum_eq_zero; intro b _
    have ne := Fin.val_ne_of_ne eq; simp only [rect, of_apply]; split_ifs <;> simp_all

private abbrev dl {m n} (A : M m m) (B : M n n) : Matrix (S m n) (S m n) ℂ := fromBlocks A 0 0 B

private lemma diag_sum {k r} (x : Fin k → ℂ) (y : Fin r → ℂ) :
    diagonal (Sum.elim x y) = dl (diagonal x) (diagonal y) := (fromBlocks_diagonal ..).symm

private lemma dl_unit {k r} (U : unitaryGroup (Fin k) ℂ) (V : unitaryGroup (Fin r) ℂ) :
    IsUnit (dl U.val V.val) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr; rw [det_fromBlocks_zero₂₁]
  exact (UnitaryGroup.det_isUnit U).mul (UnitaryGroup.det_isUnit V)

-- The two columns associated to a matched index give (u,v) and (u,-v).
-- Unmatched coordinates require no normalization. Squaring proves invertibility.
private def mix (k r : ℕ) : Matrix (S k r) (S k r) ℂ :=
  fromBlocks 1 (rect k r 1) (rect r k 1) (-1)

private lemma mix_unit (k r) : IsUnit (mix k r) := by
  have square : mix k r * mix k r = diagonal (Sum.elim (fun i : Fin k ↦ (1 : ℂ) +
    (if i.val < r then 1 else 0)) (fun j : Fin r ↦ (if j.val < k then 1 else 0) + 1)) := by
    rw [diag_sum]; unfold mix; rw [fromBlocks_multiply, rect_mul, rect_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      add_neg_cancel]; congr 1
    all_goals apply Matrix.ext; intro i j; by_cases e : i = j <;> simp [diagonal, e]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr; have h := congrArg Matrix.det square
  rw [det_mul, det_diagonal] at h
  have nz : (mix k r).det * (mix k r).det ≠ 0 := by
    rw [h]; apply prod_ne_zero_iff.mpr; intro x _; cases x <;> dsimp <;> split_ifs <;> norm_num
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul nz)

private lemma mix_diag {k r} (s : ℕ → ℝ) (zeroK : ∀ i, k ≤ i → s i = 0) (zeroR : ∀ i,
  r ≤ i → s i = 0) :
    dilation (rect k r s) * mix k r = mix k r * diagonal (Sum.elim (fun i : Fin k ↦ (s i.val : ℂ))
      (fun j : Fin r ↦ -(s j.val : ℂ))) := by
  rw [diag_sum]; unfold mix dilation
  rw [rect_star, fromBlocks_multiply, fromBlocks_multiply, rect_mul, rect_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul, zero_add, add_zero]
  congr 1
  · apply congrArg diagonal; funext i; by_cases h : i.val < r
    · simp [h]
    · simp [h, zeroR i.val (Nat.le_of_not_gt h)]
  · ext i j; rw [mul_diagonal]; simp only [rect, of_apply]; split_ifs <;> simp_all
  · ext i j; rw [mul_diagonal]; simp only [rect, of_apply]; split_ifs <;> simp_all
  · ext i j; by_cases e : i = j
    · subst j; by_cases h : i.val < k
      · simp [diagonal, h]
      · simp [diagonal, h, zeroK i.val (Nat.le_of_not_gt h)]
    · simp [diagonal, e]

-- Left coordinates carry descending nonnegative values; right coordinates carry
-- their reversed negatives. Padding by zero handles unequal block sizes.
private def signed (k r : ℕ) (s : ℕ → ℝ) : Fin (k + r) → ℝ :=
  Fin.addCases (fun i : Fin k ↦ s i.val) (fun j : Fin r ↦ -s j.rev.val)

private lemma signed_anti (k r) {s : ℕ → ℝ} (nn : ∀ i, 0 ≤ s i) (anti : Antitone s) :
    Antitone (signed k r s) := by
  intro i j; refine Fin.addCases ?_ ?_ i <;> intro a <;> refine Fin.addCases ?_ ?_ j <;> intro b ab
  · simpa only [signed, Fin.addCases_left, Fin.val_castAdd] using anti (show a.val ≤ b.val from ab)
  · simpa only [signed, Fin.addCases_left, Fin.addCases_right] using
      (show - s b.rev.val ≤ s a.val from (neg_nonpos.mpr (nn _)).trans (nn _))
  · have e : k + a.val ≤ b.val := ab; omega
  · simp only [signed, Fin.addCases_right]; apply neg_le_neg; apply anti; apply Fin.rev_le_rev.mpr
    change k + a.val ≤ k + b.val at ab; omega

private lemma signed_prod (k r) (s : ℕ → ℝ) :
    rootsPoly (signed k r s) = ∏ j : S k r,
      (X - C (Sum.elim (fun i : Fin k ↦ (s i.val : ℂ)) (fun i : Fin r ↦ -(s i.val : ℂ)) j)) := by
  unfold rootsPoly; rw [← Equiv.prod_comp (finSumFinEquiv : S k r ≃ Fin (k + r)),
    Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  · simp [signed]
  · simpa [signed] using (Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin r)) (fun i ↦ (X :
      ℂ[X]) - C (-(s i.val : ℂ))))

private lemma rgram {k r} (s : ℕ → ℝ) (zeroK : ∀ i, k ≤ i → s i = 0) :
    (rect k r s)ᴴ * rect k r s = diagonal (fun i : Fin r ↦ ((s i.val ^ 2 : ℝ) : ℂ)) := by
  rw [rect_star, rect_mul]; apply congrArg diagonal; funext i; by_cases hi : i.val < k
  · simp [hi, pow_two]
  · simp [hi, zeroK i.val (Nat.le_of_not_gt hi)]

-- The rectangular SVD provides ordered nonnegative diagonal entries. Identify them
-- with the library singular values using the characteristic polynomial of the Gram matrix.
private lemma svd {k r} (B : M k r) : ∃ (U : unitaryGroup (Fin k) ℂ) (V : unitaryGroup (Fin r) ℂ),
    B * V.val = U.val * rect k r B.toEuclideanLin.singularValues := by
  obtain ⟨U, V, σ, nn, desc, hz, hB⟩ := exists_unitaryGroup_mul_eq_rectangularDiagonal k r B
  let s (i : ℕ) : ℝ := if h : i < r then σ ⟨i, h⟩ else 0
  have eq : B * V.val = U.val * rect k r s := by
    rw [hB]; congr 1; ext i j; by_cases h : i.val = j.val <;> simp [rect, h, s, j.isLt]
  have zeroK (i : ℕ) (hi : k ≤ i) : s i = 0 := by
    dsimp [s]; split_ifs with h
    · exact hz _ hi
    · rfl
  let G := Bᴴ * B; let D := diagonal (fun i : Fin r ↦ ((s i.val ^ 2 : ℝ) : ℂ))
  have hU : U.valᴴ * U.val = 1 := U.2.1
  have hV : V.val * V.valᴴ = 1 := V.2.2
  have cg : V.valᴴ * G * V.val = D := by
    calc
      _ = (B * V.val)ᴴ * (B * V.val) := by simp [G, conjTranspose_mul, Matrix.mul_assoc]
      _ = D := by rw [eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, hU,
        Matrix.one_mul, rgram s zeroK]
  have eg : G * V.val = V.val * D := by
    rw [← cg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have char := similar (Unitary.toUnits V).isUnit eg
  let T := B.toEuclideanLin
  have lin : G.toEuclideanLin = T.adjoint ∘ₗ T := by
    rw [← B.toEuclideanLin_conjTranspose_eq_adjoint]; exact toLpLin_mul 2 2 2 ..
  have cp : (T.adjoint ∘ₗ T).charpoly = rootsPoly (fun i : Fin r ↦ σ i ^ 2) := by
    rw [← lin, charLin, char]; simp [D, rootsPoly, charpoly_diagonal, s]
  have eval := ordered T.isSymmetric_adjoint_comp_self finrank_euclideanSpace_fin
    (fun i : Fin r ↦ σ i ^ 2) (fun i j hij ↦ pow_le_pow_left₀ (nn j) (desc hij) _) cp
  have matchσ (i : Fin r) : σ i = T.singularValues i := by
    have e := congrFun eval i; rw [← T.sq_singularValues_fin finrank_euclideanSpace_fin] at e
    nlinarith [nn i, T.singularValues_nonneg i]
  refine ⟨U, V, eq.trans ?_⟩; congr 1; ext i j
  by_cases e : i.val = j.val <;> simp [rect, e, s, j.isLt, matchσ, T]

private abbrev sig {k r} (B : M k r) := B.toEuclideanLin.singularValues

private lemma dchar {k r} (B : M k r) : (dilation B).charpoly = rootsPoly (signed k r (sig B)) := by
  let s : ℕ → ℝ := sig B
  obtain ⟨U, V, eq⟩ := svd B
  have hV : V.val * V.valᴴ = 1 := V.2.2; have hU : U.valᴴ * U.val = 1 := U.2.1
  have eq' : Bᴴ * U.val = V.val * (rect k r s)ᴴ := by
    have e := congrArg Matrix.conjTranspose eq; simp only [conjTranspose_mul] at e
    calc
      _ = V.val * (V.valᴴ * Bᴴ) * U.val := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
      _ = _ := by rw [e, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
  have iso : dilation B * dl U.val V.val = dl U.val V.val * dilation (rect k r s) := by
    simp [dilation, dl, fromBlocks_multiply, eq, eq', s]
  have zeroK (i : ℕ) (hi : k ≤ i) : s i = 0 := by
    apply B.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr
    exact (Submodule.finrank_le _).trans (by simpa using hi)
  have zeroR (i : ℕ) (hi : r ≤ i) : s i = 0 := B.toEuclideanLin.singularValues_of_finrank_le
    (by simpa using hi)
  rw [similar (dl_unit U V) iso, similar (mix_unit k r) (mix_diag s zeroK zeroR),
    charpoly_diagonal, signed_prod]

private lemma scaled_char {n} {A : M n n} (h : A.IsHermitian) (t : ℝ) :
    ((t : ℂ) • A).charpoly = rootsPoly (fun i ↦ t * spec h i) := by
  let H := isSymmetric_toEuclideanLin_iff.mpr h
  let b := (H.eigenvectorBasis finrank_euclideanSpace_fin).toBasis
  rw [← charLin, map_smul, ← LinearMap.charpoly_toMatrix _ b, map_smul,
    H.toMatrix_eigenvectorBasis finrank_euclideanSpace_fin, ← diagonal_smul, charpoly_diagonal]
  simp [rootsPoly, spec, Function.comp_def]

private lemma dspec {k r} (B : M k r) :
    spec ((isHermitian_dilation B).reindex finSumFinEquiv) = signed k r (sig B) := by
  apply sorted _ _ (signed_anti _ _ B.toEuclideanLin.singularValues_nonneg
    B.toEuclideanLin.singularValues_antitone)
  rw [charpoly_reindex]; exact dchar B

private lemma lead {k r q} (s : ℕ → ℝ) (hq : q ≤ k) (i : Fin q) :
    signed k r s (i.castLE (by omega : q ≤ k + r)) = s i.val := by
  have e : i.castLE (by omega : q ≤ k + r) = (i.castLE hq).castAdd r := Fin.ext rfl
  rw [e]; simp [signed]

private lemma trail {k r q} (s : ℕ → ℝ) (hq : q ≤ r) (i : Fin q) :
    signed k r s (i.castLE (by omega : q ≤ k + r)).rev = -s i.val := by
  have e : (i.castLE (by omega : q ≤ k + r)).rev = Fin.natAdd k (i.castLE hq).rev := by
    apply Fin.ext; simp only [Fin.val_rev, Fin.val_castLE, Fin.val_natAdd]; omega
  rw [e]; simp only [signed, Fin.addCases_right, Fin.rev_rev, Fin.val_castLE]

private abbrev blk {k r} (P : M k k) (B : M k r) (R : M r r) := fromBlocks P B Bᴴ R

private lemma refl_char {k r} (P : M k k) (B : M k r) (R : M r r) :
    (blk (-P) B (-R)).charpoly = (-blk P B R).charpoly := by
  let J : Matrix (S k r) (S k r) ℂ := dl 1 (-1)
  have h : J * J = 1 := by simp [J, dl, fromBlocks_multiply, ← fromBlocks_one]
  have unit : IsUnit J := isUnit_of_mul_isUnit_left (h ▸ isUnit_one : IsUnit (J * J))
  apply similar unit; unfold blk J dl
  rw [fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply]; simp

private lemma neg_refl {k r} (P : M k k) (B : M k r) (R : M r r) (h : (blk P B R).IsHermitian)
    (hC : (blk (-P) B (-R)).IsHermitian) :
    spec (hC.reindex finSumFinEquiv) = fun i ↦ -spec (h.reindex finSumFinEquiv) i.rev := by
  let H := h.reindex (finSumFinEquiv : S k r ≃ Fin (k + r))
  have ant := (isSymmetric_toEuclideanLin_iff.mpr H).eigenvalues_antitone finrank_euclideanSpace_fin
  apply sorted; · intro i j le; exact neg_le_neg (ant (Fin.rev_le_rev.mpr le))
  rw [charpoly_reindex, refl_char]; have e := scaled_char H (-1)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_one_mul] at e
  have re : (-pack (blk P B R)) = pack (-blk P B R) := rfl
  rw [re, charpoly_reindex] at e; rw [e]; unfold rootsPoly
  exact (Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin (k + r))) (fun i ↦ X - C ((-spec H i : ℝ) :
    ℂ))).symm

/-- **Off-diagonal singular values are weakly majorized by the spectral spread.** Let $A$
be a complex Hermitian block matrix of size $N=k+r$ with $k\times r$ off-diagonal block
$B$. For each $q\le\min(k,r)$, twice the sum of the $q$ largest singular values of $B$ is
at most the sum of the $q$ largest eigenvalues of $A$ minus the sum of its $q$ smallest.
Both lists are in nonincreasing order with multiplicities. This is a prefix-sum bound,
not a coordinatewise bound; $A$ need not be positive semidefinite.

Source: P. Massey, D. Stojanoff and S. Zárate, *The spectral spread of Hermitian matrices*,
Linear Algebra Appl. 616 (2021), 19–44, DOI: 10.1016/j.laa.2020.12.030, read in
[arXiv:2012.08471v2](https://arxiv.org/pdf/2012.08471v2), Theorem 2.7, (22), p. 8.
The signature reflection is from the proof below (22); its combination with the additive
Ky Fan inequality and the dilation spectrum (Proposition 4.7, p. 20) is ours.
The empty-prefix and empty-block cases are proved here. -/
theorem twice_singular_sum_le {k r : ℕ} (P : Matrix (Fin k) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin r) ℂ) (R : Matrix (Fin r) (Fin r) ℂ)
    (h : (fromBlocks P B Bᴴ R).IsHermitian) (q : ℕ) (hq : q ≤ min k r) :
    let ev := (isSymmetric_toEuclideanLin_iff.mpr
      (h.reindex finSumFinEquiv)).eigenvalues finrank_euclideanSpace_fin
    2 * (∑ i : Fin q, B.toEuclideanLin.singularValues i.val) ≤
      (∑ i : Fin q, ev (i.castLE (by omega : q ≤ k + r))) - ∑ i : Fin q,
        ev (i.castLE (by omega : q ≤ k + r)).rev := by
  have hk := le_trans hq (min_le_left k r)
  let A := pack (blk P B R); let C := pack (blk (-P) B (-R))
  let H := h.reindex (finSumFinEquiv : S k r ≃ Fin (k + r))
  have hh := isHermitian_fromBlocks_iff.mp h
  have hc : (blk (-P) B (-R)).IsHermitian := hh.1.neg.fromBlocks rfl hh.2.2.2.neg
  let HC := hc.reindex (finSumFinEquiv : S k r ≃ Fin (k + r))
  have add : A + C = (2 : ℂ) • pack (dilation B) := by
    have eq : blk P B R + blk (-P) B (-R) = dilation B + dilation B := by
      simp [blk, dilation, fromBlocks_add]
    rw [two_smul]; exact congrArg pack eq
  have sumspec : spec (H.add HC) = fun i ↦ 2 * signed k r (sig B) i := by
    apply sorted
    · intro i j le; exact mul_le_mul_of_nonneg_left
        (signed_anti _ _ B.toEuclideanLin.singularValues_nonneg
        B.toEuclideanLin.singularValues_antitone le) (by norm_num)
    change (A + C).charpoly = _; rw [add]
    have e := scaled_char ((isHermitian_dilation B).reindex finSumFinEquiv) 2; rw [dspec] at e
    simpa using e
  have qle : q ≤ k + r := by omega
  have fan := ky_fan_eigenvalue_sum_le A C H HC q qle
  simp only [eigPrefSum_eq_sum] at fan
  change (∑ i : Fin q, spec (H.add HC) (i.castLE qle)) ≤ (∑ i : Fin q,
    spec H (i.castLE qle)) + (∑ i : Fin q, spec HC (i.castLE qle)) at fan
  rw [sumspec, neg_refl P B R h hc] at fan; simp only [lead _ hk, sum_neg_distrib, ← mul_sum] at fan
  exact fan

/-- **Sharpness for a square off-diagonal block.** In the Hermitian dilation with a square
complex block $B$ and zero diagonal blocks, the sum of the $q$ largest eigenvalues minus the sum
of the $q$ smallest equals twice the sum of the leading $q$ singular values for every $q$.
Zero singular values and their multiplicities are included.

Source: P. Massey, D. Stojanoff and S. Zárate, *The spectral spread of Hermitian matrices*,
Linear Algebra Appl. 616 (2021), 19–44, DOI: 10.1016/j.laa.2020.12.030, read in
[arXiv:2012.08471v2](https://arxiv.org/pdf/2012.08471v2), Remark 2.8, p. 8, following
Theorem 2.7 (22), with the dilation spectrum in Proposition 4.7, p. 20. The empty-size and
empty-prefix cases are proved here. -/
theorem dilation_spread_eq {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (q : ℕ) (hk : q ≤ k) :
    let ev := (isSymmetric_toEuclideanLin_iff.mpr
      ((isHermitian_dilation B).reindex finSumFinEquiv)).eigenvalues finrank_euclideanSpace_fin
    (∑ i : Fin q, ev (i.castLE (by omega : q ≤ k + k))) - (∑ i : Fin q,
      ev (i.castLE (by omega : q ≤ k + k)).rev) =
      2 * (∑ i : Fin q, B.toEuclideanLin.singularValues i.val) := by
  let H := (isHermitian_dilation B).reindex (finSumFinEquiv : S k k ≃ Fin (k + k))
  change (∑ i : Fin q, spec H _) - (∑ i : Fin q, spec H _) = _
  rw [dspec]; simp only [lead _ hk, trail _ hk, sum_neg_distrib]; ring

end Matrix.OffDiagonalSpread
