/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.Wronskian
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # Positive even-length Wronskians of monic orthogonal polynomials

We evaluate the moment and derivative functionals in two monic polynomial bases.
The two bases give a product identity without division. If $a<b$ and $w$ is continuous and
strictly positive on $[a,b]$, both Hankel matrices are positive definite.
-/

public noncomputable section
namespace Polynomial.OrthogonalWronskian
open Matrix Polynomial Finset MetaMathlibExt Set
open scoped Polynomial Matrix Interval

private abbrev Dual := ℝ[X] →ₗ[ℝ] ℝ

private def table {ι : Type*} (p : ι → ℝ[X]) (f : ι → Dual) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ f j (p i)

-- The matrix of coefficients of monic polynomials, one of each successive degree,
-- is unitriangular, so changing to this basis preserves the determinant of evaluations.

private lemma basis_det {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (e : ι ≃ Fin N) (p : ι → ℝ[X]) (f : ι → Dual)
    (hp : ∀ i, (p i).IsMonicOfDegree (e i).val) :
    (table p f).det = (table (fun i ↦ X ^ (e i).val) f).det := by
  let C : Matrix ι ι ℝ := Matrix.of fun i j ↦ (p i).coeff (e j).val
  have coeffs : C.det = 1 := by
    rw [← det_submatrix_equiv_self e.symm, ← det_transpose]
    have eq : (C.submatrix e.symm e.symm)ᵀ = Matrix.of (fun i j : Fin N ↦ (p
      (e.symm j)).coeff i) := by
      ext; simp [C, submatrix_apply]
    rw [eq]; apply Matrix.det_matrixOfPolynomials
    · intro i; simpa using (hp (e.symm i)).natDegree_eq
    · intro i; exact (hp _).monic
  have exp (i) : p i = ∑ j : ι, (p i).coeff (e j).val • (X ^ (e j).val : ℝ[X]) := by
    rw [e.sum_comp (fun j : Fin N ↦ (p i).coeff j.val • (X ^ j.val : ℝ[X])),
      Fin.sum_univ_eq_sum_range (fun k ↦ (p i).coeff k • (X ^ k : ℝ[X]))]
    simpa only [smul_eq_C_mul] using (p i).as_sum_range_C_mul_X_pow' (n := N)
      ((hp i).natDegree_eq.trans_lt (e i).isLt)
  have mat : table p f = C * table (fun i ↦ X ^ (e i).val) f := by
    ext i j; change f j (p i) = _; conv_lhs => rw [exp i]
    simp [Matrix.mul_apply, C, table, map_sum]
  rw [mat, det_mul, coeffs, one_mul]

private lemma rot_val {N} (i : Fin N) (l : ℕ) : ((finRotate N ^ l) i).val = (i.val + l)%N := by
  have := i.neZero
  induction l with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ l ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
    change ((i.val + l)%N + (1%N))%N = (i.val + (l + 1))%N
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma even_rotation {N m : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (M.submatrix (finRotate N ^ (2 * m)) id).det = M.det := by
  rw [det_permute, map_pow, pow_mul, Int.units_sq, one_pow]; simp

private abbrev moments (L : Dual) (i : ℕ) : Dual :=
  L.comp (LinearMap.mulLeft ℝ (X ^ i))

private abbrev jet (x : ℝ) (j : ℕ) : Dual :=
  (j.factorial : ℝ) • ((Polynomial.lcoeff ℝ j).comp (Polynomial.taylor x))

private lemma jet_eq (x : ℝ) (j : ℕ) (p : ℝ[X]) : jet x j p = ((derivativeFinsupp p) j).eval x := by
  simp only [jet, LinearMap.smul_apply, LinearMap.comp_apply, lcoeff_apply, taylor_coeff,
    smul_eq_mul]
  rw [derivativeFinsupp_apply_apply, ← factorial_smul_hasseDeriv]; simp

private def gram (L : Dual) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ L (X ^ (i.val + j.val))

private lemma gram_table (L : Dual) (n : ℕ) :
    table (fun i : Fin n ↦ X ^ i.val) (fun j ↦ moments L j.val) = gram L n := by
  ext i j; change L (X ^ j.val * X ^ i.val) = _; rw [← pow_add, Nat.add_comm]; rfl

private lemma determinant_identity (L : Dual) (P : ℕ → ℝ[X])
    (mon : ∀ k, (P k).IsMonicOfDegree k) (ortho : ∀ k j, j < k → L (X ^ j * P k) = 0)
    (n m : ℕ) (x : ℝ) :
    (gram L n).det * (polynomialWronskian (fun i : Fin (2 * m) ↦ P (n + i.val))).eval x =
      (∏ j : Fin (2 * m), (j.val.factorial : ℝ)) *
        (gram (L.comp (LinearMap.mulLeft ℝ ((X - C x) ^ (2 * m)))) n).det := by
  let l := 2 * m; let N := n + l
  let e : Fin n ⊕ Fin l ≃ Fin N := finSumFinEquiv
  let f : Fin n ⊕ Fin l → Dual := Sum.elim (fun i ↦ moments L i.val) (fun j ↦ jet x j.val)
  -- Moment columns first, derivative columns last. In the orthogonal basis the
  -- moment block below row n vanishes.
  let p (i : Fin n ⊕ Fin l) := P (e i).val
  let F := table (fun i ↦ X ^ (e i).val) f
  let W := table (fun i : Fin l ↦ P (n + i.val)) (fun j ↦ jet x j.val)
  have wd : W.det = (polynomialWronskian (fun i : Fin l ↦ P (n + i.val))).eval x := by
    let B : Matrix (Fin l) (Fin l) ℝ[X] :=
      Matrix.of fun i j ↦ (derivativeFinsupp (P (n + i.val))) j.val
    change W.det = evalRingHom x B.det; rw [(evalRingHom x).map_det B]; congr 1
    ext i j; exact jet_eq x j.val _
  let H := table (fun i : Fin n ↦ P i.val) (fun j ↦ moments L j.val)
  have hd : H.det = (gram L n).det :=
    (basis_det (Equiv.refl _) _ _ (fun i ↦ mon i.val)).trans (congrArg det (gram_table L n))
  have left : (gram L n).det * W.det = F.det := by
    have eq : table p f = fromBlocks H (Matrix.of fun (i : Fin n) (j : Fin l) ↦ jet x j.val
      (P i.val)) 0 W := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> first
        | rfl
        | exact ortho _ _ (by change j.val < n + i.val; omega)
    rw [← hd, ← det_fromBlocks_zero₂₁]
    exact (congrArg det eq).symm.trans (basis_det e p f (fun i ↦ mon _))
  -- Use the modified monomials first and the low Taylor monomials last.
  -- Their degrees are in cyclic order, an even permutation because l is even.
  let q : Fin n ⊕ Fin l → ℝ[X] :=
    Sum.elim (fun i ↦ (X - C x) ^ l * X ^ i.val) (fun j ↦ (X - C x) ^ j.val)
  let rot := (finRotate N) ^ l
  let e' := e.trans rot
  have rL (i : Fin n) : (e' (.inl i)).val = l + i.val := by
    change (rot (Fin.castAdd l i)).val = _; rw [rot_val]
    simp [N, Nat.mod_eq_of_lt (by omega : i.val + l < n + l), Nat.add_comm]
  have rR (j : Fin l) : (e' (.inr j)).val = j.val := by
    change (rot (Fin.natAdd n j)).val = _; rw [rot_val]; change (n + j.val + l)%(n + l) = j.val
    rw [show n + j.val + l = j.val + (n + l) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have monoQ (j : ℕ) : ((X - C x) ^ j).IsMonicOfDegree j := by
    refine ⟨?_, (monic_X_sub_C x).pow j⟩
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have basis (i) : (q i).IsMonicOfDegree (e' i).val := by
    cases i with
    | inl i => rw [rL]; exact (monoQ _).mul ⟨natDegree_X_pow _, monic_X_pow _⟩
    | inr j => rw [rR]; exact monoQ _
  have QF : (table q f).det = F.det := by
    rw [basis_det e' q f basis, ← det_submatrix_equiv_self e.symm (table _ _),
      ← det_submatrix_equiv_self e.symm F]
    let B : Matrix (Fin N) (Fin N) ℝ := table (fun i ↦ X ^ i.val) (fun j ↦ f (e.symm j))
    have h₁ : (table (fun i ↦ X ^ (e' i).val) f).submatrix e.symm e.symm = B.submatrix rot id := by
      ext; simp [table, B, submatrix_apply, e']
    have h₂ : F.submatrix e.symm e.symm = B := by ext; simp [F, table, B, submatrix_apply]
    rw [h₁, h₂]; exact even_rotation B
  let L' := L.comp (LinearMap.mulLeft ℝ ((X - C x) ^ l))
  -- All jets of order < l of the modified monomials vanish; the other jets
  -- form a diagonal matrix with factorial entries.
  let Z : Matrix (Fin l) (Fin n) ℝ := Matrix.of fun i j ↦ moments L j.val ((X - C x) ^ i.val)
  have qb : table q f =
      fromBlocks (gram L' n) 0 Z (diagonal fun j : Fin l ↦ (j.val.factorial : ℝ)) := by
    ext i j; cases i with
    | inl i => cases j with
      | inl j => change L (X ^ j.val * ((X - C x) ^ l * X ^ i.val)) = L ((X - C x) ^ l * X ^
        (i.val + j.val)); rw [pow_add]; ring_nf
      | inr j => change (j.val.factorial : ℝ) * (taylor x
        ((X - C x) ^ l * X ^ i.val)).coeff j.val = 0
                 rw [taylor_mul, taylor_pow, taylor_X_sub_C, coeff_X_pow_mul']; simp [j.isLt.not_ge]
    | inr i => cases j with
      | inl j => rfl
      | inr j => change (j.val.factorial : ℝ) * (taylor x ((X - C x) ^ i.val)).coeff j.val = _
                 rw [taylor_pow, taylor_X_sub_C, coeff_X_pow]; change _ = if i = j then _ else _
                 split_ifs <;> simp_all [Fin.ext_iff]
  rw [← wd, left, ← QF, qb, det_fromBlocks_zero₁₂, det_diagonal, mul_comm]

private def integralForm (a b : ℝ) (w : ℝ → ℝ) (ab : a ≤ b) (cw : ContinuousOn w (Icc a b)) :
  Dual where
  toFun p := ∫ t in a..b, p.eval t * w t
  map_add' p q := by
    simp only [eval_add, add_mul]
    exact intervalIntegral.integral_add
      ((p.continuous.continuousOn.mul cw).intervalIntegrable_of_Icc ab)
      ((q.continuous.continuousOn.mul cw).intervalIntegrable_of_Icc ab)
  map_smul' c p := by simp [smul_eq_C_mul, mul_assoc, intervalIntegral.integral_const_mul]

/-- **Hankel matrix of weighted interval moments.** Its $(i,j)$ entry, for $0\le i,j<n$, is
$\int_a^b t^{i+j}w(t)\,dt$. The size-zero determinant is one.

Source: L. Zhang and G. Filipuk, *On Certain Wronskians of Multiple Orthogonal Polynomials*,
SIGMA 10 (2014), 103, [DOI](https://doi.org/10.3842/SIGMA.2014.103), read in
[arXiv:1402.1569v2](https://arxiv.org/pdf/1402.1569v2), §1.2, (1.4), pp. 3–4, for the
orthogonality moments. -/
@[expose] def momentHankel (a b : ℝ) (w : ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ t in a..b, t ^ (i.val + j.val) * w t

private lemma gram_integral {a b} {w : ℝ → ℝ} (ab : a ≤ b) (cw : ContinuousOn w (Icc a b)) (n) :
    gram (integralForm a b w ab cw) n = momentHankel a b w n := by
  ext; simp [gram, integralForm, momentHankel]

private lemma gram_modified {a b} {w : ℝ → ℝ} (ab : a ≤ b) (cw : ContinuousOn w (Icc a b)) (n l)
    (x : ℝ) :
    gram ((integralForm a b w ab cw).comp (LinearMap.mulLeft ℝ ((X - C x) ^ l))) n =
      momentHankel a b (fun t ↦ (t - x) ^ l * w t) n := by
  ext i j; simp only [gram, Matrix.of_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    integralForm, momentHankel, LinearMap.coe_mk, AddHom.coe_mk, eval_mul, eval_pow, eval_sub,
    eval_X, eval_C]
  congr 1; funext t; ring

/-- **Hankel determinant identity for consecutive Wronskians.** Let $P_k$ be monic of degree
$k$ and orthogonal to all lower powers for a continuous weight $w$ on $[a,b]$, $a\le b$.
For $\ell=2m$,
the Wronskian of $P_n,\ldots,P_{n+\ell-1}$ at $x$, multiplied by $\det H_n(w)$, equals
$\bigl(\prod_{j=0}^{\ell-1}j!\bigr)\det H_n((t-x)^\ell w)$. This product identity does not
require either determinant to be nonzero.

Source: L. Zhang and G. Filipuk, *On Certain Wronskians of Multiple Orthogonal Polynomials*,
SIGMA 10 (2014), 103, [DOI](https://doi.org/10.3842/SIGMA.2014.103), read in
[arXiv:1402.1569v2](https://arxiv.org/pdf/1402.1569v2), Theorem 1.1, (1.6), p. 4 and the
one-weight specialization on p. 5 for positivity. For the related characteristic polynomial
moment with factorial normalization see (3.4), p. 9. Zhang and Filipuk attribute the one-weight
characteristic-polynomial moment formula to Brézin and Hikami [15] on p. 10. The division-free
Hankel determinant identity is derived here. -/
theorem wronskian_hankel_identity {a b : ℝ} {w : ℝ → ℝ} (ab : a ≤ b)
    (cw : ContinuousOn w (Icc a b)) (P : ℕ → ℝ[X]) (mon : ∀ k, (P k).IsMonicOfDegree k)
    (ortho : ∀ k j, j < k → (∫ t in a..b, t ^ j * (P k).eval t * w t) = 0)
    (n m : ℕ) (x : ℝ) : (momentHankel a b w n).det *
      (polynomialWronskian (fun i : Fin (2 * m) ↦ P (n + i.val))).eval x =
      (∏ j : Fin (2 * m), (j.val.factorial : ℝ)) *
        (momentHankel a b (fun t ↦ (t - x) ^ (2 * m) * w t) n).det := by
  rw [← gram_integral ab cw, ← gram_modified ab cw]; apply determinant_identity _ _ mon
  intro k j hj; simpa [integralForm] using ortho k j hj

private def combination {n : ℕ} (v : Fin n → ℝ) : ℝ[X] := ∑ i, v i • X ^ i.val

private lemma combination_coeff {n} (v : Fin n → ℝ) (i : Fin n) :
    (combination v).coeff i.val = v i := by
  simp [combination, coeff_X_pow, Fin.val_inj]

private lemma combination_ne {n} {v : Fin n → ℝ} (ne : v ≠ 0) : combination v ≠ 0 := by
  intro h; apply ne; funext i; rw [← combination_coeff v i, h]; rfl

private lemma gram_action (L : Dual) {n} (v : Fin n → ℝ) (i : Fin n) :
    (gram L n *ᵥ v) i = L (X ^ i.val * combination v) := by
  simp [Matrix.mulVec, dotProduct, gram, combination, Finset.mul_sum, ← pow_add, mul_comm]

private lemma gram_square (L : Dual) {n} (v : Fin n → ℝ) :
    v ⬝ᵥ (gram L n *ᵥ v) = L (combination v ^ 2) := by
  rw [sq]; conv_rhs => rw [show combination v = ∑ i, v i • X ^ i.val from rfl]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, dotProduct,
    gram_action]; rfl

private lemma square_positive {a b : ℝ} {w : ℝ → ℝ} (ab : a < b) (cw : ContinuousOn w (Icc a b))
    (pw : ∀ t ∈ Icc a b, 0 < w t) {Q : ℝ[X]} (ne : Q ≠ 0) : 0 < ∫ t in a..b,
      (Q.eval t) ^ 2 * w t := by
  obtain ⟨c, hc, hq⟩ := (Set.Ioo_infinite ab).exists_notMem_finite (finite_setOfPred_isRoot ne)
  have pos : 0 < (Q.eval c) ^ 2 * w c := mul_pos (sq_pos_of_ne_zero hq) (pw c
    (Ioo_subset_Icc_self hc))
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ab
    (f := fun _ ↦ (0: ℝ)) continuousOn_const ((Q.continuous.pow 2).continuousOn.mul cw)
    (fun t ht ↦ mul_nonneg (sq_nonneg _) (pw _ (Ioc_subset_Icc_self ht)).le) ⟨c,
      Ioo_subset_Icc_self hc, pos⟩

private lemma modified_pos {a b : ℝ} {w : ℝ → ℝ} (ab : a < b) (cw : ContinuousOn w (Icc a b))
    (pw : ∀ t ∈ Icc a b, 0 < w t) (n m : ℕ) (x : ℝ) :
    (momentHankel a b (fun t ↦ (t - x) ^ (2 * m) * w t) n).PosDef := by
  rw [← gram_modified ab.le cw]; apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j; simp [gram, Matrix.conjTranspose_apply, Nat.add_comm]
  · intro v hv; rw [show star v = v by ext; simp, gram_square]
    let Q := (X - C x) ^ m * combination v
    have ne : Q ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x)) (combination_ne hv)
    have pos := square_positive ab cw pw ne
    simpa [Q, integralForm, eval_mul, eval_pow, mul_pow, ← pow_mul, Nat.mul_comm] using pos

/-- **Positivity of consecutive even-length orthogonal-polynomial Wronskians.** On $[a,b]$
with $a<b$, let $w$ be continuous and strictly positive and let $P_k$ be the monic polynomial
of degree $k$ orthogonal to all lower powers. For every $n,m\ge0$ the Wronskian of the $2m$
consecutive polynomials beginning at $P_n$ is strictly positive at every real $x$, not only
inside the interval of orthogonality. The empty Wronskian is one.

Source: L. Zhang and G. Filipuk, *On Certain Wronskians of Multiple Orthogonal Polynomials*,
SIGMA 10 (2014), 103, [DOI](https://doi.org/10.3842/SIGMA.2014.103), read in
[arXiv:1402.1569v2](https://arxiv.org/pdf/1402.1569v2), Theorem 1.1, (1.6), p. 4,
one-weight specialization p. 5, and proof §2.1, pp. 5–7. The classical case is attributed
there to S. Karlin and G. Szegő, *On certain determinants whose elements are orthogonal
polynomials*, J. Analyse Math. 8 (1960), 1–157 (not read; unverified). The source takes the
Wronskian length $\ell\ge1$; the case $\ell=0$ here uses the empty determinant $1$. -/
theorem even_wronskian_pos {a b : ℝ} {w : ℝ → ℝ} (ab : a < b) (cw : ContinuousOn w (Icc a b))
    (pw : ∀ t ∈ Icc a b, 0 < w t) (P : ℕ → ℝ[X]) (mon : ∀ k, (P k).IsMonicOfDegree k)
    (ortho : ∀ k j, j < k → (∫ t in a..b, t ^ j * (P k).eval t * w t) = 0)
    (n m : ℕ) (x : ℝ) : 0 < (polynomialWronskian (fun i : Fin (2 * m) ↦ P (n + i.val))).eval x := by
  have base : (momentHankel a b w n).PosDef := by simpa using modified_pos ab cw pw n 0 x
  have gt := mul_pos (Finset.prod_pos (s := (univ : Finset (Fin (2 * m))))
    (f := fun i ↦ (i.val.factorial : ℝ)) fun _ _ ↦ by positivity)
      (modified_pos ab cw pw n m x).det_pos
  rw [← wronskian_hankel_identity ab.le cw P mon ortho n m x] at gt
  exact pos_of_mul_pos_right gt base.det_pos.le

private lemma combination_top {n : ℕ} (v : Fin n → ℝ) : (combination v).coeff n = 0 := by
  classical
  unfold combination; rw [finsetSum_coeff]
  apply sum_eq_zero; intro i _; simp [smul_eq_C_mul, coeff_C_mul, coeff_X_pow,
    Ne.symm (Nat.ne_of_lt i.isLt)]

private lemma monic_expansion {n : ℕ} {p : ℝ[X]} (mon : p.IsMonicOfDegree n) :
    p = X ^ n + combination (fun i : Fin n ↦ p.coeff i.val) := by
  have e := p.as_sum_range_C_mul_X_pow' (n := n + 1) (by rw [mon.natDegree_eq]; omega)
  rw [sum_range_succ, ((isMonicOfDegree_iff ..).mp mon).2, map_one, one_mul, add_comm] at e
  refine e.trans ?_; congr 1; unfold combination
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ p.coeff j • (X ^ j : ℝ[X]))]; simp [smul_eq_C_mul]

/-- **Existence and uniqueness of the monic polynomial at each degree.** For a continuous
strictly positive weight on a nondegenerate compact interval, there is exactly one monic
real polynomial of degree $n$ orthogonal to $1,t,\ldots,t^{n-1}$ for that weight.

Source: L. Zhang and G. Filipuk, *On Certain Wronskians of Multiple Orthogonal Polynomials*,
SIGMA 10 (2014), 103, [DOI](https://doi.org/10.3842/SIGMA.2014.103), read in
[arXiv:1402.1569v2](https://arxiv.org/pdf/1402.1569v2), §1.2, type II orthogonality (1.4),
pp. 3–4, and the one-weight specialization, p. 5. The authors refer to Ismail [35,
Theorem 23.2] for normality of AT systems. -/
theorem existsUnique_monic_orthogonal {a b : ℝ} {w : ℝ → ℝ} (ab : a < b)
    (cw : ContinuousOn w (Icc a b)) (pw : ∀ t ∈ Icc a b, 0 < w t) (n : ℕ) :
    ∃! p : ℝ[X], p.IsMonicOfDegree n ∧ ∀ j < n, (∫ t in a..b, t ^ j * p.eval t * w t) = 0 := by
  let L := integralForm a b w ab.le cw; let G := gram L n
  have gp : G.PosDef := by
    rw [show G = momentHankel a b w n from gram_integral ab.le cw n]
    simpa using modified_pos ab cw pw n 0 0
  let rhs (i : Fin n) := -L (X ^ i.val * X ^ n)
  let v := G⁻¹ *ᵥ rhs
  have sol : G *ᵥ v = rhs := by rw [show G *ᵥ v = (G * G⁻¹) *ᵥ rhs from Matrix.mulVec_mulVec ..,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr gp.det_pos.ne'), one_mulVec]
  have step (u : Fin n → ℝ) (i : Fin n) :
      (∫ t in a..b, t ^ i.val * (X ^ n + combination u).eval t * w t) = (G *ᵥ u) i - rhs i := by
    have eq : L (X ^ i.val * (X ^ n + combination u)) = (G *ᵥ u) i - rhs i := by
      rw [mul_add, map_add, show (G *ᵥ u) i = _ from gram_action L u i]; simp [rhs, add_comm]
    simpa only [L, integralForm, LinearMap.coe_mk, AddHom.coe_mk, eval_mul, eval_pow,
      eval_X] using eq
  let p := X ^ n + combination v
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · apply (isMonicOfDegree_iff ..).mpr; constructor
    · apply natDegree_add_le_of_degree_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (natDegree_smul_le ..).trans (by simp))
    · simp [p, combination_top]
  · intro j hj; simpa only [sol, sub_self] using step v ⟨j, hj⟩
  · rintro q ⟨qm, qo⟩; let u (i : Fin n) := q.coeff i.val
    have eq : q = X ^ n + combination u := monic_expansion qm
    have su : G *ᵥ u = rhs := by
      funext i; apply sub_eq_zero.mp; rw [← step, ← eq]; exact qo i.val i.isLt
    have inj := Matrix.mulVec_injective_of_det_ne_zero gp.det_pos.ne'
    have uv := inj (su.trans sol.symm); rw [eq, uv]

end Polynomial.OrthogonalWronskian
