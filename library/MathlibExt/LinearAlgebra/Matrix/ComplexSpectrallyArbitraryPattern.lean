/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex spectral arbitrariness of a family of zero–nonzero patterns

Split the indices after the first two rows and reverse the remaining indices. A Schur
complement reduces the characteristic polynomial to a head polynomial and a tail polynomial.
Two polynomial divisions recover their coefficients for a scaled target. A least-norm root of
an auxiliary monic polynomial tends to zero by a product bound. For fixed order, every required
entry is then nonzero simultaneously. Rescaling the matrix gives the original target without
changing which entries vanish.
-/

open Matrix Polynomial Finset

/-- **Support of the Cavers–Fischer–Vander Meulen complex pattern.**
With zero-based indices, the first row occupies columns before $k$, the second row occupies
columns starting at $k$, and from row two onward the subdiagonal is occupied. The two extra
positions are $(2,0)$ and the last diagonal entry. All remaining positions are required zeros.

Source: M. Cavers, J. Fischer and K. N. Vander Meulen, *Spectral Properties of Sign Patterns*,
Electronic Journal of Linear Algebra 36 (2020), 183–197, §4, displayed pattern $C^*_{n,k}$ and
[display (4.1), p. 187](https://journals.uwyo.edu/index.php/ela/article/download/5057/5039).
The indices here start at zero. -/
@[expose] public def Matrix.cfvStarSupport (n k : ℕ) (i j : Fin n) : Prop :=
  (i.val = 0 ∧ j.val < k) ∨ (i.val = 1 ∧ k ≤ j.val) ∨ (i.val = 2 ∧ j.val = 0) ∨
    (2 ≤ i.val ∧ j.val + 1 = i.val) ∨ (i.val + 1 = n ∧ i = j)

namespace CFVSpectralFamily

open Filter Topology

-- The tail is numbered backwards, starting with the terminal diagonal.
private def chain (t : ℕ) : Matrix (Fin t) (Fin t) ℂ := fun i j ↦
  if i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val = 0) then 1 else 0

private def stem (t : ℕ) (i : Fin t) : ℂ := if i.val + 1 = t then 1 else 0

private noncomputable def weight (i : ℕ) : ℂ[X] := if i = 0 then 1 else X ^ (i - 1) * (X - 1)

private def core {t : ℕ} (a b : ℂ) (U V : Fin t → ℂ) : Matrix (Fin 2 ⊕ Fin t) (Fin 2 ⊕ Fin t) ℂ :=
  Matrix.fromBlocks !![a, b; 0, 0] (Matrix.of ![U, V]) (fun i _ ↦ stem t i) (chain t)

private def headRow (m l : ℕ) (h : ℕ → ℂ) (i : Fin (m + l)) : ℂ :=
  if m ≤ i.val then -h (i.val - m) else 0

private def tailRow (m l : ℕ) (c : ℕ → ℂ) (i : Fin (m + l)) : ℂ := if i.val < m then c i.val else 0

private noncomputable def series (m : ℕ) (c : ℕ → ℂ) : ℂ[X] := ∑ i ∈ range m, C (c i) * X ^ i

private noncomputable def headPoly (l : ℕ) (h : ℕ → ℂ) : ℂ[X] := X ^ (l + 1) + series (l + 1) h

private noncomputable def tailPoly (m : ℕ) (c : ℕ → ℂ) : ℂ[X] := ∑ i ∈ range m, C (c i) * weight i

private noncomputable def target (m l : ℕ) (a b : ℕ → ℂ) : ℂ[X] :=
  X ^ m * (X ^ (l + 2) + series (l + 2) a) + series m b

private noncomputable def headCoeff (l : ℕ) (a : ℕ → ℂ) (i : ℕ) : ℂ :=
  1 + ∑ j ∈ (range (l + 2)).filter (i < ·), a j

private noncomputable def topSum (l : ℕ) (a : ℕ → ℂ) : ℂ := 1 + ∑ j ∈ range (l + 2), a j

private noncomputable def rootPoly (m : ℕ) (s : ℂ) (b : ℕ → ℂ) : ℂ[X] :=
  X ^ m + series m (fun j ↦ b j / s)

private noncomputable def qCoeff (m : ℕ) (s : ℂ) (b : ℕ → ℂ) (r : ℂ) (i : ℕ) : ℂ :=
  -s * r ^ (m - 1 - i) - ∑ j ∈ (range m).filter (i < ·), b j * r ^ (j - 1 - i)

private noncomputable def tailCoeff (m : ℕ) (s : ℂ) (b : ℕ → ℂ) (r : ℂ) (i : ℕ) : ℂ :=
  ∑ j ∈ (range m).filter (i ≤ ·), qCoeff m s b r j

/- Only the first diagonal entry of the reversed tail contributes a factor `X - 1`. -/
private lemma tail_charpoly (t : ℕ) (ht : 0 < t) :
    (chain t).charpoly = X ^ (t - 1) * (X - 1) := by
  have htri : (chain t).IsUpperTriangular := by
    intro i j h
    change j.val < i.val at h
    simp [chain, show i.val + 1 ≠ j.val by omega, show i.val ≠ 0 by omega]
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  cases t with
  | zero => omega
  | succ n => rw [Fin.prod_univ_succ]; simp [chain, mul_comm]

/- Consecutive weights cancel in every row except the last, where the next weight remains. -/
private lemma tail_mulVec (t : ℕ) (ht : 0 < t) (z : ℂ) :
    (Matrix.scalar (Fin t) z - chain t) *ᵥ (fun i ↦ (weight i.val).eval z) =
      (z ^ (t - 1) * (z - 1)) • stem t := by
  have step (k : ℕ) : z * (weight k).eval z - (if k = 0 then 1 else 0) =
      (weight (k + 1)).eval z := by
    cases k with
    | zero => simp [weight]
    | succ k => simp [weight, pow_succ]; ring
  have row (i j : Fin t) : chain t i j * (weight j.val).eval z =
      (if j = i then (if i.val = 0 then 1 else 0) else 0) +
      (if i.val + 1 = j.val then (weight (i.val + 1)).eval z else 0) := by
    by_cases h : i.val + 1 = j.val
    · have hne : j ≠ i := by rintro rfl; omega
      simp [chain, h, hne]
    · by_cases hji : j = i
      · subst j
        by_cases hi : i.val = 0 <;> simp [chain, hi, weight]
      · have h0 : ¬ (i.val = 0 ∧ j.val = 0) := by
          rintro ⟨hi, hj⟩
          exact hji (Fin.ext (hj.trans hi.symm))
        simp [chain, h, hji, h0]
  funext i
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal]
  change z * (weight i.val).eval z - (∑ j : Fin t, chain t i j * (weight j.val).eval z) =
    (z ^ (t - 1) * (z - 1)) * stem t i
  simp_rw [row]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : i.val + 1 < t
  · let j : Fin t := ⟨i.val + 1, h⟩
    have e (k : Fin t) : i.val + 1 = k.val ↔ j = k := by
      change j.val = k.val ↔ j = k
      exact (Fin.ext_iff (a := j) (b := k)).symm
    simp_rw [e]
    simp [sub_add_eq_sub_sub, step, stem, h.ne]
  · have hi : i.val + 1 = t := by omega
    have no (k : Fin t) : i.val + 1 ≠ k.val := by omega
    simp only [no, ite_false, Finset.sum_const_zero, add_zero, step]
    simp [stem, hi, weight, ht.ne']

private lemma core_scalar_sub {t : ℕ} (a b z : ℂ) (U V : Fin t → ℂ) :
    Matrix.scalar _ z - core a b U V =
      Matrix.fromBlocks (Matrix.scalar _ z - !![a, b; 0, 0]) (-(Matrix.of ![U, V]))
        (-(fun (i : Fin t) (_ : Fin 2) ↦ stem t i : Matrix (Fin t) (Fin 2) ℂ))
        (Matrix.scalar _ z - chain t) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    simp only [core, Matrix.sub_apply, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.neg_apply, Matrix.scalar_apply, Matrix.diagonal_apply] <;> simp

private lemma core_det_at {t : ℕ} (a b z : ℂ) (U V w : Fin t → ℂ) (L : ℂ)
    (hL : L ≠ 0) (hdet : (Matrix.scalar _ z - chain t).det = L)
    (hw : (Matrix.scalar _ z - chain t) *ᵥ w = L • stem t) :
    (Matrix.scalar _ z - core a b U V).det =
      z * (z - a) * L - z * (U ⬝ᵥ w) - (z + (b - a)) * (V ⬝ᵥ w) := by
  classical
  let D := Matrix.scalar _ z - chain t
  let : Invertible D := D.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr (hdet ▸ hL))
  let v := ⅟D *ᵥ stem t
  have hv : w = L • v := calc
    w = ⅟D *ᵥ (D *ᵥ w) := by rw [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
    _ = L • v := by rw [hw, Matrix.mulVec_smul]
  let B := Matrix.of ![U, V]
  let S : Matrix (Fin t) (Fin 2) ℂ := fun i _ ↦ stem t i
  have hentry (i j : Fin 2) : (B * ⅟D * S) i j = B i ⬝ᵥ v :=
    Matrix.mul_mul_apply B (⅟D) S i j
  rw [core_scalar_sub]
  change (Matrix.fromBlocks _ (-B) (-S) D).det = _
  rw [Matrix.det_fromBlocks₂₂, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.det_fin_two]
  simp only [Matrix.sub_apply, hentry]
  change D.det * (((Matrix.scalar _ z) 0 0 - a - (U ⬝ᵥ v)) *
    ((Matrix.scalar _ z) 1 1 - 0 - (V ⬝ᵥ v)) -
    ((Matrix.scalar _ z) 0 1 - b - (U ⬝ᵥ v)) *
    ((Matrix.scalar _ z) 1 0 - 0 - (V ⬝ᵥ v))) = _
  rw [show D.det = L from hdet, hv]
  simp [smul_eq_mul]
  ring

/- The characteristic polynomial of the core in terms of its two tail rows. -/
private theorem core_charpoly {t : ℕ} (ht : 0 < t) (a b : ℂ) (U V : Fin t → ℂ) :
    (core a b U V).charpoly = X * (X - C a) * (X ^ (t - 1) * (X - 1)) -
      X * (∑ i, C (U i) * weight i.val) - (X + C (b - a)) * (∑ i, C (V i) * weight i.val) := by
  classical
  have hchain := tail_charpoly t ht
  have hweight := tail_mulVec t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Finite.infinite_compl (s := ({0, 1} : Set ℂ)) (by simp)).mono ?_
  intro z hz
  obtain ⟨hz₀, hz₁⟩ : z ≠ 0 ∧ z ≠ 1 := by simpa using hz
  have hdet := congrArg (Polynomial.eval z) hchain
  simp only [Matrix.eval_charpoly, eval_mul, eval_pow, eval_X, eval_sub, eval_one] at hdet
  have hzL := mul_ne_zero (pow_ne_zero k hz₀) (sub_ne_zero.mpr hz₁)
  simpa [Matrix.eval_charpoly, Polynomial.eval_finsetSum, dotProduct] using
    core_det_at a b z U V _ _ hzL hdet (hweight z)

-- Separating the first m coordinates of the reversed chain leaves l head terms.
private lemma head_weight_sum (m l : ℕ) (hm : 0 < m) (h : ℕ → ℂ) :
    X * (∑ i : Fin (m + l), C (headRow m l h i) * weight i.val) =
      -(X ^ m * (X - 1) * series l h) := by
  let f (j : ℕ) := C (if m ≤ j then -h (j - m) else 0) * weight j
  change X * (∑ i : Fin (m + l), f i.val) = _
  rw [Fin.sum_univ_eq_sum_range, sum_range_add]
  have hz : ∑ i ∈ range m, f i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [f, Nat.not_le.mpr (mem_range.mp hi)]
  rw [hz, zero_add, series, mul_sum, mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have hpow : (X : ℂ[X]) ^ (m + i - 1) * X = X ^ m * X ^ i := by
    rw [← pow_succ, ← pow_add]
    congr 1; omega
  simp only [f, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, map_neg, weight,
    ite_eq_right (by omega : m + i ≠ 0)]
  linear_combination -C (h i) * (X - 1) * hpow

private lemma tail_weight_sum (m l : ℕ) (c : ℕ → ℂ) :
    (∑ i : Fin (m + l), C (tailRow m l c i) * weight i.val) = tailPoly m c := by
  let f (j : ℕ) := C (if j < m then c j else 0) * weight j
  change (∑ i : Fin (m + l), f i.val) = _
  rw [Fin.sum_univ_eq_sum_range, sum_range_add]
  have hz : ∑ j ∈ range l, f (m + j) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [f]
  rw [hz, add_zero, tailPoly]
  exact sum_congr rfl fun j hj ↦ by simp [f, mem_range.mp hj]

private lemma core_polynomial (m l : ℕ) (hm : 0 < m) (r : ℂ) (h c : ℕ → ℂ) :
    (core (-h l) (-h l - r) (headRow m l h) (tailRow m l c)).charpoly =
      X ^ m * (X - 1) * headPoly l h - (X - C r) * tailPoly m c := by
  have hpow : (X : ℂ[X]) ^ (m + l - 1) * X = X ^ m * X ^ l := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [core_charpoly (by omega : 0 < m + l), head_weight_sum m l hm, tail_weight_sum, headPoly]
  simp only [series]
  rw [sum_range_succ (fun i ↦ C (h i) * X ^ i) l]
  rw [show (-h l - r) - -h l = -r by ring]
  simp only [map_neg, pow_succ]
  linear_combination (X + C (h l)) * (X - 1) * hpow

private lemma coeff_series (n : ℕ) (c : ℕ → ℂ) (i : ℕ) :
    (series n c).coeff i = if i < n then c i else 0 := by
  classical
  simp [series]

/- Synthetic division of a monic polynomial with a prescribed lower coefficient list. -/
private lemma coeff_monic_quotient (n : ℕ) (hn : 0 < n) (c : ℕ → ℂ) (r : ℂ) (i : ℕ) :
    ((X ^ n + series n c) /ₘ (X - C r)).coeff i = if i < n then
      r ^ (n - 1 - i) + ∑ j ∈ (range n).filter (i < ·), c j * r ^ (j - 1 - i) else 0 := by
  classical
  have hd : (X ^ n + series n c).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      simp [coeff_series, hj.ne', not_lt.mpr hj.le]
    · simp [coeff_series]
  by_cases hi : i < n
  · rw [ite_eq_left hi, coeff_divByMonic_X_sub_C, hd]
    have he : Icc (i + 1) n = insert n ((range n).filter (i < ·)) := by
      ext j
      simp only [mem_Icc, mem_insert, mem_filter, mem_range]
      omega
    rw [he, sum_insert (by simp)]
    congr 1
    · simp [coeff_series, Nat.sub_sub, Nat.add_comm]
    · apply sum_congr rfl
      intro j hj
      obtain ⟨hj, _⟩ := mem_filter.mp hj
      have hj' := mem_range.mp hj
      simp [coeff_series, hj', hj'.ne, Nat.sub_sub, Nat.add_comm, mul_comm]
  · rw [ite_eq_right hi]
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_divByMonic _ (monic_X_sub_C r), hd, natDegree_X_sub_C]
    omega

private lemma head_quotient (l : ℕ) (a : ℕ → ℂ) :
    headPoly l (headCoeff l a) = (X ^ (l + 2) + series (l + 2) a) /ₘ (X - C 1) := by
  have he : ((range (l + 2)).filter (l + 1 < ·)) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro j hj
    have := mem_range.mp hj
    omega
  have hlast : headCoeff l a (l + 1) = 1 := by simp [headCoeff, he]
  have hh : headPoly l (headCoeff l a) = series (l + 2) (headCoeff l a) := by
    unfold headPoly series
    rw [sum_range_succ _ (l + 1), hlast, map_one, one_mul, add_comm]
  rw [hh]
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro i
  rw [coeff_series, coeff_monic_quotient (l + 2) (by omega)]
  simp [headCoeff]

private lemma sum_weight (j : ℕ) : ∑ i ∈ range (j + 1), weight i = X ^ j := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    rw [sum_range_succ, ih]
    simp [weight, pow_succ]
    ring

/- Cumulative sums convert monomial coefficients to the tail's difference basis. -/
private lemma tail_cumulative (m : ℕ) (q : ℕ → ℂ) :
    tailPoly m (fun i ↦ ∑ j ∈ (range m).filter (i ≤ ·), q j) = series m q := by
  classical
  unfold tailPoly series
  simp_rw [map_sum, Finset.sum_mul, Finset.sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have he : (range m).filter (· ≤ j) = range (j + 1) := by
    ext i
    have := mem_range.mp hj
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_weight j, ← he, Finset.mul_sum, Finset.sum_filter]

private lemma tail_quotient (m : ℕ) (hm : 0 < m) (s : ℂ) (b : ℕ → ℂ) (r : ℂ) (hs : s ≠ 0) :
    tailPoly m (tailCoeff m s b r) = C (-s) * (rootPoly m s b /ₘ (X - C r)) := by
  unfold tailCoeff
  rw [tail_cumulative]
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro i
  rw [coeff_series, coeff_C_mul, rootPoly, coeff_monic_quotient m hm]
  by_cases hi : i < m
  · rw [ite_eq_left hi, ite_eq_left hi, qCoeff, mul_add, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    field_simp
  · simp [hi]

private lemma scale_series (m : ℕ) (s : ℂ) (b : ℕ → ℂ) (hs : s ≠ 0) :
    C s * series m (fun j ↦ b j / s) = series m b := by
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro i
  simp only [coeff_C_mul, coeff_series]
  split_ifs
  · field_simp
  · simp

/- At an auxiliary root, the head and tail coefficients reconstruct the target polynomial. -/
private theorem reconstruct (m l : ℕ) (hm : 0 < m) (a b : ℕ → ℂ) (r : ℂ)
    (hs : topSum l a ≠ 0) (hr : (rootPoly m (topSum l a) b).IsRoot r) :
    X ^ m * (X - 1) * headPoly l (headCoeff l a) -
      (X - C r) * tailPoly m (tailCoeff m (topSum l a) b r) = target m l a b := by
  have heval : (X ^ (l + 2) + series (l + 2) a).eval 1 = topSum l a := by
    simp [series, eval_finsetSum, topSum]
  have hh := modByMonic_add_div (X ^ (l + 2) + series (l + 2) a) (X - C (1 : ℂ))
  rw [modByMonic_X_sub_C_eq_C_eval, heval, ← head_quotient, map_one] at hh
  have ht : (X - C r) * tailPoly m (tailCoeff m (topSum l a) b r) =
      -(C (topSum l a) * X ^ m + series m b) := by
    rw [tail_quotient m hm _ b r hs, mul_left_comm, mul_divByMonic_eq_iff_isRoot.mpr hr,
      map_neg, neg_mul, rootPoly, mul_add, scale_series m _ b hs]
  rw [mul_assoc, eq_sub_of_add_eq' hh, ht, target]
  ring

/- In a monic complex polynomial, a least-norm root is no larger in norm than
any of the factors in the absolute product of the roots, counted with multiplicity. -/
private theorem exists_root_pow_le (p : ℂ[X]) (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∃ r : ℂ, p.IsRoot r ∧ ‖r‖ ^ p.natDegree ≤ ‖p.coeff 0‖ := by
  classical
  have hs := IsAlgClosed.splits p
  have hc := hs.natDegree_eq_card_roots
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (hc ▸ hd)
  obtain ⟨r, hr, hmin⟩ := p.roots.toFinset.exists_min_image (‖·‖) ⟨z, by simpa using hz⟩
  refine ⟨r, isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr), ?_⟩
  have hprod := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun _ ↦ ‖r‖) (‖·‖)
    (fun _ _ ↦ norm_nonneg r) (fun w hw ↦ hmin w (Multiset.mem_toFinset.mpr hw))
  rw [hs.coeff_zero_eq_prod_roots_of_monic hp, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Multiset.norm_prod, hc]
  rw [← Multiset.prod_replicate, ← Multiset.map_const]
  exact hprod

/- Monic perturbations of `X ^ m` have roots tending to zero. In fact only the
constant coefficient needs to tend to zero. -/
private theorem small_roots (m : ℕ) (hm : 0 < m) (v : ℕ → ℕ → ℂ)
    (hv : ∀ i < m, Tendsto (fun j ↦ v j i) atTop (𝓝 0)) :
    ∃ r : ℕ → ℂ, (∀ j, (X ^ m + series m (v j)).IsRoot (r j)) ∧ Tendsto r atTop (𝓝 0) := by
  have hroot (j : ℕ) : ∃ z : ℂ, (X ^ m + series m (v j)).IsRoot z ∧ ‖z‖ ^ m ≤ ‖v j 0‖ := by
    have hlt : (series m (v j)).degree < m := by
      rw [series, ← Fin.sum_univ_eq_sum_range]
      exact degree_sum_fin_lt _
    have hd : (X ^ m + series m (v j)).natDegree = m := by
      rw [natDegree_add_eq_left_of_degree_lt (by simpa only [degree_X_pow] using hlt),
        natDegree_X_pow]
    have hzero : (X ^ m + series m (v j)).coeff 0 = v j 0 := by
      simp [series, coeff_X_pow, hm.ne, hm]
    obtain ⟨z, hz, hbound⟩ := exists_root_pow_le _ (monic_X_pow_add hlt) (hd.symm ▸ hm)
    exact ⟨z, hz, by simpa only [hd, hzero] using hbound⟩
  choose r hr hbound using hroot
  refine ⟨r, hr, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hv 0 hm) (ε ^ m) (pow_pos hε m)] with j hj
  simp only [dist_zero_right] at hj ⊢
  exact lt_of_pow_lt_pow_left₀ m hε.le ((hbound j).trans_lt hj)

private theorem sum_tendsto_zero (s : Finset ℕ) {f : ℕ → ℕ → ℂ}
    (hf : ∀ i ∈ s, Tendsto (fun j ↦ f j i) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∑ i ∈ s, f j i) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum s hf

/- The sum of the high coefficients, with its monic term, tends to one. -/
private theorem topSum_tendsto {l : ℕ} {a : ℕ → ℕ → ℂ}
    (ha : ∀ i < l + 2, Tendsto (fun j ↦ a j i) atTop (𝓝 0)) :
    Tendsto (fun j ↦ topSum l (a j)) atTop (𝓝 1) := by
  have h := sum_tendsto_zero (range (l + 2)) (f := a) fun i hi ↦ ha i (mem_range.mp hi)
  simpa [topSum] using (tendsto_const_nhds (x := (1 : ℂ))).add h

private theorem headCoeff_tendsto {l : ℕ} {a : ℕ → ℕ → ℂ}
    (ha : ∀ i < l + 2, Tendsto (fun j ↦ a j i) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun j ↦ headCoeff l (a j) i) atTop (𝓝 1) := by
  have h := sum_tendsto_zero ((range (l + 2)).filter (i < ·)) (f := a)
    fun k hk ↦ ha k (mem_range.mp (mem_filter.mp hk).1)
  simpa [headCoeff] using (tendsto_const_nhds (x := (1 : ℂ))).add h

private theorem qCoeff_tendsto {m i : ℕ} (hi : i < m) {s r : ℕ → ℂ} {b : ℕ → ℕ → ℂ}
    (hs : Tendsto s atTop (𝓝 1)) (hb : ∀ k < m, Tendsto (fun j ↦ b j k) atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j ↦ qCoeff m (s j) (b j) (r j) i) atTop (𝓝 (if i = m - 1 then -1 else 0)) := by
  have h := sum_tendsto_zero ((range m).filter (i < ·)) (f := fun j k ↦ b j k * r j ^ (k - 1 - i))
    fun k hk ↦ by
      simpa only [zero_mul] using
        (hb k (mem_range.mp (mem_filter.mp hk).1)).mul (hr.pow (k - 1 - i))
  have hq := (hs.neg.mul (hr.pow (m - 1 - i))).sub h
  by_cases he : i = m - 1
  · simpa [qCoeff, he] using hq
  · have hp : m - 1 - i ≠ 0 := by omega
    simpa [qCoeff, he, zero_pow hp] using hq

private theorem tailCoeff_tendsto {m i : ℕ} (hm : 0 < m) (hi : i < m) {s r : ℕ → ℂ}
    {b : ℕ → ℕ → ℂ} (hs : Tendsto s atTop (𝓝 1))
    (hb : ∀ k < m, Tendsto (fun j ↦ b j k) atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j ↦ tailCoeff m (s j) (b j) (r j) i) atTop (𝓝 (-1)) := by
  have hmem : m - 1 ∈ (range m).filter (i ≤ ·) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  simpa [tailCoeff, hmem] using tendsto_finsetSum ((range m).filter (i ≤ ·))
    (fun k hk ↦ qCoeff_tendsto (mem_range.mp (mem_filter.mp hk).1) hs hb hr)

/- For fixed orders, a single eventual bound makes every indicated coefficient nonzero. -/
private theorem eventually_coeffs_nonzero {m l : ℕ} (hm : 0 < m) {a b : ℕ → ℕ → ℂ} {r : ℕ → ℂ}
    (ha : ∀ i < l + 2, Tendsto (fun j ↦ a j i) atTop (𝓝 0))
    (hb : ∀ i < m, Tendsto (fun j ↦ b j i) atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ j in atTop, topSum l (a j) ≠ 0 ∧ (∀ i < l + 1, headCoeff l (a j) i ≠ 0) ∧
      headCoeff l (a j) l + r j ≠ 0 ∧ ∀ i < m, tailCoeff m (topSum l (a j)) (b j) (r j) i ≠ 0 := by
  have hs := topSum_tendsto ha
  have hh : ∀ᶠ j in atTop, ∀ i ∈ range (l + 1), headCoeff l (a j) i ≠ 0 :=
    (eventually_all_finset _).2 fun i _ ↦ (headCoeff_tendsto ha i).eventually_ne one_ne_zero
  have hc : Tendsto (fun j ↦ headCoeff l (a j) l + r j) atTop (𝓝 1) := by
    simpa only [add_zero] using (headCoeff_tendsto ha l).add hr
  have ht : ∀ᶠ j in atTop, ∀ i ∈ range m, tailCoeff m (topSum l (a j)) (b j) (r j) i ≠ 0 :=
    (eventually_all_finset _).2 fun _ hi ↦
      (tailCoeff_tendsto hm (mem_range.mp hi) hs hb hr).eventually_ne (neg_ne_zero.mpr one_ne_zero)
  simpa only [mem_range] using
    (hs.eventually_ne one_ne_zero).and (hh.and ((hc.eventually_ne one_ne_zero).and ht))

private def naturalOrder (t : ℕ) : Fin 2 ⊕ Fin t ≃ Fin (2 + t) :=
  ((Equiv.refl (Fin 2)).sumCongr Fin.revPerm).trans finSumFinEquiv

private lemma naturalOrder_left {t : ℕ} (i : Fin 2) :
    ((naturalOrder t) (.inl i)).val = i.val := rfl

private lemma naturalOrder_right {t : ℕ} (i : Fin t) :
    ((naturalOrder t) (.inr i)).val = 2 + (t - (i.val + 1)) := rfl

/- In natural order the two top rows have complementary column ranges, and the reversed
chain gives the lower subdiagonal together with the terminal diagonal. -/
private theorem exact_reindex (m l : ℕ) (hm : 0 < m) (h c : ℕ → ℂ) (r : ℂ)
    (hh : ∀ i < l + 1, h i ≠ 0) (hb : h l + r ≠ 0) (hc : ∀ i < m, c i ≠ 0) :
    ∃ A : Matrix (Fin (2 + (m + l))) (Fin (2 + (m + l))) ℂ,
      (∀ i j, A i j ≠ 0 ↔ cfvStarSupport (2 + (m + l)) (l + 2) i j) ∧
      A.charpoly = (core (-h l) (-h l - r) (headRow m l h) (tailRow m l c)).charpoly := by
  let e := naturalOrder (m + l)
  let M := core (-h l) (-h l - r) (headRow m l h) (tailRow m l c)
  refine ⟨Matrix.reindex e e M, ?_, Matrix.charpoly_reindex e M⟩
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  change M (e.symm (e i)) (e.symm (e j)) ≠ 0 ↔ _
  rw [e.symm_apply_apply, e.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [cfvStarSupport, Fin.ext_iff, e, naturalOrder_left, naturalOrder_right]
  · trans i.val = 0
    · have ha : -h l ≠ 0 := neg_ne_zero.mpr (hh l (by omega))
      have hab : -h l - r ≠ 0 := by simpa only [neg_add'] using neg_ne_zero.mpr hb
      fin_cases i <;> fin_cases j
      · exact iff_of_true ha rfl
      · exact iff_of_true hab rfl
      · change ((0 : ℂ) ≠ 0) ↔ (1 : ℕ) = 0
        simp
      · change ((0 : ℂ) ≠ 0) ↔ (1 : ℕ) = 0
        simp
    · have := i.isLt
      have := j.isLt
      omega
  · have hj := j.isLt
    fin_cases i
    · change headRow m l h j ≠ 0 ↔ _
      trans m ≤ j.val
      · by_cases hcut : m ≤ j.val
        · simp [headRow, hcut, hh (j.val - m) (by omega)]
        · simp [headRow, hcut]
      · norm_num
        omega
    · change tailRow m l c j ≠ 0 ↔ _
      trans j.val < m
      · by_cases hcut : j.val < m
        · simp [tailRow, hcut, hc _ hcut]
        · simp [tailRow, hcut]
      · norm_num
        omega
  · have hi := i.isLt
    have hj := j.isLt
    change stem (m + l) i ≠ 0 ↔ _
    trans i.val + 1 = m + l
    · by_cases hlast : i.val + 1 = m + l <;> simp [stem, hlast]
    · omega
  · have hi := i.isLt
    have hj := j.isLt
    change chain (m + l) i j ≠ 0 ↔ _
    trans i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val = 0)
    · by_cases hchain : i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val = 0) <;> simp [chain, hchain]
    · omega

private lemma split_coefficients (m l : ℕ) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = m + (l + 2)) : target m l (fun j ↦ p.coeff (m + j)) p.coeff = p := by
  have hn : p.coeff (m + (l + 2)) = 1 := hd ▸ hp
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow, hd, sum_range_succ, sum_range_add, hn]
  simp only [target, series, map_one, one_mul, pow_add]
  rw [mul_add, mul_sum]
  have : (∑ i ∈ range (l + 2), X ^ m * (C (p.coeff (m + i)) * X ^ i)) =
      ∑ i ∈ range (l + 2), C (p.coeff (m + i)) * (X ^ m * X ^ i) := by
    apply sum_congr rfl; intro i _; ring
  rw [this]; ring

private lemma scale_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (hs : s ≠ 0) :
    (s • A).charpoly = A.charpoly.scaleRoots s := by
  apply Polynomial.funext
  intro z
  obtain ⟨x, rfl⟩ : ∃ x, z = s * x := ⟨z / s, by field_simp⟩
  rw [Polynomial.scaleRoots_eval_mul, Matrix.charpoly_natDegree_eq_dim, Matrix.eval_charpoly,
    Matrix.eval_charpoly]
  have hm : Matrix.scalar (Fin n) (s * x) - s • A = s • (Matrix.scalar (Fin n) x - A) := by
    rw [smul_sub]; congr 1; ext i j; by_cases h : i = j <;>
      simp [Matrix.scalar_apply, h]
  rw [hm, Matrix.det_smul]

private lemma small_coeff_scale (p : ℂ[X]) {i : ℕ} (hi : i < p.natDegree) :
    Tendsto (fun j : ℕ ↦ (p.scaleRoots ((2 : ℂ)⁻¹ ^ j)).coeff i) atTop (𝓝 0) := by
  have hs : Tendsto (fun j : ℕ ↦ (2 : ℂ)⁻¹ ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  simpa only [Polynomial.coeff_scaleRoots, zero_pow (by omega : p.natDegree - i ≠ 0), mul_zero]
    using (tendsto_const_nhds (x := p.coeff i)).mul (hs.pow (p.natDegree - i))

-- At a root of the residual, coefficient reconstruction and the block determinant agree.
private lemma realize_normalized (m l : ℕ) (hm : 0 < m) (a b : ℕ → ℂ) (r : ℂ)
    (hr : (rootPoly m (topSum l a) b).IsRoot r) (hs : topSum l a ≠ 0)
    (hh : ∀ i < l + 1, headCoeff l a i ≠ 0) (hb : headCoeff l a l + r ≠ 0)
    (hc : ∀ i < m, tailCoeff m (topSum l a) b r i ≠ 0) :
    ∃ A : Matrix (Fin (2 + (m + l))) (Fin (2 + (m + l))) ℂ,
      (∀ i j, A i j ≠ 0 ↔ cfvStarSupport (2 + (m + l)) (l + 2) i j) ∧
      A.charpoly = target m l a b := by
  let h := headCoeff l a
  let c := tailCoeff m (topSum l a) b r
  obtain ⟨A, hA, hchar⟩ := exact_reindex m l hm h c r hh hb hc
  refine ⟨A, hA, hchar.trans ?_⟩
  exact (core_polynomial m l hm r h c).trans (reconstruct m l hm a b r hs hr)

private lemma spectral_split (m l : ℕ) (hm : 0 < m) (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 2 + (m + l)) :
    ∃ A : Matrix (Fin (2 + (m + l))) (Fin (2 + (m + l))) ℂ,
      (∀ i j, A i j ≠ 0 ↔ cfvStarSupport (2 + (m + l)) (l + 2) i j) ∧ A.charpoly = p := by
  let s (j : ℕ) : ℂ := (2 : ℂ)⁻¹ ^ j
  let q (j : ℕ) := p.scaleRoots (s j)
  let a (j i : ℕ) := (q j).coeff (m + i)
  let b (j i : ℕ) := (q j).coeff i
  have ha (i : ℕ) (hi : i < l + 2) : Tendsto (fun j ↦ a j i) atTop (𝓝 0) :=
    small_coeff_scale p (by omega)
  have hb (i : ℕ) (hi : i < m) : Tendsto (fun j ↦ b j i) atTop (𝓝 0) :=
    small_coeff_scale p (by omega)
  have hs := topSum_tendsto ha
  have hv (i : ℕ) (hi : i < m) :
      Tendsto (fun j ↦ b j i / topSum l (a j)) atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using (hb i hi).div hs one_ne_zero
  obtain ⟨r, hr, hr₀⟩ := small_roots m hm (fun j i ↦ b j i / topSum l (a j)) hv
  obtain ⟨j, htop, hhead, hlast, htail⟩ := (eventually_coeffs_nonzero hm ha hb hr₀).exists
  obtain ⟨A, hA, hchar⟩ := realize_normalized m l hm (a j) (b j) (r j) (hr j) htop hhead hlast htail
  have hd : (q j).natDegree = m + (l + 2) := by simp only [q, natDegree_scaleRoots, hn]; omega
  have hq : A.charpoly = q j := hchar.trans
    (split_coefficients m l (q j) ((monic_scaleRoots_iff _).mpr hp) hd)
  have hsj : s j ≠ 0 := pow_ne_zero _ (inv_ne_zero (by norm_num))
  refine ⟨(s j)⁻¹ • A, fun i j' ↦ ?_, ?_⟩
  · simpa [Matrix.smul_apply, smul_eq_mul, hsj] using hA i j'
  · rw [scale_charpoly A _ (inv_ne_zero hsj), hq]
    change ((p.scaleRoots (s j)).scaleRoots (s j)⁻¹) = p
    rw [← scaleRoots_mul, mul_inv_cancel₀ hsj, scaleRoots_one]

end CFVSpectralFamily

open CFVSpectralFamily in
/-- **Every monic complex polynomial of the given order has a realization with exact support.**
Let $n\ge 4$ and $2\le k<n$. For any monic complex polynomial of degree $n$ there is an
$n$-by-$n$ complex matrix with that characteristic polynomial and with nonzero entries exactly
in the positions of $C^*_{n,k}$. No signs are imposed; no required entry may be zero.

Source: M. Cavers, J. Fischer and K. N. Vander Meulen, *Spectral Properties of Sign Patterns*,
Electronic Journal of Linear Algebra 36 (2020), 183–197,
[Theorem 4.6, p. 191](https://journals.uwyo.edu/index.php/ela/article/download/5057/5039).
The Schur-complement construction, scaling of the target and least-norm root estimate here
are derived; the source uses the coefficient equations of Lemma 4.5. -/
public theorem Matrix.exists_charpoly_cfvStarSupport (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (hkn : k < n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, (∀ i j, A i j ≠ 0 ↔ cfvStarSupport n k i j) ∧
      A.charpoly = p := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  obtain ⟨m, hm, rfl⟩ : ∃ m, 0 < m ∧ n = 2 + (m + l) := ⟨n - (l + 2), by omega, by omega⟩
  exact spectral_split m l hm p hp hd
