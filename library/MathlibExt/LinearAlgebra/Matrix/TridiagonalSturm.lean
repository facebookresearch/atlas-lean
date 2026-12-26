/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Sturm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Matrix.Spectrum
import MathlibExt.LinearAlgebra.GeneralizedEigenvalueInterlacing
import MathlibExt.LinearAlgebra.Matrix.BorderedDeterminant
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Sort

/-! # Sturm counts from leading principal minors

Principal-block interlacing lets the count above a threshold rise by at most one at
any step. A nonzero determinant detects the parity of the count. When the new determinant
vanishes, the tridiagonal recurrence excludes a common root with its predecessor and
interlacing forces the strict count to stay unchanged.
-/

public section

open Polynomial Finset MathlibExt.Algebra.SturmWanted.Algebra

namespace Matrix
namespace TridiagonalSturm

open scoped ComplexOrder

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev head {n : ℕ} (J : Mat (n + 1)) : Mat n := J.submatrix Fin.castSucc Fin.castSucc
private noncomputable abbrev poly {n : ℕ} (a : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (a i))
private noncomputable abbrev cnt {n : ℕ} (a : Fin n → ℝ) (x : ℝ) : ℕ :=
  ∑ i, if x < a i then 1 else 0
private noncomputable abbrev number {n : ℕ} (J : Mat n) (x : ℝ) :=
  (J.charpoly.roots.filter (x < ·)).card

private lemma spectrum_list {n : ℕ} {J : Mat n} (h : J.IsSymm) :
    ∃ l : Fin n → ℝ, Antitone l ∧ J.charpoly = poly l := by
  have hs : J.IsHermitian := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using h.eq
  let a := hs.eigenvalues
  let l := a ∘ Tuple.sort (fun i ↦ -a i)
  refine ⟨l, ?_, ?_⟩
  · intro i j hij; have e := Tuple.monotone_sort (fun i ↦ -a i) hij
    exact neg_le_neg_iff.mp e
  · rw [hs.charpoly_eq]
    exact (Equiv.prod_comp (Tuple.sort (fun i ↦ -a i)) (fun j ↦ X - C (a j))).symm

-- The identity pencil in the existing interlacing theorem has characteristic determinant
-- differing from the usual one by a constant sign.
private lemma pencil {n : ℕ} (J : Mat n) (l : Fin n → ℝ) (h : J.charpoly = poly l) :
    (((J.map Complex.ofReal).map C - (X : ℂ[X]) • (1 : Matrix (Fin n) (Fin n) ℂ).map C).det).roots =
      univ.val.map (fun i ↦ (l i : ℂ)) := by
  let M := J.map Complex.ofReal
  have cm : M.map C - (X : ℂ[X]) • (1 : Matrix (Fin n) (Fin n) ℂ).map C = -M.charmatrix := by
    ext i j : 1; by_cases e : i = j
    · subst j; simp [charmatrix_apply_eq]
    · simp [charmatrix_apply_ne, e]
  change (M.map C - _).det.roots = _
  rw [cm, det_neg]
  rw [show (-1 : ℂ[X]) ^ Fintype.card (Fin n) = C ((-1 : ℂ) ^ Fintype.card (Fin n)) by simp]
  change (C ((-1 : ℂ) ^ Fintype.card (Fin n)) * M.charpoly).roots = _
  rw [roots_C_mul _ (by simp), show M.charpoly = _ from J.charpoly_map Complex.ofRealHom, h]
  have hm : (poly l).map Complex.ofRealHom = ∏ i, (X - C (l i : ℂ)) := by
    simp [poly, Polynomial.map_prod]
  rw [hm, roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, X_sub_C_ne_zero])]; simp

private lemma weak {n : ℕ} {J : Mat (n + 1)} (hs : J.IsSymm) (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ)
    (ma : Antitone a) (mb : Antitone b)
    (ha : (head J).charpoly = poly a) (hb : J.charpoly = poly b) :
    ∀ i, b i.succ ≤ a i ∧ a i ≤ b i.castSucc := by
  rcases n with _ | n
  · exact fun i ↦ Fin.elim0 i
  let M := J.map Complex.ofReal
  have hm : M.IsHermitian := by
    ext i j; simpa [M, conjTranspose_apply] using congrArg Complex.ofReal (hs.apply i j)
  have small := pencil (head J) a ha
  have e := MetaMathlibExt.generalizedEigenvalue_interlacing (n + 1) (by omega) M 1 hm PosDef.one
    b mb (pencil J b hb) a ma (by rw [submatrix_one _ (Fin.castSucc_injective _)]; exact small)
  exact e

private lemma roots_poly {n : ℕ} (a : Fin n → ℝ) : (poly a).roots = univ.val.map a := by
  rw [poly, roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, X_sub_C_ne_zero])]; simp

private lemma num_eq {n : ℕ} {J : Mat n} {a : Fin n → ℝ} (h : J.charpoly = poly a) (x : ℝ) :
    number J x = cnt a x := by
  simp only [number, h, roots_poly, Multiset.filter_map, Multiset.card_map, cnt, sum_boole]
  rfl

private lemma step_bounds {n : ℕ} {a : Fin n → ℝ} {b : Fin (n + 1) → ℝ}
    (h : ∀ i, b i.succ ≤ a i ∧ a i ≤ b i.castSucc) (x : ℝ) :
    cnt a x ≤ cnt b x ∧ cnt b x ≤ cnt a x + 1 := by
  constructor
  · rw [cnt, cnt, Fin.sum_univ_castSucc]; apply Nat.le_add_right_of_le
    apply sum_le_sum; intro i _; split_ifs <;> grind [(h i).2]
  · rw [cnt, cnt, Fin.sum_univ_succ]; have le :
        (∑ i : Fin n, if x < b i.succ then 1 else 0) ≤ ∑ i : Fin n, if x < a i then 1 else 0 := by
      apply sum_le_sum; intro i _; split_ifs <;> grind [(h i).1]
    split_ifs <;> omega

-- Delete the full-block eigenvalue at position j. For indices before j both lists
-- lie strictly above it; beyond j neither list contributes to the strict count.
private lemma step_root {n : ℕ} {a : Fin n → ℝ} {b : Fin (n + 1) → ℝ} (mb : Antitone b)
    (h : ∀ i, b i.succ ≤ a i ∧ a i ≤ b i.castSucc) (j : Fin (n + 1)) (hna : ∀ i, a i ≠ b j) :
    cnt b (b j) = cnt a (b j) := by
  rw [cnt, cnt, Fin.sum_univ_succAbove _ j]; simp only [lt_self_iff_false, ite_false, zero_add]
  apply sum_congr rfl; intro i _
  by_cases lt : i.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ lt]
    have le : i.succ ≤ j := lt
    have ha := lt_of_le_of_ne ((mb le).trans (h i).1) (hna i).symm
    simp [ha, ha.trans_le (h i).2]
  · have le : j ≤ i.castSucc := le_of_not_gt lt
    rw [Fin.succAbove_of_le_castSucc _ _ le]
    have e := (h i).2.trans (mb le)
    simp [not_lt_of_ge e, not_lt_of_ge ((h i).1.trans e)]

private abbrev band {n : ℕ} (J : Mat n) := ∀ i j, i.val + 1 < j.val → J i j = 0
private abbrev edges {n : ℕ} (J : Mat n) := ∀ i j, i.val + 1 = j.val → J j i ≠ 0

private lemma char_head {n : ℕ} (J : Mat (n + 1)) :
    J.charmatrix.submatrix Fin.castSucc Fin.castSucc = (head J).charmatrix := by
  ext i j : 1; by_cases h : i = j
  · subst j; simp [head, submatrix_apply]
  · simp [head, submatrix_apply, charmatrix_apply_ne, h, (Fin.castSucc_injective _).ne h]

private lemma cofactor {n : ℕ} (J : Mat (n + 1)) :
    J.charmatrix.adjugate (Fin.last n) (Fin.last n) = (head J).charpoly := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last,
    show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow, one_mul, char_head, charpoly]

private lemma no_common {n : ℕ} (J : Mat (n + 1)) (hs : J.IsSymm) (ht : band J) (he : edges J)
    (x : ℝ) : J.charpoly.eval x = 0 → (head J).charpoly.eval x ≠ 0 := by
  induction n with
  | zero => simp [charpoly]
  | succ n ih =>
    let K := head J
    let u := Fin.last n
    let v := Fin.last (n + 1)
    let e := J v u.castSucc
    have en : e ≠ 0 := he _ _ rfl
    have row (i : Fin (n + 1)) : J v i.castSucc = if i = u then e else 0 := by
      split_ifs with h
      · subst i; rfl
      · rw [hs.apply]; apply ht
        exact Nat.succ_lt_succ (Fin.lt_last_iff_ne_last.mpr h)
    have of1 (i : Fin (n + 1)) : J.charmatrix (Fin.last (n + 1)) i.castSucc =
        if i = u then -C e else 0 := by
      change J.charmatrix v i.castSucc = _
      rw [charmatrix_apply_ne _ _ _ (Fin.castSucc_lt_last i).ne.symm, row]; split <;> simp
    have of2 (i : Fin (n + 1)) : J.charmatrix i.castSucc (Fin.last (n + 1)) =
        if i = u then -C e else 0 := by
      change J.charmatrix i.castSucc v = _
      rw [charmatrix_apply_ne _ _ _ (Fin.castSucc_lt_last i).ne, hs.apply, row]; split <;> simp
    have recur : J.charpoly = (X - C (J v v)) * K.charpoly - C (e ^ 2) * (head K).charpoly := by
      change J.charmatrix.det = _
      rw [det_eq_corner_mul_det_sub_sum_adjugate, char_head]
      simp only [of1, of2, ite_mul, mul_ite, mul_zero, zero_mul, sum_ite_eq', mem_univ,
        ite_true, charmatrix_apply_eq, K, u, v, cofactor, map_pow, charpoly]; ring
    intro h₁ h₂
    have ne := ih K (hs.submatrix _) (fun i j h ↦ ht i.castSucc j.castSucc h)
      (fun i j h ↦ he i.castSucc j.castSucc h) h₂
    rw [recur, eval_sub, eval_mul, eval_mul, eval_C, show K.charpoly.eval x = 0 from h₂,
      mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h₁
    exact h₁.elim (pow_ne_zero _ en) ne

private lemma eval_pos {n : ℕ} (a : Fin n → ℝ) (x : ℝ) (hn : (poly a).eval x ≠ 0) :
    0 < (-1 : ℝ) ^ cnt a x * (poly a).eval x := by
  have ev : (poly a).eval x = ∏ i, (x - a i) := by simp [poly, eval_prod]
  have ne (i : Fin n) : x ≠ a i := by
    rintro rfl; apply hn; rw [ev]; exact prod_eq_zero (mem_univ i) (sub_self _)
  rw [ev]; unfold cnt
  suffices ∀ s : Finset (Fin n), 0 < (-1 : ℝ) ^ (∑ i ∈ s, if x < a i then 1 else 0) *
      (∏ i ∈ s, (x - a i)) from this _
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, pow_add]
    have pos : 0 < (-1 : ℝ) ^ (if x < a i then 1 else 0 : ℕ) * (x - a i) := by
      split_ifs with h
      · simp [h]
      · simpa using sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (ne i).symm)
    convert mul_pos pos ih using 1; ring

-- Fold the signs from the empty minor upwards, retaining the last nonzero value.
private noncomputable def update (s : ℕ × ℝ) (u : ℝ) : ℕ × ℝ :=
  if u = 0 then s else (s.1 + (if s.2 * u < 0 then 1 else 0), u)

private lemma fold_changes (xs : List ℝ) (c : ℕ) (v : ℝ) (hv : v ≠ 0) :
    (xs.foldl update (c, v)).1 = c + signChanges (v :: xs) := by
  induction xs generalizing c v with
  | nil => simp [signChanges, hv]
  | cons u xs ih =>
    by_cases hu : u = 0
    · subst u; simpa [update, signChanges, hv] using ih c v hv
    · rw [List.foldl_cons, update, ite_eq_right hu, ih _ u hu]
      by_cases h : v * u < 0 <;> simp [signChanges, hv, hu, h]; omega

private noncomputable def vals : {n : ℕ} → Mat n → ℝ → List ℝ
  | 0, _, _ => []
  | _ + 1, J, x => vals (head J) x ++ [J.charpoly.eval x]

-- The last nonzero minor is positive after multiplication by (-1) to the current count.
private lemma correct {n : ℕ} (J : Mat n) (hs : J.IsSymm) (ht : band J) (he : edges J) (x : ℝ) :
    let s := (vals J x).foldl update (0, 1)
    s.1 = number J x ∧ 0 < (-1 : ℝ) ^ s.1 * s.2 := by
  induction n with
  | zero => simp [vals, number, charpoly]
  | succ n ih =>
    let K := head J
    let st := (vals K x).foldl update (0, 1)
    let u := J.charpoly.eval x
    have pre := ih K (hs.submatrix _) (fun i j h ↦ ht i.castSucc j.castSucc h)
      (fun i j h ↦ he i.castSucc j.castSucc h)
    change st.1 = number K x ∧ 0 < (-1 : ℝ) ^ st.1 * st.2 at pre
    simp only [vals, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (update st u).1 = number J x ∧ 0 < (-1 : ℝ) ^ (update st u).1 * (update st u).2
    obtain ⟨a, ma, ha⟩ := spectrum_list (hs.submatrix Fin.castSucc)
    obtain ⟨b, mb, hb⟩ := spectrum_list hs
    have hi := weak hs a b ma mb ha hb
    have old : st.1 = cnt a x := pre.1.trans (num_eq ha x)
    rw [num_eq hb x]
    by_cases hu : u = 0
    · rw [update, ite_eq_left hu]; refine ⟨old.trans ?_, pre.2⟩
      have hz : (∏ i, (x - b i)) = 0 := by simpa [u, hb, poly, eval_prod] using hu
      obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp hz
      have hna := no_common J hs ht he x hu
      have hn (i : Fin n) : a i ≠ x := by
        intro hix; apply hna; rw [ha]; simp only [poly, eval_prod, eval_sub, eval_X, eval_C]
        exact prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hix.symm)
      have eq := sub_eq_zero.mp hj
      exact (eq ▸ step_root mb hi j (eq ▸ hn)).symm
    · have actual : 0 < (-1 : ℝ) ^ cnt b x * u := by
        simpa only [u, hb] using eval_pos b x (by simpa only [u, hb] using hu)
      have bound := step_bounds hi x
      have signcases : (-1 : ℝ) ^ st.1 = 1 ∨ (-1 : ℝ) ^ st.1 = -1 := by
        rw [neg_one_pow_eq_ite]; split <;> simp
      have hprev := pre.2
      rw [update, ite_eq_right hu]; dsimp only
      rcases show cnt b x = st.1 ∨ cnt b x = st.1 + 1 by omega with eq | eq
      · rw [eq] at actual ⊢
        have pos : 0 < st.2 * u := by
          rcases signcases with h | h <;> rw [h] at actual hprev
          · exact mul_pos (by linarith) (by linarith)
          · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        simpa [not_lt_of_gt pos] using actual
      · rw [eq, pow_succ] at actual; rw [eq]
        have neg : st.2 * u < 0 := by
          rcases signcases with h | h <;> rw [h] at actual hprev
          · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
          · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
        simpa [neg, pow_succ] using actual

private noncomputable abbrev minors {n : ℕ} (J : Mat n) (x : ℝ) := List.ofFn fun k : Fin (n + 1) ↦
  ((J.submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt))
    (Fin.castLE (Nat.le_of_lt_succ k.isLt))).charpoly).eval x

private lemma vals_eq {n : ℕ} (J : Mat n) (x : ℝ) : 1 :: vals J x = minors J x := by
  induction n with
  | zero => simp [vals, minors, charpoly, List.ofFn_succ]
  | succ n ih =>
    rw [minors, List.ofFn_succ', List.concat_eq_append]
    change (1 :: vals (head J) x ++ [J.charpoly.eval x]) = minors (head J) x ++ [_]
    rw [← ih]; rfl

end TridiagonalSturm

/-- **Sturm's eigenvalue count from the leading minors of a tridiagonal matrix.**
For a real symmetric tridiagonal matrix $A$ with nonzero subdiagonal, the number of eigenvalues
strictly greater than $x$, counted with multiplicity, is the number of sign changes in
$1,p_1(x),\ldots,p_n(x)$ after zeros are deleted. Here $p_j$ is the characteristic polynomial
of the leading principal block of order $j$. The threshold may itself be an eigenvalue of
any leading block, including the full matrix. No positive sign convention on the edges is needed.

Source: J. T. Albrecht, C. P. Chan and A. Edelman, *Sturm sequences and random eigenvalue
distributions*, Foundations of Computational Mathematics 9 (2009), 461–483,
doi:10.1007/s10208-008-9037-x, §2.2.1, Lemma 2.1, p. 4 of the author's copy
(https://math.mit.edu/~edelman/publications/sturm_sequences.pdf). The source counts negative
eigenvalues by trailing minors and sets aside zero minors. The shifted, leading-minor version
and the zero-omission rule for nonzero subdiagonal are derived here. -/
theorem sturm_count_eigenvalues_gt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hs : A.IsSymm)
    (ht : ∀ i j, i.val + 1 < j.val → A i j = 0) (he : ∀ i j, i.val + 1 = j.val → A j i ≠ 0)
    (x : ℝ) : (A.charpoly.roots.filter (x < ·)).card =
      signChanges (List.ofFn fun k : Fin (n + 1) ↦
        ((A.submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt))
          (Fin.castLE (Nat.le_of_lt_succ k.isLt))).charpoly).eval x) := by
  change _ = signChanges (TridiagonalSturm.minors A x)
  rw [← TridiagonalSturm.vals_eq A x]
  have hc := (TridiagonalSturm.correct A hs ht he x).1
  rw [TridiagonalSturm.fold_changes _ 0 1 one_ne_zero, zero_add] at hc
  exact hc.symm

end Matrix
