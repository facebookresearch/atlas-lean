/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/1818.lean` (google-deepmind/formal-conjectures, commit
1bb238f2be65a7d796fb29a15f1c89f764062515):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The root-of-unity permanent for OEIS A001818

The proof first compares the permanent with the determinant of the matrix obtained by
subtracting one from every entry. Inserting a vertex into a permutation cycle expresses the
change in each quantity in terms of two-vertex deletions. This lets us replace the Cayley
kernel by an ordered sign matrix, for which the comparison is elementary. A finite Fourier
transform then evaluates the determinant at roots of unity.

## References

* Y.-F. She, Z.-W. Sun and W. Xia, *A novel permanent identity with applications*,
  [Theorem 1.3(i)–(ii), equations (1.8)–(1.9)](https://arxiv.org/abs/2208.12167v2).
* [OEIS A001818](https://oeis.org/A001818), Conjecture 1.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA001818Wanted

/-- Squares of double factorials. -/
def a (n : ℕ) : ℕ :=
  (∏ k ∈ Finset.range n, (2 * k + 1)) ^ 2

/-- The permanent at roots of unity equals the sequence. -/
def conjecture1 : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n), ∀ (ζ : ℂ),
    IsPrimitiveRoot ζ (2 * n) →
    Matrix.permanent (fun (i j : Fin (2 * n)) =>
      if i = j then
        (1 : ℂ)
      else
        (1 + ζ ^ (i.val - j.val : ℤ)) / (1 - ζ ^ (i.val - j.val : ℤ))) =
      (a n : ℂ)

end MathlibExt.NumberTheory.OeisA001818Wanted

open Equiv Finset Matrix
namespace PermanentAtRoots

variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

private noncomputable def wt (s : Bool) (σ : Perm α) : ℂ := if s then (σ.sign : ℤ) else 1
private noncomputable def im (s : Bool) (M : Matrix α α ℂ) : ℂ :=
  ∑ σ : Perm α, wt s σ * ∏ j, M (σ j) j

private lemma im_congr (s : Bool) (M : Matrix α α ℂ) (e : β ≃ α) :
    im s (M.submatrix e e) = im s M := by
  unfold im
  apply Fintype.sum_equiv e.permCongr
  intro σ
  congr 1
  · simp [wt, Perm.sign_permCongr]
  · apply Fintype.prod_equiv e
    simp [Matrix.submatrix_apply]

private def small (M : Matrix (Option α) (Option α) ℂ) : Matrix α α ℂ :=
  M.submatrix some some

private noncomputable def restProd (M : Matrix α α ℂ) (σ : Perm α) (j : α) : ℂ :=
  ∏ i ∈ univ.erase j, M (σ i) i

private lemma restore (M : Matrix α α ℂ) (σ : Perm α) (j : α) :
    M (σ j) j * restProd M σ j = ∏ i, M (σ i) i :=
  mul_prod_erase univ (fun i => M (σ i) i) (mem_univ j)

-- Group permutations by the edge into which the new vertex is inserted.
private lemma im_border (s : Bool) (M : Matrix (Option α) (Option α) ℂ) :
    im s M = ∑ σ : Perm α, wt s σ * (M none none * (∏ i, small M (σ i) i) +
      (if s then -1 else 1) *
        ∑ j, (M (some (σ j)) none * M none (some j)) * restProd (small M) σ j) := by
  classical
  unfold im
  rw [Finset.univ_perm_option, Finset.sum_map, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fintype.sum_option, mul_add]
  congr 1
  · simp [wt, Fintype.prod_option, small]
  · rw [← mul_assoc, Finset.mul_sum, ← Equiv.sum_comp σ]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Equiv.coe_toEmbedding, Perm.decomposeOption_symm_apply, Perm.coe_mul,
      Function.comp_apply, Equiv.optionCongr_apply, Fintype.prod_option, Option.map_none,
      Equiv.swap_apply_left, Option.map_some]
    rw [← Finset.mul_prod_erase _ (fun i : α => M _ (some i)) (mem_univ j)]
    simp only [Equiv.swap_apply_right]
    have he : (∏ i ∈ univ.erase j,
        M ((swap none (some (σ j))) (some (σ i))) (some i)) = restProd (small M) σ j := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [swap_apply_of_ne_of_ne (by simp) (by simpa using ne_of_mem_erase hi)]
      rfl
    rw [he]
    cases s <;> simp [wt, Perm.sign_mul] <;> ring

private def minor (M : Matrix α α ℂ) (j : α) : Matrix {i // i ≠ j} {i // i ≠ j} ℂ :=
  M.submatrix Subtype.val Subtype.val

private lemma im_minor (s : Bool) (M : Matrix α α ℂ) (j : α) :
    im s (minor M j) = ∑ σ : Perm α, wt s σ * (if σ j = j then restProd M σ j else 0) := by
  let A := M.updateCol j (fun k => if k = j then 1 else 0)
  let e := Equiv.optionSubtypeNe j
  have hsmall : small (A.submatrix e e) = minor M j := by
    ext i k
    simp [small, minor, A, e, Matrix.updateCol_ne, k.property]
  calc
    im s (minor M j) = im s (A.submatrix e e) := by
      have hn (k : {i : α // i ≠ j}) : (k : α) ≠ j := k.property
      rw [im_border, hsmall]; simp [im, A, e, hn]
    _ = im s A := im_congr ..
    _ = _ := by
      unfold im
      apply Finset.sum_congr rfl; intro σ _
      rw [← restore A σ j]
      have hr : restProd A σ j = restProd M σ j := by
        apply Finset.prod_congr rfl; intro k hk
        simp [A, Matrix.updateCol_ne, ne_of_mem_erase hk]
      rw [hr]; by_cases h : σ j = j <;> simp [A, h]

private def eps (s : Bool) : ℂ := if s then -1 else 1

-- The differences d (σ j) - d j sum to zero around each permutation; only fixed points
-- remain. Deleting such a fixed point gives the principal minor on the right.
private lemma im_change (s : Bool) (M N : Matrix (Option α) (Option α) ℂ)
    (d w : α → ℂ) (hsmall : small M = small N) (hd : M none none = N none none)
    (hedge : ∀ i j, M (some i) none * M none (some j) - N (some i) none * N none (some j) =
      (d i - d j) * small M i j + (if i = j then w j else 0)) :
    im s M - im s N = eps s * ∑ j, w j * im s (minor (small M) j) := by
  rw [im_border, im_border, ← hsmall, ← hd, ← sum_sub_distrib]
  conv_rhs => simp only [im_minor, mul_sum]
  rw [sum_comm]
  -- Collect terms for each old permutation.
  unfold eps
  apply Finset.sum_congr rfl; intro σ _
  rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sub_mul, hedge, add_mul, mul_assoc, restore, sum_add_distrib,
    ← sum_mul, sum_sub_distrib, Equiv.sum_comp σ d, sub_self, zero_mul, zero_add]
  rw [mul_left_comm, mul_sum, mul_sum]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> ring

-- The three - point identity for the off - diagonal Cayley kernel.
private structure Good (K : Matrix α α ℂ) : Prop where
  skew : ∀ i j, K i j = -K j i
  triple : ∀ i a j, i ≠ a → a ≠ j → i ≠ j → K i a * K a j = (K i a + K a j) * K i j - 1

omit [DecidableEq α] [Fintype α] in
private lemma Good.diag {K : Matrix α α ℂ} (h : Good K) (i) : K i i = 0 := by
  linear_combination (norm := ring_nf) (h.skew i i) / 2

omit [DecidableEq α] [Fintype α] in
private lemma Good.sub {K : Matrix α α ℂ} (h : Good K) {ι : Type} (f : ι → α)
    (hf : Function.Injective f) : Good (K.submatrix f f) :=
  ⟨fun i j => h.skew (f i) (f j), fun i a j hi ha hj =>
    h.triple (f i) (f a) (f j) (hf.ne hi) (hf.ne ha) (hf.ne hj)⟩

private def kern (s : Bool) (K : Matrix α α ℂ) : Matrix α α ℂ := fun i j =>
  K i j + (if i = j then 1 else 0) - (if s then 1 else 0)

omit [Fintype α] [Fintype β] in
private lemma kern_sub (s : Bool) (K : Matrix α α ℂ) (f : β → α) (hf : Function.Injective f) :
    (kern s K).submatrix f f = kern s (K.submatrix f f) := by
  ext i j; simp [kern, hf.eq_iff]

private def del (K : Matrix α α ℂ) (a : α) (j : {k // k ≠ a}) := minor (minor K a) j

private lemma delta_at (s : Bool) {K L : Matrix α α ℂ} (hK : Good K) (hL : Good L)
    (a : α) (h : ∀ i j, i ≠ a → j ≠ a → K i j = L i j) :
    im s (kern s K) - im s (kern s L) = eps s * ∑ j : {k // k ≠ a},
      (L j a ^ 2 - K j a ^ 2) * im s (kern s (del K a j)) := by
  let e := Equiv.optionSubtypeNe a
  let M := (kern s K).submatrix e e
  let N := (kern s L).submatrix e e
  rw [← im_congr s (kern s K) e, ← im_congr s (kern s L) e]
  have hs : small M = small N := by
    ext i j; simp [M, N, small, e, kern, h i j i.property j.property]
  have hd : M none none = N none none := by simp [M, N, e, kern, hK.diag, hL.diag]
  let d (i : {k // k ≠ a}) := K i a - L i a
  let w (i : {k // k ≠ a}) := L i a ^ 2 - K i a ^ 2
  have hp (i j : {k // k ≠ a}) :
      M (some i) none * M none (some j) - N (some i) none * N none (some j) =
        (d i - d j) * small M i j + if i = j then w j else 0 := by
    change (K i a + (if (i : α) = a then 1 else 0) - _) *
      (K a j + (if a = (j : α) then 1 else 0) - _) -
      (L i a + (if (i : α) = a then 1 else 0) - _) *
      (L a j + (if a = (j : α) then 1 else 0) - _) =
      ((K i a - L i a) - (K j a - L j a)) *
      (K i j + (if (i : α) = j then 1 else 0) - _) +
      (if i = j then L j a ^ 2 - K j a ^ 2 else 0)
    simp only [i.property, Ne.symm j.property, ↓reduceIte, add_zero]
    by_cases hij : i = j
    · subst j
      rw [hK.skew a i, hL.skew a i]; cases s <;> simp <;> ring
    · have hij' : (i : α) ≠ j := Subtype.val_injective.ne hij
      simp only [ite_eq_right hij, ite_eq_right hij', add_zero]
      have tK := hK.triple i a j i.property (Ne.symm j.property) hij'
      have tL := hL.triple i a j i.property (Ne.symm j.property) hij'
      rw [← h i j i.property j.property] at tL
      rw [hK.skew a j] at tK ⊢; rw [hL.skew a j] at tL ⊢
      cases s <;> simp <;> linear_combination tK - tL
  have hminor (j : {k // k ≠ a}) : minor (small M) j = kern s (del K a j) := by
    ext i l
    simp [minor, small, M, e, kern, del, Subtype.val_inj]
  simpa only [hminor] using im_change s M N d w hs hd hp

private noncomputable def gap (n : ℕ) (K : Matrix α α ℂ) : ℂ :=
  im false (kern false K) - (-1) ^ n * im true (kern true K)

-- Replace one row and its opposite column by signs, keeping the three - point identity.
private def freeze (a : α) (K : Matrix α α ℂ) : Matrix α α ℂ := fun i j =>
  if i = a then (if j = a then 0 else 1) else if j = a then -1 else K i j

omit [Fintype α] in
private lemma Good.freeze {K : Matrix α α ℂ} (h : Good K) (a : α) : Good (freeze a K) := by
  constructor
  · intro i j; unfold PermanentAtRoots.freeze
    split_ifs <;> first | exact h.skew i j | norm_num
  · intro i b j hib hbj hij; unfold PermanentAtRoots.freeze
    split_ifs <;> first
    | exact h.triple i b j hib hbj hij
    | (exfalso; grind)
    | ring

private lemma gap_freeze {n : ℕ} {K : Matrix α α ℂ} (h : Good K) (a : α)
    (ih : ∀ j : {k // k ≠ a}, gap n (del K a j) = 0) :
    gap (n + 1) K = gap (n + 1) (freeze a K) := by
  have he i j (hi : i ≠ a) (hj : j ≠ a) : K i j = freeze a K i j := by simp [freeze, hi, hj]
  have hf := h.freeze a
  have hp := delta_at false h hf a he
  have ht := delta_at true h hf a he
  simp only [eps, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hp ht
  have hi (j : {k // k ≠ a}) := sub_eq_zero.mp (ih j : gap n _ = 0)
  simp only [hi, mul_left_comm (_ ^ 2 - _ ^ 2) ((-1 : ℂ) ^ n), ← mul_sum] at hp
  unfold gap; rw [pow_succ]; linear_combination hp + (-1 : ℂ) ^ n * ht

-- Unsigned and signed permutation sums recover the permanent and determinant.
private lemma im_false (M : Matrix α α ℂ) : im false M = M.permanent := by simp [im, wt, permanent]
private lemma im_true (M : Matrix α α ℂ) : im true M = M.det := by simp [im, wt, det_apply']

private def stepK (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := fun i j =>
  if i < j then 1 else if i = j then 0 else -1

private lemma good_step (m : ℕ) : Good (stepK m) := by
  constructor
  · intro i j; unfold stepK; split_ifs <;> first | (exfalso; omega) | norm_num
  · intro i a j hi ha hj; unfold stepK; split_ifs <;> first | (exfalso; omega) | norm_num

-- A cyclic row shift turns the step matrix into its transpose with an odd number of
-- row sign changes. Its permanent therefore vanishes.
private lemma gap_step (n : ℕ) : gap (n + 1) (stepK (2 * n + 1 + 1)) = 0 := by
  let k := 2 * n + 1
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun i j => if i ≤ j then 1 else -1
  have ha : kern false (stepK (k + 1)) = A := by
    ext i j; simp only [A, kern, stepK]; split_ifs <;> first | (exfalso; omega) | norm_num
  have hd : (kern true (stepK (k + 1))).det = 0 := by
    apply det_eq_zero_of_column_eq_zero (Fin.last k)
    intro i
    simp only [kern, stepK]
    split_ifs <;> first | (exfalso; have := Fin.le_last i; omega) | norm_num
  let d (i : Fin (k + 1)) : ℂ := if i = Fin.last k then 1 else -1
  have hr (i j : Fin (k + 1)) : A (finRotate _ i) j = d i * A j i := by
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp [A, d, Fin.le_last]
    · rw [show finRotate _ l.castSucc = l.succ from finRotate_of_lt l.isLt]
      simp only [A, d, Fin.castSucc_ne_last, ↓reduceIte, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | (exfalso; omega) | norm_num
  have hdp : (∏ i, d i) = -1 := by
    rw [Fin.prod_univ_castSucc]; simp [d, k, pow_add, pow_mul]
  have hp : A.permanent = -A.permanent := calc
    A.permanent = (A.submatrix (finRotate _) id).permanent := (permanent_permute_cols ..).symm
    _ = -(Aᵀ.permanent) := by
      simp only [permanent, submatrix_apply, id_eq, hr, prod_mul_distrib]
      simp_rw [Equiv.prod_comp _ d, hdp, neg_one_mul, transpose_apply, sum_neg_distrib]
    _ = -A.permanent := by rw [permanent_transpose]
  change im false (kern false (stepK (k + 1))) - _ * im true (kern true (stepK (k + 1))) = 0
  rw [ha, im_false, im_true, hd]; linear_combination hp / 2

-- Induct on pairs of vertices. After freezing every vertex the difference is independent
-- of the initial kernel, so it suffices to use the ordered sign matrix.
private lemma gap_eq_zero (n : ℕ) : ∀ {ι : Type} [DecidableEq ι] [Fintype ι],
    Fintype.card ι = 2 * n → ∀ K : Matrix ι ι ℂ, Good K → gap n K = 0 := by
  induction n with
  | zero =>
    intro ι _ _ hc K _
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by simpa using hc)
    simp [gap, im, wt]
  | succ n ih =>
    intro ι _ _ hc K hK
    have same (X : Matrix ι ι ℂ) (hX : Good X) (a : ι) :
        gap (n + 1) X = gap (n + 1) (freeze a X) := by
      apply gap_freeze hX
      intro j
      apply ih
      · simp [Fintype.card_subtype_compl, hc]; omega
      · exact (hX.sub _ Subtype.val_injective).sub _ Subtype.val_injective
    have eqv (S : Finset ι) (X Y : Matrix ι ι ℂ) (hx : Good X) (hy : Good Y)
        (h : ∀ i j, i ∉ S → X i j = Y i j) : gap (n + 1) X = gap (n + 1) Y := by
      induction S using Finset.induction_on generalizing X Y with
      | empty => congr 1; ext i j; exact h i j (notMem_empty _)
      | insert a S ha step =>
        rw [same X hx a, same Y hy a]; apply step _ _ (hx.freeze a) (hy.freeze a)
        intro i j hi; by_cases hia : i = a <;> by_cases hja : j = a <;>
          simp only [freeze, hia, hja, ↓reduceIte]
        exact h i j (by simp [hia, hi])
    let e := Fintype.equivFinOfCardEq (show Fintype.card ι = 2 * n + 1 + 1 by omega)
    let Y := (stepK (2 * n + 1 + 1)).submatrix e e
    rw [eqv univ K Y hK ((good_step _).sub _ e.injective) (by simp)]
    simpa only [gap, Y, ← kern_sub _ _ _ e.injective, im_congr] using gap_step n

private lemma geom_zero {m : ℕ} {r : ℂ} (hm : r ^ m = 1) (hr : r ≠ 1) :
    ∑ k ∈ range m, r ^ k = 0 := by
  exact (mul_eq_zero.mp (by simpa [hm] using geom_sum_mul r m)).resolve_right (sub_ne_zero.mpr hr)

private lemma weighted_sum {m : ℕ} {r : ℂ} (hm : r ^ m = 1) (hr : r ≠ 1) :
    ∑ k ∈ range m, ((2 * (k : ℂ) - (m - 1)) * r ^ k) = 2 * m / (r - 1) := by
  have h := sum_range_sub (fun k : ℕ => (k : ℂ) * r ^ k) m
  simp only [Nat.cast_zero, zero_mul, sub_zero, hm, mul_one] at h
  have h' (k : ℕ) : ((k + 1 : ℕ) : ℂ) * r ^ (k + 1) - k * r ^ k =
      (k * r ^ k) * (r - 1) + r * r ^ k := by push_cast; rw [pow_succ]; ring
  simp_rw [h', sum_add_distrib, ← sum_mul, ← mul_sum, geom_zero hm hr, mul_zero, add_zero] at h
  simp_rw [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, geom_zero hm hr, mul_zero, sub_zero]
  apply (eq_div_iff (sub_ne_zero.mpr hr)).mpr
  linear_combination 2 * h

private lemma sum_weights (m : ℕ) : ∑ k ∈ range m, (2 * (k : ℂ) - ((m : ℂ) - 1)) = 0 := by
  have h (m : ℕ) : ∑ k ∈ range m, 2 * (k : ℂ) = (m : ℂ) * (m - 1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  simp [sum_sub_distrib, h]; ring

private lemma root_ratio {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (i j : Fin m) :
    (ζ ^ j.val / ζ ^ i.val) ^ m = 1 := by
  rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j.val m, Nat.mul_comm i.val m, pow_mul, pow_mul,
    hζ.pow_eq_one, one_pow, one_pow, div_one]

private lemma diff_ne {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {i j : Fin m} (h : i ≠ j) :
    ζ ^ j.val / ζ ^ i.val ≠ 1 := by
  have hz := hζ.ne_zero (Nat.ne_zero_of_lt i.isLt)
  intro he
  exact h (Fin.ext (hζ.pow_inj i.isLt j.isLt ((div_eq_one_iff_eq (pow_ne_zero _ hz)).mp he).symm))

private noncomputable def multK (ζ : ℂ) {m : ℕ} : Matrix (Fin m) (Fin m) ℂ := fun i j =>
  if i = j then 0 else 2 / (ζ ^ j.val / ζ ^ i.val - 1)

-- Diagonalize using two inverse finite Fourier matrices.
private lemma det_multK {m : ℕ} (hm : m ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    (multK ζ : Matrix (Fin m) (Fin m) ℂ).det =
      ∏ k ∈ range m, (2 * (k : ℂ) - ((m : ℂ) - 1)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hz := hζ.ne_zero hm
  let V : Matrix (Fin m) (Fin m) ℂ := fun i k => (ζ ^ i.val)⁻¹ ^ k.val
  let W : Matrix (Fin m) (Fin m) ℂ := fun k j => (ζ ^ j.val) ^ k.val / (m : ℂ)
  let u (k : Fin m) : ℂ := 2 * k.val - ((m : ℂ) - 1)
  have hterm (i j k : Fin m) : V i k * W k j = (ζ ^ j.val / ζ ^ i.val) ^ k.val / m := by
    simp [V, W, mul_pow, div_eq_mul_inv, mul_left_comm, mul_assoc]
  have hvw : V * W = 1 := by
    ext i j
    rw [Matrix.mul_apply]; simp_rw [hterm, ← Finset.sum_div, Fin.sum_univ_eq_sum_range]
    by_cases h : i = j
    · subst j; simp [pow_ne_zero _ hz, hm']
    · simp [h, geom_zero (root_ratio hζ i j) (diff_ne hζ h)]
  have hspec : V * Matrix.diagonal u * W = multK ζ := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [mul_diagonal, mul_assoc, mul_left_comm (V i _) (u _), hterm]
    simp only [u, ← mul_div_assoc, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ => (2 * (k : ℂ) - ((m : ℂ) - 1)) * (ζ ^ j.val / ζ ^ i.val) ^ k)]
    by_cases h : i = j
    · subst j
      simp only [div_self (pow_ne_zero _ hz), one_pow, mul_one, sum_weights, zero_div,
        multK, eq_self, ite_true]
    · rw [weighted_sum (root_ratio hζ i j) (diff_ne hζ h)]
      simp [multK, h]; field_simp
  have hv : V.det * W.det = 1 := by rw [← det_mul, hvw, det_one]
  rw [← hspec, det_mul, det_mul, mul_right_comm, hv, one_mul, det_diagonal]
  exact Fin.prod_univ_eq_prod_range (fun k : ℕ => 2 * (k : ℂ) - ((m : ℂ) - 1)) m

private lemma prod_weights (n : ℕ) :
    ∏ k ∈ range (2 * n), (2 * (k : ℂ) - (((2 * n : ℕ) : ℂ) - 1)) =
      (-1 : ℂ) ^ n * (∏ j ∈ range n, (2 * (j : ℂ) + 1)) ^ 2 := by
  rw [show 2 * n = n + n by omega, prod_range_add]
  have hfirst : (∏ k ∈ range n, (2 * (k : ℂ) - (((n + n : ℕ) : ℂ) - 1))) =
      (-1 : ℂ) ^ n * ∏ j ∈ range n, (2 * (j : ℂ) + 1) := by
    rw [← prod_range_reflect (fun k => 2 * (k : ℂ) - (((n + n : ℕ) : ℂ) - 1))]
    rw [show (-1 : ℂ) ^ n = ∏ _ ∈ range n, (-1 : ℂ) by simp, ← prod_mul_distrib]
    apply prod_congr rfl; intro j hj
    have hj' := mem_range.mp hj
    rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  rw [hfirst]; simp only [Nat.cast_add]; ring_nf

private noncomputable def cayley {m : ℕ} (x : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => (x j + x i) / (x j - x i)

private lemma good_cayley {m : ℕ} {x : Fin m → ℂ} (hx : Function.Injective x) :
    Good (cayley x) := by
  constructor
  · intro i j; simp only [cayley]; rw [← neg_sub (x j) (x i), div_neg, add_comm]
    ring
  · intro i a j hia haj hij
    have h₁ := sub_ne_zero.mpr (hx.ne hia.symm)
    have h₂ := sub_ne_zero.mpr (hx.ne haj.symm)
    have h₃ := sub_ne_zero.mpr (hx.ne hij.symm)
    simp only [cayley]; field_simp; ring

end PermanentAtRoots

open PermanentAtRoots Finset Matrix
namespace MathlibExt.NumberTheory.OeisA001818Wanted

/-- **Permanent at an even-order root of unity.** For $n\ge 1$ and any primitive complex
$2n$-th root $\zeta$, the matrix with diagonal $1$ and off-diagonal entries
$(1+\zeta^{i-j})/(1-\zeta^{i-j})$ has permanent $((2n-1)!!)^2$.
Indices run over $0,\dots,2n-1$ with integer exponents $i-j$; the source uses $1,\dots,2n$, and
the entries depend only on $i-j$.

Source: Y.-F. She, Z.-W. Sun and W. Xia, *A novel permanent
identity with applications*, arXiv:2208.12167v2, Theorem 1.3(ii), equation (1.9); conjectured
by Sun (OEIS A001818). -/
public theorem conjecture1_holds : conjecture1 := by
  intro n hn ζ hζ
  let m := 2 * n
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hz := hζ.ne_zero hm
  let x (i : Fin m) : ℂ := ζ ^ i.val
  have hx : Function.Injective x := fun i j h => Fin.ext (hζ.pow_inj i.isLt j.isLt h)
  have hg := gap_eq_zero n (show Fintype.card (Fin m) = 2 * n by simp [m]) _ (good_cayley hx)
  rw [gap, im_false, im_true, sub_eq_zero] at hg
  have hA : (fun i j : Fin m => if i = j then (1 : ℂ) else
      (1 + ζ ^ (i.val - j.val : ℤ)) / (1 - ζ ^ (i.val - j.val : ℤ))) = kern false (cayley x) := by
    ext i j
    simp only [kern, cayley, x, zpow_sub₀ hz, zpow_natCast]
    by_cases h : i = j
    · simp [h]
    · have hij := hx.ne (Ne.symm h)
      change ζ ^ j.val ≠ ζ ^ i.val at hij
      simp [h]; field_simp [sub_ne_zero.mpr hij, pow_ne_zero _ hz]
  have hB : kern true (cayley x) = multK ζ := by
    ext i j; simp only [kern, cayley, x, multK]
    by_cases h : i = j
    · simp [h]
    · have hij := hx.ne (Ne.symm h)
      change ζ ^ j.val ≠ ζ ^ i.val at hij
      simp [h]; field_simp [sub_ne_zero.mpr hij, pow_ne_zero _ hz]; ring
  rw [hA, hg, hB, det_multK hm hζ, prod_weights]
  simp [a, ← mul_assoc, ← mul_pow]

end MathlibExt.NumberTheory.OeisA001818Wanted
