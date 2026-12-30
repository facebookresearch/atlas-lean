/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoDuality
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
import MathlibExt.NumberTheory.QMultipleZetaValuesBzChainSumDual

/-!
# The q-Ohno relations

For a list of positive blocks and any fixed total increment, the sum of Bradley–Zhao
qMZVs over all distributions of that increment is unchanged by block duality.

## References

* [Benjamin Brindle, *A Unified Approach to qMZVs* (Theorem 8)][brindle2024qmzvs]
-/

open PowerSeries Finset

namespace MetaMathlibExt

namespace QOhno

open BZChain (denom ratio cancel_denom)

noncomputable section

-- The inner variable is q; the outer variable records the total increment.
private abbrev QSeries := ℚ⟦X⟧
private abbrev Series := PowerSeries QSeries
private abbrev const : QSeries →+* Series := PowerSeries.C
private abbrev q (m : ℕ) : Series := const ((X : QSeries) ^ m)

-- At a fixed largest part m, incrementing its index by one multiplies its weight by ratio m.
private def weight (m : ℕ) : Series := PowerSeries.mk fun i => denom m * ratio m ^ i

private lemma weight_cancel {m : ℕ} (hm : 0 < m) :
    (1 - (1 + X) * q m) * weight m = 1 := by
  have h : (1 - (1 + X) * q m) = const (1 - (X : QSeries) ^ m) - X * q m := by
    rw [map_sub, map_one]
    ring
  rw [h, sub_mul, mul_assoc]
  apply PowerSeries.ext
  intro i
  cases i with
  | zero =>
    rw [map_sub, coeff_C_mul, coeff_zero_X_mul, sub_zero]
    simpa [weight] using cancel_denom hm
  | succ i =>
    rw [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_C_mul]
    simp only [weight, coeff_mk, coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_eq_zero]
    rw [← mul_assoc, cancel_denom hm, one_mul, pow_succ', ratio, mul_assoc]

private def factor (n : ℕ) : Seriesˣ :=
  Units.mkOfMulEqOne _ _ (weight_cancel (Nat.succ_pos n))

-- At outer variable t, poch n is the product of 1 - (1+t)q^i for 1 ≤ i ≤ n.
private def poch (n : ℕ) : Seriesˣ := ∏ i ∈ range n, factor i

private def kernel (m n : ℕ) : Series := q (m * n) * ↑(poch m * poch n / poch (m + n))

private lemma kernel_symm (m n : ℕ) : kernel m n = kernel n m := by
  simp only [kernel, Nat.mul_comm m n, Nat.add_comm m n, mul_comm (poch m) (poch n)]

private lemma kernel_zero (m : ℕ) : kernel m 0 = 1 := by simp [kernel, poch, q]

-- Incrementing n introduces one new factor in both the numerator and the denominator.
private lemma kernel_succ (m n : ℕ) :
    kernel m (n + 1) * factor (m + n) = kernel m n * q m * factor n := by
  have hu : (poch m * poch (n + 1) / poch (m + (n + 1))) * factor (m + n) =
      (poch m * poch n / poch (m + n)) * factor n := by
    simp [poch, ← Nat.add_assoc, prod_range_succ, div_eq_mul_inv, mul_assoc, mul_left_comm,
      mul_comm]
  have hq : q (m * (n + 1)) = q (m * n) * q m := by rw [Nat.mul_succ, q, pow_add, map_mul]
  simp only [kernel, hq]
  rw [mul_assoc, ← Units.val_mul, hu, Units.val_mul]
  ring

private lemma kernel_step {m : ℕ} (hm : 0 < m) (n : ℕ) :
    const (ratio m) * kernel m n = (weight (n + 1) + const (ratio m)) * kernel m (n + 1) := by
  have ha : const (ratio m) * (1 - q m) = q m := by
    rw [← map_one const, ← map_sub, ← map_mul]
    congr 1
    rw [ratio, mul_assoc, mul_comm (denom m), cancel_denom hm, mul_one]
  have hf : const (ratio m) * (factor (m + n) : Series) =
      (weight (n + 1) + const (ratio m)) * q m * (factor n : Series) := by
    change _ * (1 - (1 + X) * q (m + n + 1)) = _ * _ * (1 - (1 + X) * q (n + 1))
    rw [show q (m + n + 1) = q m * q (n + 1) by rw [Nat.add_assoc, q, pow_add, map_mul]]
    linear_combination ha - q m * weight_cancel (Nat.succ_pos n)
  apply (factor (m + n)).mul_left_inj.mp
  rw [mul_assoc (weight _ + _), kernel_succ]
  linear_combination kernel m n * hf

private def raise (f : ℕ → Series) (m : ℕ) := const (ratio m) * f m
private def prepend (f : ℕ → Series) (n : ℕ) := weight n * ∑ j ∈ range n, f j

-- Adapted from bzKernel_sum in MultipleZeta/BradleyZhaoDuality.lean, with the increment variable.
private lemma kernel_sum {m : ℕ} (hm : 0 < m) (g : ℕ → Series) (N : ℕ) :
    const (ratio m) * (∑ n ∈ range (N + 1), kernel m n * g n) =
      (∑ n ∈ range (N + 1), kernel m n * prepend g n) +
        const (ratio m) * kernel m N * ∑ n ∈ range (N + 1), g n := by
  induction N with
  | zero => simp [prepend, mul_assoc]
  | succ N ih =>
    rw [sum_range_succ _ (N + 1), sum_range_succ _ (N + 1), sum_range_succ g (N + 1),
      mul_add, ih, kernel_step hm N, prepend]
    ring

-- Extract degree c in the increment variable and degree N in q.
private abbrev grade (N c : ℕ) : Series →+ ℚ :=
  (coeff N).toAddMonoidHom.comp (coeff c).toAddMonoidHom

private def pair (N c : ℕ) (f g : ℕ → Series) : ℚ :=
  grade N c (∑ m ∈ range (N + 1), f m * ∑ n ∈ range (N + 1), kernel m n * g n)

-- This exchanges the two finite sums as in bzPair_symm in MultipleZeta/BradleyZhaoDuality.lean.
private lemma pair_symm (N c : ℕ) (f g : ℕ → Series) : pair N c f g = pair N c g f := by
  unfold pair
  simp only [mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  rw [kernel_symm m n]
  ring

private lemma pair_raise (N c : ℕ) (f g : ℕ → Series) (hf : f 0 = 0) :
    pair N c (raise f) g = pair N c f (prepend g) := by
  unfold pair
  rw [map_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : m = 0
  · simp [raise, hm, hf]
  rw [raise, mul_comm (const (ratio m)), mul_assoc, kernel_sum (Nat.pos_of_ne_zero hm),
    mul_add, map_add, add_eq_left]
  -- The boundary term contains q^(m*(N+1)), beyond the cutoff N.
  have h : N < m + m * N := by
    have := Nat.mul_le_mul_right N (Nat.pos_of_ne_zero hm)
    omega
  let u := (poch m * poch N / poch (m + N) : Seriesˣ)
  have he : const (ratio m) * kernel m N = q (m + m * N) * (const (denom m) * u) := by
    simp only [kernel, ratio, q, pow_add, map_mul, u]
    ring
  rw [he, mul_assoc (q _), mul_left_comm (f m)]
  change coeff N (coeff c (const _ * _)) = 0
  rw [coeff_C_mul, coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

private lemma raise_iterate (a : ℕ) (f : ℕ → Series) (m : ℕ) :
    (raise^[a] f) m = const (ratio m ^ a) * f m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', raise, ih, pow_succ', ← mul_assoc, ← map_mul]

private lemma prepend_zero {b : ℕ} (hb : 1 ≤ b) (f : ℕ → Series) :
    (prepend^[b] f) 0 = 0 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  simp [Function.iterate_succ_apply', prepend]

private lemma pair_iterate (N c a : ℕ) (f g : ℕ → Series) (hf : f 0 = 0) :
    pair N c (raise^[a] f) g = pair N c f (prepend^[a] g) := by
  induction a generalizing g with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', pair_raise N c _ _ (by rw [raise_iterate, hf, mul_zero]),
      ih, Function.iterate_succ_apply]

-- Transfer both runs as in bzPair_block in MultipleZeta/BradleyZhaoDuality.lean.
private lemma pair_block (N c a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (f g : ℕ → Series) :
    pair N c (raise^[a] (prepend^[b] f)) g = pair N c f (raise^[b] (prepend^[a] g)) := by
  rw [pair_iterate N c a _ _ (prepend_zero hb f), pair_symm N c f,
    pair_iterate N c b _ _ (prepend_zero ha g), pair_symm]

-- A nonempty index is grouped by its largest summation variable; the empty one is a mass at 0.
private def summand : List ℕ → ℕ → Series
  | [], m => if m = 0 then 1 else 0
  | k :: w, m => (raise^[k - 1] (prepend (summand w))) m

private lemma summand_block (a b : ℕ) (hb : 1 ≤ b) (w : List ℕ) :
    summand ((a + 1) :: (List.replicate (b - 1) 1 ++ w)) =
      raise^[a] (prepend^[b] (summand w)) := by
  have ones (s : ℕ) : summand (List.replicate s 1 ++ w) = prepend^[s] (summand w) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply', ← ih]
      rfl
  change raise^[a] (prepend (summand (List.replicate (b - 1) 1 ++ w))) = _
  rw [ones, ← Function.iterate_succ_apply' prepend, Nat.succ_eq_add_one, Nat.sub_add_cancel hb]

private lemma pair_dual (N c : ℕ) (ab : List (ℕ × ℕ))
    (hab : ∀ p ∈ ab, 1 ≤ p.1 ∧ 1 ≤ p.2) (w : List ℕ) :
    pair N c (summand (bzBlockIndex ab)) (summand w) =
      pair N c (summand []) (summand (bzBlockIndex (ab.reverse.map Prod.swap) ++ w)) := by
  induction ab generalizing w with
  | nil => rfl
  | cons p ab ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨ha, hb⟩ := hab (a, b) List.mem_cons_self
    have hcons : bzBlockIndex ((a, b) :: ab) =
        (a + 1) :: (List.replicate (b - 1) 1 ++ bzBlockIndex ab) := rfl
    rw [hcons, summand_block a b hb, pair_block N c a b ha hb, ← summand_block b a ha w,
      ih (fun p hp => hab p (List.mem_cons_of_mem _ hp))]
    simp [bzBlockIndex]

-- Split off the first component of a tuple with prescribed total.
private lemma sum_tuple_succ {A : Type*} [AddCommMonoid A] (k c : ℕ)
    (f : (Fin (k + 1) → ℕ) → A) :
    ∑ x ∈ Finset.Nat.antidiagonalTuple (k + 1) c, f x =
      ∑ p ∈ antidiagonal c, ∑ y ∈ Finset.Nat.antidiagonalTuple k p.2, f (Fin.cons p.1 y) := by
  rw [sum_sigma']
  refine sum_nbij' (fun x => ⟨(x 0, ∑ i, Fin.tail x i), Fin.tail x⟩)
    (fun p => Fin.cons p.1.1 p.2) ?_ ?_ (fun x _ => Fin.cons_self_tail x) ?_ ?_
  · intro x hx
    exact mem_sigma.mpr ⟨mem_antidiagonal.mpr ((Fin.sum_univ_succ x).symm.trans
      (Finset.Nat.mem_antidiagonalTuple.mp hx)), Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩
  · rintro ⟨⟨a, b⟩, y⟩ hp
    obtain ⟨hp, hy⟩ := mem_sigma.mp hp
    apply Finset.Nat.mem_antidiagonalTuple.mpr
    rw [Fin.sum_cons, Finset.Nat.mem_antidiagonalTuple.mp hy]
    exact mem_antidiagonal.mp hp
  · rintro ⟨⟨a, b⟩, y⟩ hp
    have hy := Finset.Nat.mem_antidiagonalTuple.mp (mem_sigma.mp hp).2
    simp [Fin.tail, hy]
  · intro x _
    rw [Fin.cons_self_tail]

private abbrev shifted (w : List ℕ) (cs : Fin w.length → ℕ) :=
  List.zipWith (· + ·) w (List.ofFn cs)

private lemma bzPartial_succ_cons (a : ℕ) (w : List ℕ) (M : ℕ) :
    bzPartial ((a + 1) :: w) M =
      ∑ m ∈ Ioo 0 M, denom m * ratio m ^ a * bzPartial w m := by
  rw [bzPartial_cons]
  refine sum_congr rfl fun m _ => ?_
  simp only [Nat.add_sub_cancel, ratio, denom, mul_pow, pow_succ]
  ac_rfl

private def window (w : List ℕ) (M : ℕ) := ∑ m ∈ range M, summand w m

private lemma window_cons (a : ℕ) (w : List ℕ) (M : ℕ) :
    window ((a + 1) :: w) M = ∑ m ∈ Ioo 0 M, const (ratio m ^ a) * (weight m * window w m) := by
  have hs : Ioo 0 M ⊆ range M := fun _ hi => mem_range.mpr (mem_Ioo.mp hi).2
  unfold window
  rw [← sum_subset hs (f := summand ((a + 1) :: w)) (by
    intro m hm ho
    have h : m = 0 := by simp only [mem_range, mem_Ioo] at hm ho; omega
    simp [summand, raise_iterate, prepend, h])]
  exact sum_congr rfl fun m _ => raise_iterate a _ m

private lemma shifted_cutoff_cons (a : ℕ) (w : List ℕ) (c M : ℕ) :
    ∑ cs ∈ Finset.Nat.antidiagonalTuple ((a + 1) :: w).length c,
        bzPartial (shifted ((a + 1) :: w) cs) M =
      ∑ p ∈ antidiagonal c, ∑ m ∈ Ioo 0 M, denom m * ratio m ^ (a + p.1) *
        ∑ y ∈ Finset.Nat.antidiagonalTuple w.length p.2, bzPartial (shifted w y) m := by
  refine (sum_tuple_succ w.length c (fun cs => bzPartial (shifted ((a + 1) :: w) cs) M)).trans ?_
  refine sum_congr rfl fun p _ => ?_
  simp only [shifted, List.ofFn_cons, List.zipWith_cons_cons, Nat.add_right_comm a 1 p.1,
    bzPartial_succ_cons, mul_sum]
  rw [sum_comm]

-- The coefficient in the outer variable distributes the total increment among the letters.
private lemma coeff_window (w : List ℕ) (hw : ∀ k ∈ w, 1 ≤ k) (c M : ℕ) (hM : 0 < M) :
    coeff c (window w M) =
      ∑ cs ∈ Finset.Nat.antidiagonalTuple w.length c, bzPartial (shifted w cs) M := by
  induction w generalizing c M with
  | nil => cases c <;> simp [window, summand, hM, bzPartial, shifted, qMZVPartial_nil, coeff_one]
  | cons k w ih =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hw k List.mem_cons_self))
    rw [shifted_cutoff_cons, window_cons, map_sum, sum_comm (s := antidiagonal c)]
    refine sum_congr rfl fun m hm => ?_
    rw [coeff_C_mul, coeff_mul, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)) p.2 m (mem_Ioo.mp hm).1]
    simp only [weight, coeff_mk, pow_add]
    ring

private lemma blockIndex_pos (ab : List (ℕ × ℕ)) (k : ℕ) (hk : k ∈ bzBlockIndex ab) :
    1 ≤ k := by
  obtain ⟨l, hl, hk⟩ := List.mem_flatten.mp hk
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
  rcases List.mem_cons.mp hk with rfl | hk
  · omega
  · rw [List.eq_of_mem_replicate hk]

private lemma coeff_cutoff (w : List ℕ) (N : ℕ) :
    coeff N (bzPartial w (N + 1)) = coeff N (bzQMZV w) := by
  cases w with
  | nil => rfl
  | cons k w => simp only [bzPartial, bzQMZV, List.map_cons, qMZV, qMZVPartial_cons, coeff_mk]

private lemma pair_empty (ab : List (ℕ × ℕ)) (N c : ℕ) :
    pair N c (summand (bzBlockIndex ab)) (summand []) =
      coeff N (∑ cs ∈ Finset.Nat.antidiagonalTuple (bzBlockIndex ab).length c,
        bzQMZV (shifted (bzBlockIndex ab) cs)) := by
  unfold pair
  have hzero (n : ℕ) : summand [] n = if n = 0 then 1 else 0 := rfl
  simp only [hzero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, Nat.zero_lt_succ,
    ↓reduceIte, kernel_zero]
  change coeff N (coeff c (window (bzBlockIndex ab) (N + 1))) = _
  rw [coeff_window _ (blockIndex_pos ab) _ _ (Nat.succ_pos N), map_sum, map_sum]
  exact sum_congr rfl fun cs _ => coeff_cutoff _ N

end
end QOhno

open QOhno in
/-- **q-Ohno relations for Bradley–Zhao qMZVs.** Let $(a_1, b_1), \dots, (a_r, b_r)$ be pairs of
positive integers, write $\{1\}^{n}$ for $n$ repetitions of $1$, let
$\mathbf{k} = (a_1 + 1, \{1\}^{b_1 - 1}, \dots, a_r + 1, \{1\}^{b_r - 1})$ be the admissible
index they determine, of depth $\ell$, and let
$\mathbf{k}^\vee = (b_r + 1, \{1\}^{a_r - 1}, \dots, b_1 + 1, \{1\}^{a_1 - 1})$ be its dual, of
depth $\ell^\vee$. Then for every natural number $c$,
$\sum_{\mathbf{c}} \zeta_q^{\mathrm{BZ}}(\mathbf{k} + \mathbf{c}) =
\sum_{\mathbf{c}'} \zeta_q^{\mathrm{BZ}}(\mathbf{k}^\vee + \mathbf{c}')$, where $\mathbf{c}$ runs
over the tuples in $\mathbb{N}^{\ell}$ and $\mathbf{c}'$ over the tuples in $\mathbb{N}^{\ell^\vee}$
whose entries sum to $c$, and indices are added componentwise.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 8 (q-Ohno relations, Okuda–Takeyama)
(`integers-2024-A6-thm-8`). -/
public theorem sum_bzQMZV_add_eq_sum_bzQMZV_dual_add (ab : List (ℕ × ℕ))
    (hab : ∀ p ∈ ab, 1 ≤ p.1 ∧ 1 ≤ p.2) (c : ℕ) :
    ∑ cs ∈ Finset.Nat.antidiagonalTuple (bzBlockIndex ab).length c,
        bzQMZV (List.zipWith (· + ·) (bzBlockIndex ab) (List.ofFn cs)) =
      ∑ cs ∈ Finset.Nat.antidiagonalTuple
          (bzBlockIndex (ab.reverse.map Prod.swap)).length c,
        bzQMZV (List.zipWith (· + ·) (bzBlockIndex (ab.reverse.map Prod.swap)) (List.ofFn cs)) := by
  ext N
  rw [← pair_empty ab, pair_dual N c ab hab, List.append_nil, pair_symm, pair_empty]

end MetaMathlibExt
