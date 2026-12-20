/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoQuasiShuffle
import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Bradley–Zhao duality

Represent an index by its summands grouped by largest summation variable. The two operations
on these sequences are raising the first entry and prepending a one. A symmetric kernel built
from finite q-Pochhammer symbols makes the operations adjoint in each fixed degree. Summation
by parts leaves a boundary term, but its order is strictly larger than the degree in question.
Transferring whole blocks across the pairing reverses their order and swaps their lengths.
-/

open PowerSeries Finset MathlibExt

namespace MetaMathlibExt

/-- **Block index of a list of pairs.** The block index of a list
$[(a_1, b_1), \dots, (a_r, b_r)]$ of pairs of natural numbers is the index
$(a_1 + 1, \{1\}^{b_1 - 1}, \dots, a_r + 1, \{1\}^{b_r - 1})$, where $\{1\}^n$ stands for $n$
consecutive entries equal to $1$ and $b_j - 1$ is truncated at $0$.

When all $a_j, b_j \ge 1$ this is an admissible index; it corresponds to the word
$x^{a_1} y^{b_1} \cdots x^{a_r} y^{b_r}$ of the space $\mathfrak{h}^0$ of admissible words in
the letters $x, y$, and the duality $\tau$, the anti-automorphism of
$\mathbb{Q}\langle x, y \rangle$ exchanging $x$ and $y$, maps this word to the word of the block
index of $[(b_r, a_r), \dots, (b_1, a_1)]$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 6 and Theorem 7 (BZ duality), index notation. -/
@[expose] public def bzBlockIndex (ab : List (ℕ × ℕ)) : List ℕ :=
  (ab.map fun p => (p.1 + 1) :: List.replicate (p.2 - 1) 1).flatten

noncomputable section

local notation "D" => (fun n : ℕ => (1 - (X : ℚ⟦X⟧) ^ n)⁻¹)
local notation "R" => (fun n : ℕ => (X : ℚ⟦X⟧) ^ n * D n)

private def bzRaise (f : ℕ → ℚ⟦X⟧) (m : ℕ) := R m * f m

private def bzPrepend (f : ℕ → ℚ⟦X⟧) (n : ℕ) := D n * ∑ j ∈ range n, f j

private def bzKernel (m n : ℕ) : ℚ⟦X⟧ :=
  X ^ (m * n) * qPochFin X m * qPochFin X n * (qPochFin X (m + n))⁻¹

private lemma bzKernel_symm (m n : ℕ) : bzKernel m n = bzKernel n m := by
  unfold bzKernel
  rw [Nat.mul_comm m n, Nat.add_comm m n, mul_right_comm (X ^ (n * m))]

private lemma bzKernel_zero (m : ℕ) : bzKernel m 0 = 1 := by
  simp only [bzKernel, Nat.mul_zero, pow_zero, one_mul, qPochFin_zero, mul_one, Nat.add_zero]
  exact PowerSeries.mul_inv_cancel _ (by simp [qPochFin, map_prod])

-- The discrete difference of a row of the kernel supplies the weight for prepending a one.
private lemma bzKernel_step {m : ℕ} (hm : 0 < m) (n : ℕ) :
    R m * bzKernel m n = (D (n + 1) + R m) * bzKernel m (n + 1) := by
  have hnext : bzKernel m (n + 1) =
      bzKernel m n * X ^ m * (1 - X ^ (n + 1)) * D (m + n + 1) := by
    unfold bzKernel
    rw [Nat.mul_succ, pow_add, ← Nat.add_assoc, qPochFin_succ, qPochFin_succ,
      PowerSeries.mul_inv_rev]
    ring
  have hfactor : (D (n + 1) + R m) * (1 - X ^ (n + 1)) = D m * (1 - X ^ (m + n + 1)) := by
    rw [add_mul, PowerSeries.inv_mul_cancel _ (by simp), Nat.add_assoc, pow_add X m]
    calc
      _ = D m * (1 - X ^ m) + R m * (1 - X ^ (n + 1)) := by
        rw [PowerSeries.inv_mul_cancel _ (by simp [hm.ne'])]
      _ = _ := by ring
  rw [hnext]
  calc
    _ = bzKernel m n * X ^ m * D m * ((1 - X ^ (m + n + 1)) * D (m + n + 1)) := by
      rw [PowerSeries.mul_inv_cancel _ (by simp), mul_one]
      ring
    _ = bzKernel m n * X ^ m * ((D (n + 1) + R m) * (1 - X ^ (n + 1))) * D (m + n + 1) := by
      rw [hfactor]
      ring
    _ = _ := by ring

private lemma bzKernel_sum {m : ℕ} (hm : 0 < m) (g : ℕ → ℚ⟦X⟧) (N : ℕ) :
    R m * (∑ n ∈ range (N + 1), bzKernel m n * g n) =
      (∑ n ∈ range (N + 1), bzKernel m n * bzPrepend g n) +
        R m * bzKernel m N * ∑ n ∈ range (N + 1), g n := by
  induction N with
  | zero => simp [bzPrepend, mul_assoc]
  | succ N ih =>
    rw [sum_range_succ _ (N + 1), sum_range_succ _ (N + 1), sum_range_succ g (N + 1),
      mul_add, ih, bzKernel_step hm N, bzPrepend]
    ring

private def bzPair (N : ℕ) (f g : ℕ → ℚ⟦X⟧) : ℚ :=
  coeff N (∑ m ∈ range (N + 1), f m * ∑ n ∈ range (N + 1), bzKernel m n * g n)

private lemma bzPair_symm (N : ℕ) (f g : ℕ → ℚ⟦X⟧) : bzPair N f g = bzPair N g f := by
  unfold bzPair
  simp only [mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  rw [bzKernel_symm m n]
  ring

private lemma bzPair_raise (N : ℕ) (f g : ℕ → ℚ⟦X⟧) (hf : f 0 = 0) :
    bzPair N (bzRaise f) g = bzPair N f (bzPrepend g) := by
  unfold bzPair
  rw [map_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : m = 0
  · simp [bzRaise, hm, hf]
  rw [bzRaise, mul_comm (R m), mul_assoc, bzKernel_sum (Nat.pos_of_ne_zero hm),
    mul_add, map_add, add_eq_left]
  have h : N < m + m * N := by
    have := Nat.mul_le_mul_right N (Nat.pos_of_ne_zero hm)
    omega
  let t := qPochFin (X : ℚ⟦X⟧) m * qPochFin X N * (qPochFin X (m + N))⁻¹
  have he : R m * bzKernel m N = X ^ (m + m * N) * (D m * t) := by
    unfold bzKernel t
    rw [pow_add]
    ring
  rw [he, mul_assoc (X ^ _), mul_left_comm (f m), coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

private lemma bzRaise_iterate (a : ℕ) (f : ℕ → ℚ⟦X⟧) (m : ℕ) :
    (bzRaise^[a] f) m = (R m) ^ a * f m := by
  induction a with
  | zero => simp
  | succ a ih => rw [Function.iterate_succ_apply', bzRaise, ih, pow_succ', ← mul_assoc]

private lemma bzPrepend_zero {b : ℕ} (hb : 1 ≤ b) (f : ℕ → ℚ⟦X⟧) :
    (bzPrepend^[b] f) 0 = 0 := by
  cases b with
  | zero => omega
  | succ b => simp [Function.iterate_succ_apply', bzPrepend]

private lemma bzPair_iterate (N a : ℕ) (f g : ℕ → ℚ⟦X⟧) (hf : f 0 = 0) :
    bzPair N (bzRaise^[a] f) g = bzPair N f (bzPrepend^[a] g) := by
  induction a generalizing g with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', bzPair_raise N _ _ (by rw [bzRaise_iterate, hf, mul_zero]),
      ih, Function.iterate_succ_apply]

-- A block can be transferred even when either input is the empty index: both runs have
-- positive length, so the sequence being raised has no mass at zero in either transfer.
private lemma bzPair_block (N a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (f g : ℕ → ℚ⟦X⟧) :
    bzPair N (bzRaise^[a] (bzPrepend^[b] f)) g =
      bzPair N f (bzRaise^[b] (bzPrepend^[a] g)) := by
  rw [bzPair_iterate N a _ _ (bzPrepend_zero hb f), bzPair_symm N f,
    bzPair_iterate N b _ _ (bzPrepend_zero ha g), bzPair_symm]

-- The empty index is represented by a unit mass at zero. For a nonempty index the term
-- at zero is excluded, exactly as in the open interval in `qMZVPartial_cons`.
private def bzSummand : List ℕ → ℕ → ℚ⟦X⟧
  | [], m => if m = 0 then 1 else 0
  | k :: w, m => if m = 0 then 0 else
      (X ^ m) ^ (k - 1) * (D m) ^ k * qMZVPartial (w.map fun j => (j, Polynomial.X ^ (j - 1))) m

private lemma bzSummand_sum (w : List ℕ) {M : ℕ} (hM : 0 < M) :
    ∑ m ∈ range M, bzSummand w m = qMZVPartial (w.map fun j => (j, Polynomial.X ^ (j - 1))) M := by
  cases w with
  | nil => simp [bzSummand, hM, qMZVPartial_nil]
  | cons k w =>
    rw [List.map_cons, qMZVPartial_cons]
    have hs : Ioo 0 M ⊆ range M := fun i hi => mem_range.mpr (mem_Ioo.mp hi).2
    rw [← sum_subset hs (f := bzSummand (k :: w)) (by
      intro i hi hi'
      have : i = 0 := by simp only [mem_range, mem_Ioo] at hi hi'; omega
      simp [bzSummand, this])]
    refine sum_congr rfl fun m hm => ?_
    simp [bzSummand, (mem_Ioo.mp hm).1.ne']

private lemma bzSummand_cons (a : ℕ) (w : List ℕ) :
    bzSummand ((a + 1) :: w) = bzRaise^[a] (bzPrepend (bzSummand w)) := by
  funext m
  rw [bzRaise_iterate, bzPrepend]
  by_cases hm : m = 0
  · simp [hm, bzSummand]
  rw [bzSummand_sum w (Nat.pos_of_ne_zero hm), bzSummand, ite_eq_right hm,
    Nat.add_sub_cancel, mul_pow, pow_succ]
  ring

private lemma bzSummand_block (a b : ℕ) (hb : 1 ≤ b) (w : List ℕ) :
    bzSummand ((a + 1) :: (List.replicate (b - 1) 1 ++ w)) =
      bzRaise^[a] (bzPrepend^[b] (bzSummand w)) := by
  have ones (k : ℕ) : bzSummand (List.replicate k 1 ++ w) = bzPrepend^[k] (bzSummand w) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, bzSummand_cons 0, Function.iterate_zero_apply,
        ih, Function.iterate_succ_apply']
  rw [bzSummand_cons, ones, ← Function.iterate_succ_apply' bzPrepend, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hb]

private lemma bzPair_dual (N : ℕ) (ab : List (ℕ × ℕ)) (hab : ∀ p ∈ ab, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (w : List ℕ) :
    bzPair N (bzSummand (bzBlockIndex ab)) (bzSummand w) =
      bzPair N (bzSummand []) (bzSummand (bzBlockIndex (ab.reverse.map Prod.swap) ++ w)) := by
  induction ab generalizing w with
  | nil => rfl
  | cons p ab ih =>
    obtain ⟨a, b⟩ := p
    have ⟨ha, hb⟩ : 1 ≤ a ∧ 1 ≤ b := hab (a, b) List.mem_cons_self
    have ht : ∀ p ∈ ab, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp => hab p (List.mem_cons_of_mem _ hp)
    have hcons : bzBlockIndex ((a, b) :: ab) =
        (a + 1) :: (List.replicate (b - 1) 1 ++ bzBlockIndex ab) := rfl
    rw [hcons, bzSummand_block a b hb, bzPair_block N a b ha hb,
      ← bzSummand_block b a ha w, ih ht]
    simp [bzBlockIndex]

private lemma bzPair_empty (N : ℕ) (w : List ℕ) :
    bzPair N (bzSummand w) (bzSummand []) = coeff N (bzQMZV w) := by
  unfold bzPair
  have hzero (m : ℕ) : bzSummand [] m = if m = 0 then 1 else 0 := rfl
  simp only [hzero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, Nat.zero_lt_succ,
    ↓reduceIte, bzKernel_zero]
  rw [bzSummand_sum w (Nat.succ_pos N)]
  cases w with
  | nil => rfl
  | cons k w => simp only [bzQMZV, List.map_cons, qMZV, coeff_mk, qMZVPartial_cons]

end

/-- **Bradley–Zhao duality for q-multiple zeta values.** For every $r \ge 0$ and all natural
numbers $a_1, b_1, \dots, a_r, b_r \ge 1$, the Bradley–Zhao q-multiple zeta values satisfy

$$\zeta_q^{BZ}(a_1 + 1, \{1\}^{b_1 - 1}, \dots, a_r + 1, \{1\}^{b_r - 1}) =
\zeta_q^{BZ}(b_r + 1, \{1\}^{a_r - 1}, \dots, b_1 + 1, \{1\}^{a_1 - 1}),$$

where $\{1\}^n$ stands for $n$ consecutive entries equal to $1$.

In terms of words this is $\zeta_q^{BZ} \circ \tau = \zeta_q^{BZ}$ on the space $\mathfrak{h}^0$ of
admissible words, where $\tau$ is the anti-automorphism of $\mathbb{Q}\langle x, y \rangle$
exchanging $x$ and $y$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 7 (BZ duality, Bradley; Seki–Yamamoto)
(`integers-2024-A6-thm-7`). -/
public theorem bzQMZV_bzBlockIndex_dual (ab : List (ℕ × ℕ))
    (hab : ∀ p ∈ ab, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    bzQMZV (bzBlockIndex ab) = bzQMZV (bzBlockIndex (ab.reverse.map Prod.swap)) := by
  ext N
  rw [← bzPair_empty, bzPair_dual N ab hab, List.append_nil, bzPair_symm, bzPair_empty]

end MetaMathlibExt
