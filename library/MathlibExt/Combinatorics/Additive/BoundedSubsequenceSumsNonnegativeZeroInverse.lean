/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Cast.SetInterval
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
public import MathlibExt.Combinatorics.Additive.BoundedSubsequenceSums
public import MathlibExt.Combinatorics.Additive.YangChen

/-!
# Equality for bounded subsequence sums with zero

Padding fixes the number of terms. When at least two terms are chosen and at least two
are left over, equality in the Yang–Chen bound forces nonadjacent gaps to agree, as well
as adjacent gaps meeting at a repeated term. With three gaps this can leave the middle gap
free; in that case the index sum still determines the sum of the terms.
-/

namespace MetaMathlibExt

open scoped Pointwise

namespace YangChen

private lemma image_eq_dilate_iff {m : ℕ} {a : Fin (m + 1) → ℤ} (ha : StrictMono a)
    {e : ℤ} (he : 0 < e) :
    Finset.univ.image a = e • Finset.Icc 0 (m : ℤ) ↔ a = fun i => e * i.val := by
  have hi : Finset.univ.image (fun i : Fin (m + 1) => (i.val : ℤ)) = Finset.Icc 0 (m : ℤ) := by
    change Finset.univ.image ((Nat.cast : ℕ → ℤ) ∘ (Fin.val : Fin (m + 1) → ℕ)) = _
    rw [← Finset.image_image, Finset.image_fin_univ, Nat.range_succ_eq_Icc_zero,
      ← Finset.coe_inj, Finset.coe_image, Finset.coe_Icc, Nat.image_cast_int_Icc,
      Nat.cast_zero, Finset.coe_Icc]
  have hm : StrictMono (fun i : Fin (m + 1) => e * i.val) :=
    fun i j hij => mul_lt_mul_of_pos_left (by exact_mod_cast hij) he
  rw [← hi, Finset.smul_finset_def, Finset.image_image, ← Finset.coe_inj,
    Fintype.coe_image_univ, Fintype.coe_image_univ]
  exact ha.range_inj_of_wellFoundedLT hm

-- Gap 0 can be compared directly with every gap except possibly gap 1. In the
-- progression cases, gap 1 connects to gap 0 directly or via a later gap.
private lemma card_eq_iff_dilate {m h : ℕ} (hm : 2 ≤ m) {a : Fin (m + 1) → ℤ}
    (ha : StrictMono a) (ha0 : a 0 = 0) {r : Fin (m + 1) → ℕ} (hr : ∀ i, 0 < r i)
    (hh : 2 ≤ h) (hcap : h + 2 ≤ ∑ i, r i)
    (hcase : 4 ≤ m ∨ 2 ≤ r ⟨1, by omega⟩ ∨ 3 ≤ m ∧ 2 ≤ r ⟨2, by omega⟩) :
    ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      ∃ e : ℤ, 0 < e ∧ Finset.univ.image a = e • Finset.Icc 0 (m : ℤ) := by
  constructor
  · intro hc
    let gap (i : Fin m) := a i.succ - a i.castSucc
    let z : Fin m := ⟨0, by omega⟩
    let o : Fin m := ⟨1, by omega⟩
    have compare (i j : Fin m) (hij : i.succ ≤ j.castSucc)
        (hover : i.succ = j.castSucc → 2 ≤ r j.castSucc) : gap i = gap j :=
      gap_eq_of_card_eq ha hr hh hcap hc rfl rfl hij hover
    have later (j : Fin m) (hj : 2 ≤ j.val) : gap z = gap j :=
      compare z j (by change 1 ≤ j.val; omega) (by simp [z, Fin.ext_iff]; omega)
    have second : gap z = gap o := by
      rcases hcase with hm4 | hr1 | ⟨hm3, hr2⟩
      · let j : Fin m := ⟨3, by omega⟩
        exact (later j (Nat.le_succ 2)).trans
          (compare o j (by simp [o, j]) (by simp [o, j, Fin.ext_iff])).symm
      · exact compare z o le_rfl (fun _ => hr1)
      · let j : Fin m := ⟨2, by omega⟩
        exact (later j le_rfl).trans (compare o j le_rfl (fun _ => hr2)).symm
    have constant (i : Fin m) : gap z = gap i := by
      by_cases hi : 2 ≤ i.val
      · exact later i hi
      have : i = z ∨ i = o := by simp only [z, o, Fin.ext_iff]; omega
      rcases this with rfl | rfl
      · rfl
      · exact second
    have he : 0 < gap z := sub_pos.mpr (ha Fin.castSucc_lt_succ)
    refine ⟨gap z, he, (image_eq_dilate_iff ha he).mpr ?_⟩
    funext i
    induction i using Fin.induction with
    | zero => simp [ha0]
    | succ i ih =>
      have hg : gap z = a i.succ - a i.castSucc := constant i
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one] at ih ⊢
      omega
  · rintro ⟨e, he, hA⟩
    apply (card_eq_iff_weight_eq ha hr (by omega) (by omega)).mpr
    intro s t _ _ _ _ heq
    rw [(image_eq_dilate_iff ha he).mp hA]
    simpa only [Finset.mul_sum, mul_assoc] using congrArg (e * ·) heq

-- With one copy of each interior entry, equal index sums imply equal counts of x and y
-- after expanding each occurrence of x + y into its two parts.
private lemma card_eq_iff_sum_pair {a : Fin 4 → ℤ} (ha : StrictMono a) (ha0 : a 0 = 0)
    {r : Fin 4 → ℕ} (hr : ∀ i, 0 < r i) (h1 : r 1 = 1) (h2 : r 2 = 1)
    {h : ℕ} (hh : 2 ≤ h) (hcap : h + 2 ≤ ∑ i, r i) :
    ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      ∃ x y : ℤ, 0 < x ∧ x < y ∧ Finset.univ.image a = {0, x, y, x + y} := by
  have image (f : Fin 4 → ℤ) : Finset.univ.image f = {f 0, f 1, f 2, f 3} := by
    rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp
  constructor
  · intro hc
    have he : a 1 - a 0 = a 3 - a 2 :=
      gap_eq_of_card_eq ha hr hh hcap hc rfl rfl (by decide) (fun h => absurd h (by decide))
    have h01 : a 0 < a 1 := ha (by decide)
    refine ⟨a 1, a 2, by omega, ha (by decide), ?_⟩
    rw [image, ha0, show a 3 = a 1 + a 2 by omega]
  · rintro ⟨x, y, hx, hxy, hA⟩
    let b : Fin 4 → ℤ := ![0, x, y, x + y]
    have hb : StrictMono b := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i <;> simp [b] <;> omega
    have hab : a = b := by
      apply (ha.range_inj_of_wellFoundedLT hb).mp
      rw [← Fintype.coe_image_univ, ← Fintype.coe_image_univ, hA, image]
      rfl
    apply (card_eq_iff_weight_eq ha hr (by omega) (by omega)).mpr
    intro s t hs ht _ _ he
    have hs1 : s 1 ≤ 1 := (hs 1).trans_eq h1
    have hs2 : s 2 ≤ 1 := (hs 2).trans_eq h2
    have ht1 : t 1 ≤ 1 := (ht 1).trans_eq h1
    have ht2 : t 2 ≤ 1 := (ht 2).trans_eq h2
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at he
    change 0 * s 0 + 1 * s 1 + 2 * s 2 + 3 * s 3 =
      (0 : ℤ) * t 0 + 1 * t 1 + 2 * t 2 + 3 * t 3 at he
    have ex : (s 1 : ℤ) + s 3 = (t 1 : ℤ) + t 3 := by omega
    have ey : (s 2 : ℤ) + s 3 = (t 2 : ℤ) + t 3 := by omega
    have expand (u : Fin 4 → ℕ) :
        ∑ i, a i * u i = x * ((u 1 : ℤ) + u 3) + y * ((u 2 : ℤ) + u 3) := by
      simp [hab, b, Fin.sum_univ_four]
      ring
    rw [expand, expand, ex, ey]

end YangChen

open YangChen

set_option linter.unusedVariables false in
/-- **Inverse theorem for bounded subsequence sums of nonnegative sequences containing zero.** Let
$m \ge 2$, let $0 < a_1 < \dots < a_m$ be integers, put $a_0 = 0$ and
$A = \{a_0, a_1, \dots, a_m\}$, let $t_0, t_1, \dots, t_m$ be positive integers, let
$\mathcal{A}$ be the sequence in which each $a_i$ occurs $t_i$ times, and let
$h = t_0 + t_1 + \dots + t_m$. Let $\alpha, \beta$ be natural numbers with
$1 \le \alpha \le h - 2$, $\beta \le h - 2$ and $\alpha + \beta \le h - 1$, put
$\bar r = (h - \alpha - \beta + t_0, t_1, \dots, t_m)$, and write $E$ for the equality
$|\Sigma^\beta_\alpha(\mathcal{A})| = L(\bar r, h - \beta)$, where $L$ is the Yang–Chen bound.
For an integer $e$ and a set $X$ write $e \cdot X = \{e x : x \in X\}$. Then:
(a) if $m = 2$ and $t_1 = 1$, then $E$ holds; if $m = 2$ and $t_1 \ge 2$, then $E$ holds if and
only if $A = e \cdot \{0, 1, 2\}$ for some integer $e > 0$;
(b) if $m = 3$ and $t_1 = t_2 = 1$, then $E$ holds if and only if $A = \{0, x, y, x + y\}$ for
some integers $0 < x < y$; if $m = 3$ and $t_1 \ge 2$ or $t_2 \ge 2$, then $E$ holds if and only
if $A = e \cdot \{0, 1, 2, 3\}$ for some integer $e > 0$;
(c) if $m \ge 4$, then $E$ holds if and only if $A = e \cdot \{0, 1, \dots, m\}$ for some integer
$e > 0$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 18 (`integers-2024-A116-thm-18`). -/
public theorem boundedSubsequenceSums_inverse_of_nonneg_zero {m : ℕ} (hm : 2 ≤ m)
    (b : Fin m → ℤ) (hb : StrictMono b) (hbpos : ∀ i, 0 < b i) (t : Fin (m + 1) → ℕ)
    (ht : ∀ i, 0 < t i) (h : ℕ) (hh : h = ∑ i, t i) (α β : ℕ) (hα : 1 ≤ α) (hα2 : α + 2 ≤ h)
    (hβ : β + 2 ≤ h) (hαβ : α + β + 1 ≤ h) :
    (m = 2 → t ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_succ_of_le hm)⟩ = 1 →
      ((boundedSubsequenceSums α β
          (repetitionSequence (Fin.cons 0 b : Fin (m + 1) → ℤ) t)).card : ℤ) =
        yangChenBound (Fin.cons (h - α - β + t 0) (Fin.tail t) : Fin (m + 1) → ℕ) (h - β)) ∧
    (m = 2 → 2 ≤ t ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_succ_of_le hm)⟩ →
      (((boundedSubsequenceSums α β
          (repetitionSequence (Fin.cons 0 b : Fin (m + 1) → ℤ) t)).card : ℤ) =
          yangChenBound (Fin.cons (h - α - β + t 0) (Fin.tail t) : Fin (m + 1) → ℕ) (h - β) ↔
        ∃ e : ℤ, 0 < e ∧
          Finset.univ.image (Fin.cons 0 b : Fin (m + 1) → ℤ) = e • Finset.Icc 0 (2 : ℤ))) ∧
    (m = 3 → t ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_succ_of_le hm)⟩ = 1 →
      t ⟨2, Nat.lt_succ_of_le hm⟩ = 1 →
      (((boundedSubsequenceSums α β
          (repetitionSequence (Fin.cons 0 b : Fin (m + 1) → ℤ) t)).card : ℤ) =
          yangChenBound (Fin.cons (h - α - β + t 0) (Fin.tail t) : Fin (m + 1) → ℕ) (h - β) ↔
        ∃ x y : ℤ, 0 < x ∧ x < y ∧
          Finset.univ.image (Fin.cons 0 b : Fin (m + 1) → ℤ) = {0, x, y, x + y})) ∧
    (m = 3 → 2 ≤ t ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_succ_of_le hm)⟩ ∨
      2 ≤ t ⟨2, Nat.lt_succ_of_le hm⟩ →
      (((boundedSubsequenceSums α β
          (repetitionSequence (Fin.cons 0 b : Fin (m + 1) → ℤ) t)).card : ℤ) =
          yangChenBound (Fin.cons (h - α - β + t 0) (Fin.tail t) : Fin (m + 1) → ℕ) (h - β) ↔
        ∃ e : ℤ, 0 < e ∧
          Finset.univ.image (Fin.cons 0 b : Fin (m + 1) → ℤ) = e • Finset.Icc 0 (3 : ℤ))) ∧
    (4 ≤ m →
      (((boundedSubsequenceSums α β
          (repetitionSequence (Fin.cons 0 b : Fin (m + 1) → ℤ) t)).card : ℤ) =
          yangChenBound (Fin.cons (h - α - β + t 0) (Fin.tail t) : Fin (m + 1) → ℕ) (h - β) ↔
        ∃ e : ℤ, 0 < e ∧
          Finset.univ.image (Fin.cons 0 b : Fin (m + 1) → ℤ) = e • Finset.Icc 0 (m : ℤ))) := by
  let a := (Fin.cons 0 b : Fin (m + 1) → ℤ)
  let r := (Fin.cons (h - α - β + t 0) (Fin.tail t) : Fin (m + 1) → ℕ)
  have ha : StrictMono a := Fin.strictMono_cons.mpr ⟨hbpos, hb⟩
  have hr : ∀ i, 0 < r i :=
    Fin.cases (show 0 < h - α - β + t 0 from Nat.add_pos_right _ (ht 0)) (fun i => ht i.succ)
  have hlen : 2 ≤ h - β := by omega
  have hcap : h - β + 2 ≤ ∑ i, r i := by
    rw [Fin.sum_univ_succ] at hh
    simp only [r, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    omega
  simp only [boundedSubsequenceSums_eq_generalizedHFoldSumset_of_zero_mem b hb.injective
    (fun i => (hbpos i).ne') t h hh α β (by omega) (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl ht1
    rw [Fin.sum_univ_three] at hcap
    exact (yangChen_card_generalizedHFoldSumset_eq_three a ha r hr _ hlen hcap).1 ht1
  · rintro rfl ht1
    exact card_eq_iff_dilate hm ha rfl hr hlen hcap (.inr (.inl ht1))
  · rintro rfl ht1 ht2
    exact card_eq_iff_sum_pair ha rfl hr ht1 ht2 hlen hcap
  · rintro rfl ht12
    exact card_eq_iff_dilate hm ha rfl hr hlen hcap
      (.inr (ht12.imp_right fun ht2 => ⟨le_rfl, ht2⟩))
  · intro hm4
    exact card_eq_iff_dilate hm ha rfl hr hlen hcap (.inl hm4)

end MetaMathlibExt
