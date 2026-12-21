/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.WellFounded
import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import MathlibExt.Combinatorics.Additive.BoundedSubsequenceSumsMixedSign

/-!
# Equality for bounded subsequence sums of mixed-sign sequences

After padding with zeros, compare gaps using pairs of equal index sum. Every gap agrees with
the first except possibly the second, which can also be compared when a middle entry is repeated
or there are at least five entries. With four entries and unit middle capacities, only the two
outer gaps must agree.
-/

namespace MetaMathlibExt

open scoped Pointwise

namespace MixedSign

-- At a repeated endpoint we can compare touching gaps. Otherwise use a gap farther right.
private lemma card_eq_iff_centered {k h : ℕ} (hk : 3 ≤ k) {a : Fin k → ℤ} {r : Fin k → ℕ}
    (ha : StrictMono a) (hr : ∀ i, 0 < r i) (hh : 2 ≤ h) (hcap : h + 2 ≤ ∑ i, r i)
    (hreg : 2 ≤ r ⟨1, by omega⟩ ∨ 4 < k ∨ (3 < k ∧ 2 ≤ r ⟨2, by omega⟩))
    {z : Fin k} (hz : a z = 0) :
    ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      ∃ e : ℤ, 0 < e ∧ a = fun i => e * ((i.val : ℤ) - z.val) := by
  constructor
  · intro heq
    let u : Fin k := ⟨0, by omega⟩
    let v : Fin k := ⟨1, by omega⟩
    let w : Fin k := ⟨2, by omega⟩
    let e := a v - a u
    have far (i j : Fin k) (hi : 2 ≤ i.val) (hij : j.val = i.val + 1) :
        e = a j - a i :=
      YangChen.gap_eq_of_card_eq ha hr hh hcap heq (i := u) (i' := v) rfl hij
        (show v ≤ i from Nat.le_trans (by decide : 1 ≤ 2) hi)
        (fun he => False.elim ((show v < i from hi).ne he))
    have second : e = a w - a v := by
      rcases hreg with h | h | ⟨h, hrw⟩
      · exact YangChen.gap_eq_of_card_eq ha hr hh hcap heq (i := u) (i' := v) rfl rfl
          le_rfl (fun _ => h)
      · let x : Fin k := ⟨3, by omega⟩
        let y : Fin k := ⟨4, by omega⟩
        exact (far x y (by simp [x]) rfl).trans
          (YangChen.gap_eq_of_card_eq ha hr hh hcap heq (i := v) (i' := w) rfl rfl
            (show w ≤ x by simp [w, x]) (by simp [w, x, Fin.ext_iff])).symm
      · let x : Fin k := ⟨3, by omega⟩
        exact (far w x le_rfl rfl).trans
          (YangChen.gap_eq_of_card_eq ha hr hh hcap heq (i := v) (i' := w) rfl rfl
            le_rfl (fun _ => hrw)).symm
    have gap (i j : Fin k) (hij : j.val = i.val + 1) : e = a j - a i := by
      by_cases hi : i.val = 0
      · rw [show i = u by ext; exact hi, show j = v by ext; simp [v, hij, hi]]
      by_cases hi' : i.val = 1
      · rw [show i = v by ext; exact hi', show j = w by ext; simp [w, hij, hi']]
        exact second
      exact far i j (by omega) hij
    have affine (m : ℕ) (hm : m < k) : a ⟨m, hm⟩ = a u + e * m := by
      induction m with
      | zero => simp [u]
      | succ m ih =>
        have step := gap ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
        rw [Nat.cast_succ, mul_add, mul_one]
        have := ih (by omega)
        omega
    refine ⟨e, sub_pos.mpr (ha (show u < v by simp [u, v])), ?_⟩
    funext i
    rw [mul_sub]
    have hz' : a z = a u + e * z.val := affine z.val z.isLt
    have hi : a i = a u + e * i.val := affine i.val i.isLt
    rw [hi]
    rw [hz] at hz'
    omega
  · rintro ⟨e, _, rfl⟩
    apply (YangChen.card_eq_iff_weight_eq ha hr (by omega) (by omega)).mpr
    intro s t _ _ hs ht he
    simp only [mul_assoc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
      hs, ht, he]

-- With unit middle capacities the index sum differs from three times the number of
-- entries in the upper half by at most one, so it determines that number.
private lemma card_eq_iff_outer_gaps {h : ℕ} {a : Fin 4 → ℤ} {r : Fin 4 → ℕ}
    (ha : StrictMono a) (hr : ∀ i, 0 < r i) (hh : 2 ≤ h) (hcap : h + 2 ≤ ∑ i, r i)
    (h₁ : r 1 = 1) (h₂ : r 2 = 1) :
    ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔ a 1 - a 0 = a 3 - a 2 := by
  constructor
  · intro heq
    exact YangChen.gap_eq_of_card_eq ha hr hh hcap heq rfl rfl (by decide)
      (fun he => absurd he (by decide))
  · intro eg
    apply (YangChen.card_eq_iff_weight_eq ha hr (by omega) (by omega)).mpr
    intro s t hs ht es et ei
    have hs₁ : s 1 ≤ 1 := (hs 1).trans_eq h₁
    have hs₂ : s 2 ≤ 1 := (hs 2).trans_eq h₂
    have ht₁ : t 1 ≤ 1 := (ht 1).trans_eq h₁
    have ht₂ : t 2 ≤ 1 := (ht 2).trans_eq h₂
    simp only [Fin.sum_univ_succ] at es et ei ⊢
    change s 0 + (s 1 + (s 2 + (s 3 + 0))) = h at es
    change t 0 + (t 1 + (t 2 + (t 3 + 0))) = h at et
    change 0 * (s 0 : ℤ) + (1 * s 1 + (2 * s 2 + (3 * s 3 + 0))) =
      0 * (t 0 : ℤ) + (1 * t 1 + (2 * t 2 + (3 * t 3 + 0))) at ei
    have high : (s 2 : ℤ) + s 3 = t 2 + t 3 := by omega
    have odd : (s 1 : ℤ) + s 3 = t 1 + t 3 := by omega
    have total : (s 0 : ℤ) + s 1 + s 2 + s 3 = t 0 + t 1 + t 2 + t 3 := by omega
    change a 0 * s 0 + (a 1 * s 1 + (a 2 * s 2 + (a 3 * s 3 + 0))) =
      a 0 * t 0 + (a 1 * t 1 + (a 2 * t 2 + (a 3 * t 3 + 0)))
    linear_combination a 0 * total + (a 1 - a 0) * odd + (a 2 - a 0) * high -
      ((s 3 : ℤ) - t 3) * eg

-- Strict monotonicity lets us recover the padded tuple from its unordered, nonzero values.
private lemma centered_image {n p : ℕ} {c : Fin n → ℤ} {d : Fin p → ℤ}
    (ha : StrictMono (Fin.append c (Fin.cons 0 d))) (hc : ∀ i, c i < 0) (hd : ∀ i, 0 < d i)
    {e : ℤ} (he : 0 < e) :
    (Fin.append c (Fin.cons 0 d) = fun i => e * ((i.val : ℤ) - n)) ↔
      Finset.univ.image c ∪ Finset.univ.image d = e • (Finset.Icc (-(n : ℤ)) p).erase 0 := by
  let a := Fin.append c (Fin.cons 0 d)
  let b (i : Fin (n + (p + 1))) := e * ((i.val : ℤ) - n)
  let A := Finset.univ.image c ∪ Finset.univ.image d
  let B := e • (Finset.Icc (-(n : ℤ)) p).erase 0
  have hb : StrictMono b := fun i j hij => mul_lt_mul_of_pos_left (by omega) he
  have left (x : ℤ) : x ∈ Set.range a ↔ x = 0 ∨ x ∈ A := by
    simp only [A, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact .inr (.inl ⟨j, by simp [a]⟩)
      · refine Fin.cases ?_ (fun l => ?_) j
        · exact .inl (by simp [a])
        · exact .inr (.inr ⟨l, by simp [a]⟩)
    · rintro (rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.natAdd n 0, by simp [a]⟩
      · exact ⟨j.castAdd (p + 1), by simp [a]⟩
      · exact ⟨Fin.natAdd n j.succ, by simp [a]⟩
  have right (x : ℤ) : x ∈ Set.range b ↔ x = 0 ∨ x ∈ B := by
    simp only [B, Finset.mem_smul_finset, Finset.mem_erase, Finset.mem_Icc, smul_eq_mul]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : (i.val : ℤ) - n = 0
      · exact .inl (by simp [b, hi])
      · exact .inr ⟨(i.val : ℤ) - n, ⟨hi, by omega⟩, rfl⟩
    · rintro (rfl | ⟨y, ⟨_, h₁, h₂⟩, rfl⟩)
      · exact ⟨⟨n, by omega⟩, by simp [b]⟩
      · refine ⟨⟨(y + n).toNat, by omega⟩, ?_⟩
        dsimp only [b]
        congr 1
        omega
  rw [← ha.range_inj_of_wellFoundedLT hb]
  constructor
  · intro h
    ext x
    by_cases hx : x = 0
    · subst x
      have hc' (i) := (hc i).ne
      have hd' (j) := (hd j).ne'
      simp [Finset.mem_smul_finset, hc', hd', mul_eq_zero, he.ne']
    · simpa only [hx, false_or] using ((left x).symm.trans ((Set.ext_iff.mp h x).trans (right x)))
  · intro h
    ext x
    exact (left x).trans ((or_congr_right (Finset.ext_iff.mp h x)).trans (right x).symm)

-- For a negative singleton and two positive values, equal outer gaps give the exceptional set.
private lemma outer_gaps_image {c : Fin 1 → ℤ} {d : Fin 2 → ℤ} (hc : ∀ i, c i < 0)
    (hd : StrictMono d) (hdpos : ∀ j, 0 < d j) :
    0 - c 0 = d 1 - d 0 ↔
      ∃ x y : ℤ, 0 < x ∧ x < y ∧ Finset.univ.image c ∪ Finset.univ.image d = {x - y, x, y} := by
  have lt : d 0 < d 1 := hd (by decide)
  have pos := hdpos 0
  have neg := hc 0
  have im : Finset.univ.image c ∪ Finset.univ.image d = {c 0, d 0, d 1} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  rw [im]
  constructor
  · intro h
    exact ⟨d 0, d 1, pos, lt, by rw [show c 0 = d 0 - d 1 by omega]⟩
  · rintro ⟨x, y, hx, hxy, h⟩
    have mem (z : ℤ) := Finset.ext_iff.mp h z
    have h0 := (mem (c 0)).mp (by simp)
    have h1 := (mem (d 0)).mp (by simp)
    have h2 := (mem (d 1)).mp (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
    omega

end MixedSign

open MixedSign

/-- **Inverse theorem for bounded subsequence sums of mixed-sign sequences without zero.** Let
$1 \le n \le p$, let $c_1 < \dots < c_n < 0 < d_1 < \dots < d_p$ be integers and
$A = \{c_1, \dots, c_n, d_1, \dots, d_p\}$, let $s_1, \dots, s_n, t_1, \dots, t_p$ be positive
integers, let $\mathcal{A}$ be the sequence in which each $c_i$ occurs $s_i$ times and each $d_j$
occurs $t_j$ times, and let $h = s_1 + \dots + s_n + t_1 + \dots + t_p$, with $h \ge 3$. Let
$\alpha, \beta$ be natural numbers with $1 \le \alpha \le h - 2$, $\beta \le h - 2$ and
$\alpha + \beta \le h - 1$, put $\bar r = (s_1, \dots, s_n, h - \alpha - \beta, t_1, \dots, t_p)$,
and write $E$ for the equality $|\Sigma^\beta_\alpha(\mathcal{A})| = L(\bar r, h - \beta)$, where
$L$ is the Yang–Chen bound. Then:
(a) if $n + p = 3$, $\alpha + \beta = h - 1$ and $t_1 = 1$, then $E$ holds if and only if
$A = \{x - y, x, y\}$ for some integers $0 < x < y$;
(b) in every other case, except $n + p = 2$ with $\alpha + \beta = h - 1$, $E$ holds if and only
if $A = \{e x : x \in \{-n, \dots, -1, 1, \dots, p\}\}$ for some integer $e > 0$.

The source states (b) also for $n + p = 2$ and $\alpha + \beta = h - 1$, but there $E$ holds for
every $A$: for $A = \{-2, 7\}$ with $s_1 = 1$, $t_1 = 2$ and $\alpha = \beta = 1$ one has
$|\Sigma^1_1(\mathcal{A})| = |\{-2, 5, 7, 14\}| = 4 = L((1, 1, 2), 2)$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 19 (`integers-2024-A116-thm-19`). -/
public theorem boundedSubsequenceSums_inverse_mixedSign {n p : ℕ} (hn : 1 ≤ n)
    (hnp : n ≤ p) (c : Fin n → ℤ) (d : Fin p → ℤ) (hc : StrictMono c) (hcneg : ∀ i, c i < 0)
    (hd : StrictMono d) (hdpos : ∀ j, 0 < d j) (tn : Fin n → ℕ) (tp : Fin p → ℕ)
    (htn : ∀ i, 0 < tn i) (htp : ∀ j, 0 < tp j) (h : ℕ) (hh : h = ∑ i, tn i + ∑ j, tp j)
    (hh3 : 3 ≤ h) (α β : ℕ) (hα : 1 ≤ α) (hα2 : α + 2 ≤ h) (hβ : β + 2 ≤ h)
    (hαβ : α + β + 1 ≤ h) :
    (n + p = 3 → α + β + 1 = h →
      tp ⟨0, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) hnp⟩ = 1 →
      (((boundedSubsequenceSums α β
          (repetitionSequence c tn + repetitionSequence d tp)).card : ℤ) =
          yangChenBound (Fin.append tn (Fin.cons (h - α - β) tp)) (h - β) ↔
        ∃ x y : ℤ, 0 < x ∧ x < y ∧ Finset.univ.image c ∪ Finset.univ.image d = {x - y, x, y})) ∧
    (¬ (n + p = 3 ∧ α + β + 1 = h ∧
        tp ⟨0, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) hnp⟩ = 1) →
      ¬ (n + p = 2 ∧ α + β + 1 = h) →
      (((boundedSubsequenceSums α β
          (repetitionSequence c tn + repetitionSequence d tp)).card : ℤ) =
          yangChenBound (Fin.append tn (Fin.cons (h - α - β) tp)) (h - β) ↔
        ∃ e : ℤ, 0 < e ∧
          Finset.univ.image c ∪ Finset.univ.image d = e • (Finset.Icc (-(n : ℤ)) p).erase 0)) := by
  obtain ⟨ha, hpad⟩ := mixedSign_padding hc hcneg hd hdpos htn htp hh hα hαβ
  simp only [hpad]
  let r := Fin.append tn (Fin.cons (h - α - β) tp)
  have hr : ∀ i, 0 < r i := by
    rw [Fin.forall_fin_add (m := n) (n := p + 1)]
    simp only [r, Fin.append_left, Fin.append_right, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ]
    exact ⟨htn, by omega, htp⟩
  have hlen : 2 ≤ h - β := calc
    2 = h - (h - 2) := (Nat.sub_sub_self (le_trans (by decide : 2 ≤ 3) hh3)).symm
    _ ≤ h - β := Nat.sub_le_sub_left (Nat.le_sub_of_add_le hβ) h
  have hcap : h - β + 2 ≤ ∑ i, r i := by
    simp only [r, Fin.sum_univ_add, Fin.sum_univ_succ, Fin.append_left, Fin.append_right,
      Fin.cons_zero, Fin.cons_succ]
    omega
  constructor
  · intro hk hab ht
    obtain rfl : n = 1 := by omega
    obtain rfl : p = 2 := by omega
    have h₁ : r 1 = 1 := by change h - α - β = 1; omega
    have h₂ : r 2 = 1 := ht
    exact (card_eq_iff_outer_gaps ha hr hlen hcap h₁ h₂).trans (outer_gaps_image hcneg hd hdpos)
  · intro hfour hthree
    have hreg : 2 ≤ r ⟨1, by omega⟩ ∨ 4 < n + (p + 1) ∨
        (3 < n + (p + 1) ∧ 2 ≤ r ⟨2, by omega⟩) := by
      by_cases hk : 4 ≤ n + p
      · exact .inr (.inl (by omega))
      obtain rfl : n = 1 := by omega
      rcases show p = 1 ∨ p = 2 by omega with rfl | rfl
      · left
        change 2 ≤ h - α - β
        omega
      · by_cases hab : α + β + 1 = h
        · right; right
          refine ⟨by decide, ?_⟩
          change 2 ≤ tp 0
          have hne : tp 0 ≠ 1 := fun he => hfour ⟨rfl, hab, he⟩
          have := htp 0
          omega
        · left
          change 2 ≤ h - α - β
          omega
    let z := Fin.natAdd n (0 : Fin (p + 1))
    have hz : Fin.append c (Fin.cons 0 d) z = 0 := by simp [z]
    rw [card_eq_iff_centered (by omega) ha hr hlen hcap hreg hz]
    exact exists_congr fun e => and_congr_right fun he => centered_image ha hcneg hdpos he

end MetaMathlibExt
