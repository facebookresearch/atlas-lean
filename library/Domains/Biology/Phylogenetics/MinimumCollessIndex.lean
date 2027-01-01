/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MathlibExt.Combinatorics.Enumerative.CollessIndex
import Mathlib.Data.Sym.Sym2
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Minimum Colless index

The theorem `minimum_collessIndex` gives the minimum over rooted binary trees on a fixed
number of leaves, identifies a tree attaining it, and gives formulas for the minimum.
-/

@[expose] public section

namespace WantedExt.Biology.MinimumCollessIndexWanted

open MathlibExt.Biology.Phylogenetics.TreeCount

/-- The **maximally balanced tree** with leaves labeled $a, a + 1, \dots, a + m - 1$: a single
leaf when $m \le 1$, and otherwise the join of the maximally balanced trees on the first
$\lceil m / 2 \rceil$ and on the last $\lfloor m / 2 \rfloor$ of these labels. Each internal
vertex thus splits its descendant leaves into parts whose sizes differ by at most one.

Source: T. M. Coronado, M. Fischer, L. Herbst, F. Rosselló and K. Wicke, "On the minimum value
of the Colless index and the bifurcating trees that achieve it", Journal of Mathematical
Biology 80 (2020), 1993–2054, https://doi.org/10.1007/s00285-020-01488-9; in the manuscript,
arXiv:1907.05064v2, Section 2 (p. 6). -/
def maximallyBalanced (a m : ℕ) : PlaneTree ℕ :=
  if h : m ≤ 1 then .leaf a
  else .node (maximallyBalanced a ((m + 1) / 2)) (maximallyBalanced (a + (m + 1) / 2) (m / 2))
termination_by m
decreasing_by all_goals omega

section Helpers

/-- The recursively balanced index as a function of the leaf count. -/
private def balancedIndex (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else
    balancedIndex ((n + 1) / 2) + balancedIndex (n / 2) + ((n + 1) / 2 - n / 2)
termination_by n
decreasing_by all_goals omega

private theorem balanced_even (n : ℕ) : balancedIndex (2 * n) = 2 * balancedIndex n := by
  rw [balancedIndex]
  split
  · have : n = 0 := by omega
    subst n
    simp [balancedIndex]
  · have h₁ : (2 * n + 1) / 2 = n := by omega
    have h₂ : 2 * n / 2 = n := by omega
    rw [h₁, h₂]
    omega

private theorem balanced_odd (n : ℕ) (hn : 0 < n) :
    balancedIndex (2 * n + 1) = balancedIndex (n + 1) + balancedIndex n + 1 := by
  rw [balancedIndex]
  have h₁ : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  have h₂ : (2 * n + 1) / 2 = n := by omega
  rw [ite_eq_right (by omega), h₁, h₂, Nat.add_sub_cancel_left]

private theorem balanced_le_split (n a b : ℕ) (hab : a + b = n) (hba : b ≤ a) :
    balancedIndex n ≤ balancedIndex a + balancedIndex b + (a - b) := by
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases hb : b = 0
    · subst b
      have ha : a = n := by omega
      subst a
      omega
    obtain ⟨x, rfl | rfl⟩ : ∃ x, a = 2 * x ∨ a = 2 * x + 1 :=
      ⟨a / 2, by omega⟩
    all_goals obtain ⟨y, rfl | rfl⟩ : ∃ y, b = 2 * y ∨ b = 2 * y + 1 :=
      ⟨b / 2, by omega⟩
    · have h := ih (x + y) (by omega) x y rfl (by omega)
      rw [show n = 2 * (x + y) by omega, balanced_even, balanced_even, balanced_even]
      omega
    · rw [show n = 2 * (x + y) + 1 by omega, balanced_odd _ (by omega), balanced_even]
      by_cases hy : y = 0
      · subst y
        have h := ih (x + 1) (by omega) x 1 rfl (by omega)
        simp only [Nat.add_zero, Nat.mul_zero, zero_add] at *
        omega
      · rw [balanced_odd _ (by omega)]
        have h₁ := ih (x + y) (by omega) x y rfl (by omega)
        have h₂ := ih (x + y + 1) (by omega) x (y + 1) (by omega) (by omega)
        omega
    · rw [show n = 2 * (x + y) + 1 by omega, balanced_odd _ (by omega),
        balanced_odd x (by omega), balanced_even]
      have h₁ := ih (x + y) (by omega) x y rfl (by omega)
      have h₂ := ih (x + y + 1) (by omega) (x + 1) y (by omega) (by omega)
      omega
    · by_cases hxy : x = y
      · subst y
        rw [show n = 2 * (2 * x + 1) by omega, balanced_even]
        omega
      · rw [show n = 2 * (x + y + 1) by omega, balanced_even, balanced_odd x (by omega)]
        have h₁ := ih (x + y + 1) (by omega) (x + 1) y (by omega) (by omega)
        have h₂ := ih (x + y + 1) (by omega) x (y + 1) (by omega) (by omega)
        by_cases hy : y = 0
        · subst y
          simp only [Nat.add_zero, Nat.mul_zero, zero_add] at *
          omega
        · rw [balanced_odd y (by omega)]
          omega

private theorem balanced_leaves (a n : ℕ) (hn : 0 < n) :
    (maximallyBalanced a n).leaves = (List.range' a n : List ℕ) := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    rw [maximallyBalanced]
    split
    · have : n = 1 := by omega
      subst n
      rfl
    · rw [PlaneTree.leaves, ih _ (by omega) _ (by omega), ih _ (by omega) _ (by omega)]
      have hs : (n + 1) / 2 + n / 2 = n := by omega
      conv_rhs => rw [← hs]
      have ha := @List.range'_append a ((n + 1) / 2) (n / 2) 1
      rw [Nat.one_mul] at ha
      rw [Multiset.coe_add, ← ha]

private theorem balanced_card (a n : ℕ) (hn : 0 < n) :
    (maximallyBalanced a n).leaves.card = n := by
  simp [balanced_leaves a n hn]

private theorem balanced_index (a n : ℕ) :
    (maximallyBalanced a n).collessIndex = balancedIndex n := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    rw [maximallyBalanced, balancedIndex]
    split
    · rfl
    · rw [PlaneTree.collessIndex_node, ih _ (by omega), ih _ (by omega),
        balanced_card _ _ (by omega), balanced_card _ _ (by omega),
        Nat.dist_eq_sub_of_le_right (by omega)]

private theorem balanced_le_tree (t : PlaneTree ℕ) :
    balancedIndex t.leaves.card ≤ t.collessIndex := by
  induction t with
  | leaf a => simp [PlaneTree.leaves, balancedIndex]
  | node l r il ir =>
    simp only [PlaneTree.leaves, Multiset.card_add, PlaneTree.collessIndex_node]
    rcases le_total r.leaves.card l.leaves.card with h | h
    · have hh := balanced_le_split _ _ _ rfl h
      rw [Nat.dist_eq_sub_of_le_right h]
      omega
    · have hh := balanced_le_split (l.leaves.card + r.leaves.card) r.leaves.card l.leaves.card
        (Nat.add_comm _ _) h
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le_right h]
      omega

private theorem balanced_range (n : ℕ) (hn : 0 < n) :
    (maximallyBalanced 0 n).leaves = (Finset.range n).val := by
  rw [balanced_leaves 0 n hn, Finset.range_val, Multiset.range, List.range_eq_range']

private theorem minimum_eq (c : ℕ → ℕ)
    (hc : ∀ n, c n = sInf (Set.range (RootedBinaryTree.collessIndex (X := Finset.range n))))
    (n : ℕ) (hn : 0 < n) : c n = balancedIndex n := by
  rw [hc]
  have hm : balancedIndex n ∈
      Set.range (RootedBinaryTree.collessIndex (X := Finset.range n)) :=
    ⟨⟦⟨maximallyBalanced 0 n, balanced_range n hn⟩⟧, balanced_index 0 n⟩
  refine le_antisymm (Nat.sInf_le hm) (le_csInf ⟨_, hm⟩ ?_)
  rintro v ⟨t, rfl⟩
  induction t using Quotient.ind with
  | _ t =>
    have hcard : t.val.leaves.card = n := by rw [t.property]; simp
    simpa only [hcard, RootedBinaryTree.collessIndex_mk] using balanced_le_tree t.val

private theorem minimum_split (c : ℕ → ℕ) (heq : ∀ n, 0 < n → c n = balancedIndex n)
    (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {x | ∃ na nb, nb ≤ na ∧ 1 ≤ nb ∧ na + nb = n ∧ x = c na + c nb + (na - nb)}
        (c n) ∧
      c n = c ((n + 1) / 2) + c (n / 2) + ((n + 1) / 2 - n / 2) := by
  have hr : c n = c ((n + 1) / 2) + c (n / 2) + ((n + 1) / 2 - n / 2) := by
    rw [heq n (by omega), heq ((n + 1) / 2) (by omega), heq (n / 2) (by omega)]
    conv_lhs => rw [balancedIndex, ite_eq_right (by omega)]
  refine ⟨⟨⟨(n + 1) / 2, n / 2, by omega, by omega, by omega, hr⟩, ?_⟩, hr⟩
  rintro _ ⟨a, b, hba, hb, hab, rfl⟩
  rw [heq n (by omega), heq a (by omega), heq b (by omega)]
  exact balanced_le_split n a b hab hba

private theorem minimum_parity (c : ℕ → ℕ) (heq : ∀ n, 0 < n → c n = balancedIndex n)
    (n : ℕ) (hn : 1 ≤ n) : c (2 * n) = 2 * c n ∧ c (2 * n + 1) = c (n + 1) + c n + 1 := by
  simp only [heq n (by omega), heq (2 * n) (by omega), heq (2 * n + 1) (by omega),
    heq (n + 1) (by omega), balanced_even, balanced_odd n (by omega), and_self]

private theorem minimum_tree (c : ℕ → ℕ) (heq : ∀ n, 0 < n → c n = balancedIndex n)
    (n : ℕ) (hn : 1 ≤ n) :
    (maximallyBalanced 0 n).leaves = (Finset.range n).val ∧
      (maximallyBalanced 0 n).collessIndex = c n :=
  ⟨balanced_range n hn, (balanced_index 0 n).trans (heq n hn).symm⟩

private theorem balanced_pow (m : ℕ) : balancedIndex (2 ^ m) = 0 := by
  induction m with
  | zero => simp [balancedIndex]
  | succ m ih => rw [pow_succ', balanced_even, ih, mul_zero]

private theorem balanced_pow_add_one (m : ℕ) : balancedIndex (2 ^ m + 1) = m := by
  induction m with
  | zero => simp [balancedIndex]
  | succ m ih =>
    rw [pow_succ', balanced_odd _ (by positivity), balanced_pow, ih]

private theorem balanced_lt_half (n : ℕ) (hn : 0 < n) :
    2 * balancedIndex n + (if n % 2 = 0 then 2 else 1) ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨x, rfl | rfl⟩ : ∃ x, n = 2 * x ∨ n = 2 * x + 1 := ⟨n / 2, by omega⟩
    · have hx := ih x (by omega) (by omega)
      rw [balanced_even]
      split at hx <;> split <;> omega
    · by_cases hx : x = 0
      · subst x
        simp [balancedIndex]
      · have ha := ih x (by omega) (by omega)
        have hb := ih (x + 1) (by omega) (by omega)
        rw [balanced_odd _ (by omega)]
        split at ha <;> split at hb <;> split <;> omega

/-- Distance to the nearest multiple of a positive modulus. -/
private def gap (q n : ℕ) : ℕ := min (n % q) (q - n % q)

/-- The sum of the distances to multiples of the first `m` positive powers of two. -/
private def gaps (m n : ℕ) : ℕ := ∑ j ∈ Finset.range m, gap (2 ^ (j + 1)) n

private theorem gaps_succ (m n : ℕ) : gaps (m + 1) n = gaps m n + gap (2 ^ (m + 1)) n :=
  Finset.sum_range_succ _ _

private theorem double_mod (n q e : ℕ) (hq : 0 < q) (he : e < 2) :
    (2 * n + e) % (2 * q) = 2 * (n % q) + e := by
  have hr := Nat.mod_lt n hq
  have heq : 2 * n % (2 * q) = 2 * (n % q) := Nat.mul_mod_mul_left _ _ _
  rw [Nat.add_mod, heq, Nat.mod_eq_of_lt (show e < 2 * q by omega),
    Nat.mod_eq_of_lt (show 2 * (n % q) + e < 2 * q by omega)]

private theorem gap_double (q n : ℕ) (hq : 0 < q) :
    gap (2 * q) (2 * n) = 2 * gap q n := by
  have h := double_mod n q 0 hq (by decide)
  simp only [Nat.add_zero] at h
  unfold gap
  rw [h]
  rcases le_total (n % q) (q - n % q) with h | h
  · rw [min_eq_left h, min_eq_left (by omega)]
  · rw [min_eq_right h, min_eq_right (by omega)]
    omega

private theorem gap_double_add_one (q n : ℕ) (hq : 0 < q) :
    gap (2 * (2 * q)) (2 * n + 1) = gap (2 * q) n + gap (2 * q) (n + 1) := by
  have h := double_mod n (2 * q) 1 (by omega) (by decide)
  have hr := Nat.mod_lt n (show 0 < 2 * q by omega)
  have hr' : (n + 1) % (2 * q) = (n % (2 * q) + 1) % (2 * q) := by
    rw [Nat.mod_add_mod]
  unfold gap
  rw [h, hr']
  rcases lt_trichotomy (n % (2 * q) + 1) (2 * q) with hl | he | hg
  · rw [Nat.mod_eq_of_lt hl]
    by_cases hs : n % (2 * q) < q
    · rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega)]
      omega
    · rw [min_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega)]
      omega
  · rw [he, Nat.mod_self, min_eq_left (Nat.zero_le _), min_eq_right (by omega),
      min_eq_right (by omega)]
    omega
  · omega

private theorem gaps_even (m n : ℕ) : gaps (m + 1) (2 * n) = 2 * gaps m n := by
  induction m with
  | zero => simp [gaps, gap, Nat.mul_mod_right]
  | succ m ih =>
    rw [gaps_succ (m + 1), ih, gaps_succ m, pow_succ' 2 (m + 1), gap_double _ _ (by positivity)]
    omega

private theorem gaps_odd (m n : ℕ) :
    gaps (m + 1) (2 * n + 1) = gaps m (n + 1) + gaps m n + 1 := by
  induction m with
  | zero =>
    have h : (2 * n + 1) % 2 = 1 := by omega
    simp [gaps, gap, h]
  | succ m ih =>
    rw [gaps_succ (m + 1), ih, gaps_succ m (n + 1), gaps_succ m n,
      pow_succ' 2 (m + 1), pow_succ' 2 m,
      gap_double_add_one _ _ (by positivity)]
    omega

private theorem balanced_gaps (m n : ℕ) (hl : 2 ^ m ≤ n) (hu : n ≤ 2 ^ (m + 1)) :
    balancedIndex n = gaps m n := by
  induction m generalizing n with
  | zero =>
    norm_num at hl hu
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    all_goals simp [balancedIndex, gaps]
  | succ m ih =>
    rw [pow_succ'] at hl
    rw [pow_succ' 2 (m + 1)] at hu
    obtain ⟨x, rfl | rfl⟩ : ∃ x, n = 2 * x ∨ n = 2 * x + 1 := ⟨n / 2, by omega⟩
    · rw [balanced_even, gaps_even, ih x (by omega) (by omega)]
    · have hp : 0 < 2 ^ m := by positivity
      rw [balanced_odd x (by omega), gaps_odd,
        ih x (by omega) (by omega), ih (x + 1) (by omega) (by omega)]

private theorem gaps_bound (m n : ℕ) : 3 * gaps m n < 2 ^ (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain _ | _ | m := m
    · simp [gaps]
    · have hr := Nat.mod_lt n (show 0 < 2 by decide)
      simp only [gaps_succ, show 2 ^ (0 + 1) = 2 by decide, gap,
        show 2 ^ (1 + 1) = 4 by decide, show gaps 0 n = 0 by simp [gaps]]
      omega
    · have hp : 0 < 2 ^ (m + 1) := by positivity
      have hr := Nat.mod_lt n (show 0 < 2 * 2 ^ (m + 1) by omega)
      have hm : (n % (2 * 2 ^ (m + 1))) % 2 ^ (m + 1) = n % 2 ^ (m + 1) :=
        Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
      have ih := ih m (by omega)
      rw [gaps_succ (m + 1), gaps_succ m, pow_succ' 2 (m + 1),
        pow_succ' 2 (m + 1 + 1)]
      unfold gap
      rw [← hm]
      by_cases h : n % (2 * 2 ^ (m + 1)) < 2 ^ (m + 1)
      · rw [Nat.mod_eq_of_lt h]
        omega
      · have hh : n % (2 * 2 ^ (m + 1)) % 2 ^ (m + 1) =
            n % (2 * 2 ^ (m + 1)) - 2 ^ (m + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hh]
        omega

private theorem clog_block (n : ℕ) (hn : 1 < n) :
    2 ^ (Nat.clog 2 n - 1) < n ∧ n ≤ 2 ^ Nat.clog 2 n ∧
      Nat.clog 2 n - 1 + 1 = Nat.clog 2 n := by
  have hp : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have hiff := @Nat.clog_le_iff_le_pow 2 (by decide)
  refine ⟨lt_of_not_ge fun h => ?_, hiff.mp le_rfl, by omega⟩
  have := hiff.mpr h
  omega

private theorem gap_shift (j k n : ℕ) (h : j ≤ k) :
    gap (2 ^ j) (2 ^ k + n) = gap (2 ^ j) n := by
  have hd : 2 ^ j ∣ 2 ^ k := pow_dvd_pow _ h
  unfold gap
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod]

private theorem gap_reflect (q M p : ℕ) (hq : 0 < q) (hd : q ∣ M) (hp : p ≤ M) :
    gap q (M - p) = gap q p := by
  have hs : ((M - p) % q + p % q) % q = 0 := by
    rw [← Nat.add_mod, Nat.sub_add_cancel hp, Nat.mod_eq_zero_of_dvd hd]
  have ha := Nat.mod_lt (M - p) hq
  have hb := Nat.mod_lt p hq
  have hr : (M - p) % q + p % q = 0 ∨ (M - p) % q + p % q = q := by
    by_cases h : (M - p) % q + p % q < q
    · rw [Nat.mod_eq_of_lt h] at hs
      exact Or.inl hs
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs
      exact Or.inr (by omega)
  unfold gap
  rcases hr with hr | hr <;> omega

private theorem balanced_reflect (m p : ℕ) (hp : p ≤ 2 ^ m) :
    balancedIndex (2 ^ m + p) = balancedIndex (2 ^ (m + 1) - p) := by
  have he : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' _ _
  rw [balanced_gaps m _ (by omega) (by omega), balanced_gaps m _ (by omega) (by omega)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j + 1 ≤ m := by simpa [Nat.succ_le_iff] using hj
  rw [gap_shift _ _ _ hj', gap_reflect _ _ _ (by positivity)
    (pow_dvd_pow _ (by omega)) (by omega)]

private theorem real_gap (j n : ℕ) :
    (gap (2 ^ j) n : ℝ) = (2 : ℝ) ^ j * |(n : ℝ) / 2 ^ j - round ((n : ℝ) / 2 ^ j)| := by
  have h := abs_sub_round_div_natCast_eq (α := ℝ) (m := n) (n := 2 ^ j)
  push_cast at h
  rw [h]
  unfold gap
  push_cast [Nat.cast_sub (Nat.mod_lt n (by positivity : 0 < 2 ^ j)).le]
  field_simp

private theorem real_gaps (m n : ℕ) :
    (gaps m n : ℝ) =
      ∑ j ∈ Finset.Icc 1 m, (2 : ℝ) ^ j * |(n : ℝ) / 2 ^ j - round ((n : ℝ) / 2 ^ j)| := by
  unfold gaps
  push_cast
  simp_rw [real_gap]
  apply Finset.sum_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Icc] at *
    omega
  · intro i _ j _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private theorem abs_round_sub_nat (x : ℝ) (n : ℕ) :
    |x - n - (round (x - n) : ℝ)| = |x - (round x : ℝ)| := by
  rw [round_sub_natCast, Int.cast_sub, Int.cast_natCast]
  congr 1
  ring

private theorem real_gaps_tsum (m n : ℕ) :
    (gaps m n : ℝ) = (2 : ℝ) ^ m *
      ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i *
        |2 ^ i * ((n : ℝ) / 2 ^ m - 1) - round (2 ^ i * ((n : ℝ) / 2 ^ m - 1))| := by
  have hp (i : ℕ) : (2 : ℝ) ^ i ≠ 0 := by positivity
  have htail (i : ℕ) (hi : i ∉ Finset.range m) :
      (2 : ℝ)⁻¹ ^ i *
          |2 ^ i * ((n : ℝ) / 2 ^ m - 1) - round (2 ^ i * ((n : ℝ) / 2 ^ m - 1))| = 0 := by
    have hi' : m ≤ i := by simpa using hi
    have hpw : (2 : ℝ) ^ i = (2 : ℝ) ^ m * (2 : ℝ) ^ (i - m) := by
      rw [← pow_add, Nat.add_sub_of_le hi']
    have heq : (2 : ℝ) ^ i * ((n : ℝ) / 2 ^ m - 1) =
        ((2 ^ (i - m) * n : ℕ) : ℝ) - ((2 ^ i : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_sub, mul_one]
      congr 1
      rw [hpw]
      field_simp
    rw [heq, abs_round_sub_nat]
    simp only [round_natCast, Int.cast_natCast, sub_self, abs_zero, mul_zero]
  rw [real_gaps, tsum_eq_sum htail, Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun i _ => m - i)
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Icc] at *
    omega
  · intro i hi j hj he
    simp only [Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hpw : (2 : ℝ) ^ m = (2 : ℝ) ^ i * (2 : ℝ) ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi'.le]
    have heq : (2 : ℝ) ^ i * ((n : ℝ) / 2 ^ m - 1) =
        (n : ℝ) / 2 ^ (m - i) - ((2 ^ i : ℕ) : ℝ) := by
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_sub, mul_one]
      congr 1
      rw [hpw]
      field_simp
    rw [heq, abs_round_sub_nat, inv_pow, hpw]
    field_simp

private theorem balanced_takagi (n : ℕ) (hn : 1 ≤ n) :
    (balancedIndex n : ℝ) = ∑ j ∈ Finset.Icc 1 (Nat.clog 2 n - 1),
        (2 : ℝ) ^ j * |(n : ℝ) / 2 ^ j - round ((n : ℝ) / 2 ^ j)| ∧
      (balancedIndex n : ℝ) = (2 : ℝ) ^ ((Nat.clog 2 n : ℤ) - 1) *
        ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i *
          |2 ^ i * ((n : ℝ) / 2 ^ ((Nat.clog 2 n : ℤ) - 1) - 1) -
            round (2 ^ i * ((n : ℝ) / 2 ^ ((Nat.clog 2 n : ℤ) - 1) - 1))| := by
  by_cases he : n = 1
  · subst n
    norm_num [balancedIndex, zpow_neg, ← pow_succ, mul_sub]
    have hh (i : ℕ) : (2 : ℝ) ^ i = ((2 ^ i : ℕ) : ℝ) := by push_cast; rfl
    simp only [hh, round_natCast, Int.cast_natCast, sub_self, abs_zero, mul_zero, tsum_zero]
  · obtain ⟨hl, hu, hm⟩ := clog_block n (by omega)
    have he' : (Nat.clog 2 n : ℤ) - 1 = ((Nat.clog 2 n - 1 : ℕ) : ℤ) := by omega
    rw [he', zpow_natCast, balanced_gaps (Nat.clog 2 n - 1) n hl.le (by rwa [hm])]
    exact ⟨real_gaps _ _, real_gaps_tsum _ _⟩

private theorem sum_shift {R : Type*} [AddCommMonoid R] (a b : ℕ) (f : ℕ → R) :
    (∑ j ∈ Finset.Icc (a + 1) (b + 1), f j) = ∑ j ∈ Finset.Icc a b, f (j + 1) := by
  symm
  apply Finset.sum_bij (fun j _ => j + 1)
  · intro i hi
    simp only [Finset.mem_Icc] at *
    omega
  · intro i _ j _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intros
    rfl

private theorem sum_head {R : Type*} [AddCommMonoid R] (a b : ℕ) (h : a ≤ b) (f : ℕ → R) :
    (∑ j ∈ Finset.Icc a b, f j) = f a + ∑ j ∈ Finset.Icc (a + 1) b, f j := by
  have he : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [he, Finset.sum_insert (by simp)]

private theorem binary_bounds (ℓ : ℕ) (m : ℕ → ℕ) (hℓ : 1 ≤ ℓ)
    (hd : ∀ i j, 1 ≤ i → i < j → j ≤ ℓ → m j < m i) :
    2 ^ m 1 ≤ ∑ j ∈ Finset.Icc 1 ℓ, 2 ^ m j ∧
      (∑ j ∈ Finset.Icc 1 ℓ, 2 ^ m j) < 2 ^ (m 1 + 1) := by
  induction ℓ generalizing m with
  | zero => omega
  | succ ℓ ih =>
    by_cases h : ℓ = 0
    · subst ℓ
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, le_refl, true_and]
      rw [pow_succ']
      have : 0 < 2 ^ m 1 := by positivity
      omega
    · have hm := hd 1 2 (by decide) (by decide) (by omega)
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show m 2 + 1 ≤ m 1 by omega)
      obtain ⟨_, ht⟩ := ih (fun j => m (j + 1)) (by omega)
        (fun i j hi hij hj => hd _ _ (by omega) (by omega) (by omega))
      change (∑ j ∈ Finset.Icc 1 ℓ, 2 ^ m (j + 1)) < 2 ^ (m 2 + 1) at ht
      rw [sum_head 1 _ hℓ, sum_shift 1 ℓ, pow_succ']
      omega

private theorem gaps_shift (m n : ℕ) : gaps m (2 ^ m + n) = gaps m n := by
  apply Finset.sum_congr rfl
  intro j hj
  exact gap_shift _ _ _ (by have := Finset.mem_range.mp hj; omega)

private theorem gaps_extend (k r d : ℕ) (hr : r < 2 ^ k) :
    gaps (k + 1 + d) (2 ^ k + r) =
      gaps k (2 ^ k + r) + (2 ^ k - r) + d * (2 ^ k + r) := by
  induction d with
  | zero =>
    rw [Nat.add_zero, gaps_succ, Nat.zero_mul, Nat.add_zero, pow_succ']
    unfold gap
    rw [Nat.mod_eq_of_lt (by omega), min_eq_right (by omega)]
    omega
  | succ d ih =>
    have hu : 2 * (2 ^ k + r) < 2 ^ (k + 1 + d + 1) := by
      have he : 2 ^ (k + 1 + 1) ≤ 2 ^ (k + 1 + d + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ', pow_succ'] at he
      omega
    rw [← Nat.add_assoc, gaps_succ, ih]
    have he : gap (2 ^ (k + 1 + d + 1)) (2 ^ k + r) = 2 ^ k + r := by
      unfold gap
      rw [Nat.mod_eq_of_lt (by omega), min_eq_left (by omega)]
    rw [he, Nat.succ_mul, Nat.add_assoc]

private theorem gaps_extend_cast (M k n : ℕ) (hk : k < M)
    (hl : 2 ^ k ≤ n) (hu : n < 2 ^ (k + 1)) :
    (gaps M n : ℤ) = balancedIndex n + 2 * (2 : ℤ) ^ k + ((M : ℤ) - k - 2) * n := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' _ _
  have hr : n - 2 ^ k < 2 ^ k := by omega
  have he := gaps_extend k (n - 2 ^ k) (M - (k + 1)) hr
  rw [show k + 1 + (M - (k + 1)) = M by omega, Nat.add_sub_of_le hl,
    ← balanced_gaps _ _ hl hu.le] at he
  rw [he]
  push_cast [Nat.cast_sub hl, Nat.cast_sub (show n - 2 ^ k ≤ 2 ^ k by omega),
    Nat.cast_sub (show k + 1 ≤ M by omega)]
  ring

private theorem balanced_binary (ℓ : ℕ) (m : ℕ → ℕ) (hℓ : 1 ≤ ℓ)
    (hd : ∀ i j, 1 ≤ i → i < j → j ≤ ℓ → m j < m i) :
    (balancedIndex (∑ j ∈ Finset.Icc 1 ℓ, 2 ^ m j) : ℤ) =
      ∑ j ∈ Finset.Icc 2 ℓ, 2 ^ m j * ((m 1 : ℤ) - m j - 2 * ((j : ℤ) - 2)) := by
  induction ℓ generalizing m with
  | zero => omega
  | succ ℓ ih =>
    by_cases h0 : ℓ = 0
    · subst ℓ
      simp [balanced_pow]
    · let t := ∑ j ∈ Finset.Icc 1 ℓ, 2 ^ m (j + 1)
      have hmono (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ ℓ) :
          m (j + 1) < m (i + 1) := hd _ _ (by omega) (by omega) (by omega)
      obtain ⟨htl, htu⟩ := binary_bounds ℓ (fun j => m (j + 1)) (by omega) hmono
      change 2 ^ m 2 ≤ t at htl
      change t < 2 ^ (m 2 + 1) at htu
      obtain ⟨hl, hu⟩ := binary_bounds (ℓ + 1) m hℓ hd
      have hi := ih (fun j => m (j + 1)) (by omega) hmono
      change (balancedIndex t : ℤ) =
        ∑ j ∈ Finset.Icc 2 ℓ, 2 ^ m (j + 1) * ((m 2 : ℤ) - m (j + 1) - 2 * ((j : ℤ) - 2)) at hi
      have he : (∑ j ∈ Finset.Icc 1 (ℓ + 1), 2 ^ m j) = 2 ^ m 1 + t := by
        rw [sum_head 1 _ hℓ, sum_shift 1 ℓ]
      have hk := hd 1 2 (by decide) (by decide) (by omega)
      have ht : (t : ℤ) = 2 ^ m 2 + ∑ j ∈ Finset.Icc 2 ℓ, 2 ^ m (j + 1) := by
        unfold t
        rw [sum_head 1 _ (by omega)]
        push_cast
        rfl
      rw [balanced_gaps (m 1) _ hl hu.le, he, gaps_shift, gaps_extend_cast _ _ _ hk htl htu, hi, ht,
        sum_shift 1 ℓ, sum_head 1 ℓ (by omega)]
      push_cast
      rw [mul_add, Finset.mul_sum]
      have hsum :
          (∑ j ∈ Finset.Icc 2 ℓ,
              2 ^ m (j + 1) * ((m 2 : ℤ) - m (j + 1) - 2 * ((j : ℤ) - 2))) +
            (∑ j ∈ Finset.Icc 2 ℓ, ((m 1 : ℤ) - m 2 - 2) * 2 ^ m (j + 1)) =
          ∑ j ∈ Finset.Icc 2 ℓ,
            2 ^ m (j + 1) * ((m 1 : ℤ) - m (j + 1) - 2 * ((j : ℤ) + 1 - 2)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [← hsum]
      ring

private abbrev Swapped := Relation.EqvGen (@PlaneTree.Swap ℕ)

private theorem swapped_leaves {s t : PlaneTree ℕ} (h : Swapped s t) : s.leaves = t.leaves := by
  induction h with
  | rel _ _ h => exact swap_leaves h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The unordered pair of equivalence classes of the children. -/
private def rootPair : PlaneTree ℕ → Option (Sym2 (Quot (@PlaneTree.Swap ℕ)))
  | .leaf _ => none
  | .node l r => some (Sym2.mk (Quot.mk PlaneTree.Swap l) (Quot.mk PlaneTree.Swap r))

private theorem rootPair_swap {s t : PlaneTree ℕ} (h : PlaneTree.Swap s t) :
    rootPair s = rootPair t := by
  cases h with
  | root l r => exact congrArg some Sym2.eq_swap
  | left r h => simp only [rootPair, Quot.sound h]
  | right l h => simp only [rootPair, Quot.sound h]

private theorem swapped_node {l r a b : PlaneTree ℕ} :
    Swapped (.node l r) (.node a b) ↔
      (Swapped l a ∧ Swapped r b) ∨ (Swapped l b ∧ Swapped r a) := by
  constructor
  · intro h
    have he := congrArg (Quot.lift rootPair (fun _ _ h => rootPair_swap h)) (Quot.eqvGen_sound h)
    change some (Sym2.mk (Quot.mk PlaneTree.Swap l) (Quot.mk PlaneTree.Swap r)) =
      some (Sym2.mk (Quot.mk PlaneTree.Swap a) (Quot.mk PlaneTree.Swap b)) at he
    rcases Sym2.eq_iff.mp (Option.some.inj he) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨Quot.eqvGen_exact h₁, Quot.eqvGen_exact h₂⟩
    · exact Or.inr ⟨Quot.eqvGen_exact h₁, Quot.eqvGen_exact h₂⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact PlaneTree.eqvGen_swap_node h₁ h₂
    · exact .trans _ _ _ (PlaneTree.eqvGen_swap_node h₁ h₂) (.rel _ _ (.root b a))

/-- Erase the labels while keeping the ordering at every vertex. -/
private def orderedShape (t : PlaneTree ℕ) : PlaneTree Unit := t.relabel (fun _ => ())

private theorem orderedShape_card (t : PlaneTree ℕ) :
    (orderedShape t).leaves.card = t.leaves.card := by
  simp [orderedShape]

private theorem balanced_shape (a b n : ℕ) :
    orderedShape (maximallyBalanced a n) = orderedShape (maximallyBalanced b n) := by
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    rw [maximallyBalanced.eq_1 a n, maximallyBalanced.eq_1 b n]
    split
    · rfl
    · exact congrArg₂ PlaneTree.node (ih ((n + 1) / 2) (by omega) a b)
        (ih (n / 2) (by omega) (a + (n + 1) / 2) (b + (n + 1) / 2))

/-- Unordered-equivalent drawings whose ordered shape agrees with the original drawing. -/
private def Drawings (t : PlaneTree ℕ) :=
  {s : PlaneTree ℕ // Swapped s t ∧ orderedShape s = orderedShape t}

private theorem drawing_leaves {t : PlaneTree ℕ} (d : Drawings t) :
    d.val.leaves = t.leaves := swapped_leaves d.property.1

private theorem card_drawings_leaf (a : ℕ) : Nat.card (Drawings (.leaf a)) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨.leaf a, .refl _, rfl⟩, ?_⟩
  rintro ⟨s, hs, hh⟩
  apply Subtype.ext
  cases s with
  | leaf b => simpa [PlaneTree.leaves] using swapped_leaves hs
  | node l r => cases hh

/-- The root can retain its order or exchange its two children when their shapes agree. -/
private noncomputable def nodeDrawingsEquiv (l r : PlaneTree ℕ) (hne : l.leaves ≠ r.leaves)
    (hshape : l.leaves.card = r.leaves.card → orderedShape l = orderedShape r) :
    ((Drawings l × Drawings r) ⊕
      ({_u : Unit // orderedShape l = orderedShape r} × (Drawings l × Drawings r))) ≃
      Drawings (.node l r) := by
  let ordered : Drawings l × Drawings r → Drawings (.node l r) := fun ⟨a, b⟩ =>
    ⟨.node a.val b.val, PlaneTree.eqvGen_swap_node a.property.1 b.property.1,
      congrArg₂ PlaneTree.node a.property.2 b.property.2⟩
  let exchanged : {_u : Unit // orderedShape l = orderedShape r} × (Drawings l × Drawings r) →
      Drawings (.node l r) := fun ⟨h, a, b⟩ =>
    ⟨.node b.val a.val, swapped_node.mpr (Or.inr ⟨b.property.1, a.property.1⟩),
      congrArg₂ PlaneTree.node (b.property.2.trans h.property.symm)
        (a.property.2.trans h.property)⟩
  refine Equiv.ofBijective (Sum.elim ordered exchanged) ⟨?_, ?_⟩
  · rintro (⟨a, b⟩ | ⟨h, a, b⟩) (⟨c, d⟩ | ⟨h', c, d⟩) he
    · have hnode := PlaneTree.node.inj (congrArg Subtype.val he)
      cases Subtype.ext hnode.1
      cases Subtype.ext hnode.2
      rfl
    · have hnode := PlaneTree.node.inj (congrArg Subtype.val he)
      exact (hne ((drawing_leaves a).symm.trans
        ((congrArg PlaneTree.leaves hnode.1).trans (drawing_leaves d)))).elim
    · have hnode := PlaneTree.node.inj (congrArg Subtype.val he)
      exact (hne ((drawing_leaves a).symm.trans
        ((congrArg PlaneTree.leaves hnode.2).trans (drawing_leaves d)))).elim
    · have hnode := PlaneTree.node.inj (congrArg Subtype.val he)
      cases Subtype.ext hnode.2
      cases Subtype.ext hnode.1
      cases Subsingleton.elim h h'
      rfl
  · rintro ⟨s, hs, hh⟩
    cases s with
    | leaf a => cases hh
    | node a b =>
      have hh' := PlaneTree.node.inj hh
      rcases swapped_node.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨.inl (⟨a, ha, hh'.1⟩, ⟨b, hb, hh'.2⟩), rfl⟩
      · have hcards : l.leaves.card = r.leaves.card :=
          (congrArg Multiset.card (swapped_leaves hb)).symm.trans
            ((orderedShape_card b).symm.trans
              ((congrArg (fun t : PlaneTree Unit => t.leaves.card) hh'.2).trans
                (orderedShape_card r)))
        have he := hshape hcards
        exact ⟨.inr (⟨(), he⟩, ⟨b, hb, hh'.2.trans he.symm⟩,
          ⟨a, ha, hh'.1.trans he⟩), rfl⟩

private theorem unit_card (p : Prop) [Decidable p] :
    Nat.card {_u : Unit // p} = if p then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact Nat.card_eq_one_iff_exists.mpr ⟨⟨(), hp⟩, fun _ => Subsingleton.elim _ _⟩
  · let _ : IsEmpty {_u : Unit // p} := ⟨fun u => hp u.property⟩
    simp [hp]

private theorem balanced_drawings (a n : ℕ) (hn : 0 < n) :
    Nat.card (Drawings (maximallyBalanced a n)) = 2 ^ (n - 1 - balancedIndex n) := by
  classical
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    rw [maximallyBalanced.eq_1 a n, balancedIndex.eq_1 n]
    by_cases h : n ≤ 1
    · rw [dite_eq_left h, ite_eq_left h, card_drawings_leaf]
      have : n = 1 := by omega
      subst n
      rfl
    · rw [dite_eq_right h, ite_eq_right h]
      let x := (n + 1) / 2
      let y := n / 2
      let l := maximallyBalanced a x
      let r := maximallyBalanced (a + x) y
      change Nat.card (Drawings (.node l r)) =
        2 ^ (n - 1 - (balancedIndex x + balancedIndex y + (x - y)))
      have hx : 0 < x := by dsimp [x]; omega
      have hy : 0 < y := by dsimp [y]; omega
      have hxy : x + y = n ∧ y ≤ x ∧ x ≤ y + 1 := by dsimp [x, y]; omega
      have hl : l.leaves.card = x := balanced_card a x hx
      have hr : r.leaves.card = y := balanced_card (a + x) y hy
      have hne : l.leaves ≠ r.leaves := by
        change (maximallyBalanced a x).leaves ≠ (maximallyBalanced (a + x) y).leaves
        rw [balanced_leaves _ _ hx, balanced_leaves _ _ hy]
        intro he
        have hm : a ∈ (↑(List.range' a x) : Multiset ℕ) :=
          List.mem_range'_1.mpr ⟨le_rfl, by omega⟩
        rw [he] at hm
        have := (List.mem_range'_1.mp (show a ∈ List.range' (a + x) y from hm)).1
        omega
      have hshape (he : l.leaves.card = r.leaves.card) : orderedShape l = orderedShape r := by
        rw [hl, hr] at he
        dsimp only [l, r]
        rw [← he]
        exact balanced_shape _ _ _
      have hh : orderedShape l = orderedShape r ↔ x = y := by
        constructor
        · intro hs
          rw [← hl, ← hr, ← orderedShape_card l, ← orderedShape_card r, hs]
        · intro he
          exact hshape (hl.trans (he.trans hr.symm))
      have il : Nat.card (Drawings l) = 2 ^ (x - 1 - balancedIndex x) :=
        ih x (by omega) _ hx
      have ir : Nat.card (Drawings r) = 2 ^ (y - 1 - balancedIndex y) :=
        ih y (by omega) _ hy
      let _ : Finite (Drawings l) := Nat.finite_of_card_ne_zero (by rw [il]; positivity)
      let _ : Finite (Drawings r) := Nat.finite_of_card_ne_zero (by rw [ir]; positivity)
      have hc := Nat.card_congr (nodeDrawingsEquiv l r hne hshape).symm
      rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod, unit_card,
        if_congr hh rfl rfl, il, ir, ← pow_add] at hc
      rw [hc]
      have hxl := balanced_lt_half x hx
      have hyl := balanced_lt_half y hy
      by_cases he : x = y
      · rw [ite_eq_left he, one_mul, ← Nat.two_mul, ← pow_succ']
        congr 1
        split at hxl <;> split at hyl <;> omega
      · rw [ite_eq_right he, zero_mul, Nat.add_zero]
        congr 1
        split at hxl <;> split at hyl <;> omega

/-- List the labels in the order induced by the drawing. -/
private def leafOrder : PlaneTree ℕ → List ℕ
  | .leaf a => [a]
  | .node l r => leafOrder l ++ leafOrder r

private theorem leafOrder_leaves (t : PlaneTree ℕ) : (leafOrder t : Multiset ℕ) = t.leaves := by
  induction t with
  | leaf a => rfl
  | node l r il ir =>
    simp only [leafOrder, PlaneTree.leaves, ← Multiset.coe_add, il, ir]

private theorem leafOrder_length (t : PlaneTree ℕ) : (leafOrder t).length = t.leaves.card := by
  rw [← leafOrder_leaves t, Multiset.coe_card]

private theorem leafOrder_relabel (t : PlaneTree ℕ) (f : ℕ → ℕ) :
    leafOrder (t.relabel f) = (leafOrder t).map f := by
  induction t with
  | leaf a => rfl
  | node l r il ir => simp only [PlaneTree.relabel, leafOrder, List.map_append, il, ir]

private theorem orderedShape_relabel (t : PlaneTree ℕ) (f : ℕ → ℕ) :
    orderedShape (t.relabel f) = orderedShape t := by
  induction t with
  | leaf a => rfl
  | node l r il ir => exact congrArg₂ PlaneTree.node il ir

private theorem eq_of_shape_order (s t : PlaneTree ℕ)
    (hs : orderedShape s = orderedShape t) (ho : leafOrder s = leafOrder t) : s = t := by
  induction s generalizing t with
  | leaf a =>
    cases t with
    | leaf b => simpa [leafOrder] using ho
    | node l r => cases hs
  | node l r il ir =>
    cases t with
    | leaf a => cases hs
    | node l' r' =>
      have h : orderedShape l = orderedShape l' ∧ orderedShape r = orderedShape r' :=
        PlaneTree.node.inj hs
      have hl : (leafOrder l).length = (leafOrder l').length := by
        rw [leafOrder_length, leafOrder_length, ← orderedShape_card l, ← orderedShape_card l', h.1]
      have ho' := List.append_inj ho hl
      rw [il l' h.1 ho'.1, ir r' h.2 ho'.2]

/-- Enumerate the leaf set by the positions in the ordered list of labels. -/
private noncomputable def leafPositions (t : PlaneTree ℕ) (S : Multiset ℕ)
    (he : t.leaves = S) (hd : S.Nodup) : Fin (leafOrder t).length ≃ {k // k ∈ S} := by
  have hs : (leafOrder t : Multiset ℕ) = S := (leafOrder_leaves t).trans he
  let f (i : Fin (leafOrder t).length) : {k // k ∈ S} :=
    ⟨(leafOrder t).get i, hs ▸ List.get_mem _ _⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · have ht : (leafOrder t).Nodup := Multiset.coe_nodup.mp (hs.symm ▸ hd)
    intro i j hij
    exact (List.nodup_iff_injective_get.mp ht) (congrArg Subtype.val hij)
  · rintro ⟨k, hk⟩
    have hm : k ∈ (leafOrder t : Multiset ℕ) := hs.symm ▸ hk
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (show k ∈ leafOrder t from hm)
    exact ⟨i, Subtype.ext hi⟩

private theorem relabel_eq_on_leaves {t : PlaneTree ℕ} {f g : ℕ → ℕ}
    (h : t.relabel f = t.relabel g) {k : ℕ} (hk : k ∈ t.leaves) : f k = g k := by
  have he := congrArg leafOrder h
  simp only [leafOrder_relabel] at he
  rw [← leafOrder_leaves] at hk
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show k ∈ leafOrder t from hk)
  have hf := (List.ext_getElem_iff.mp he).2 i
    (by simpa only [List.length_map] using hi) (by simpa only [List.length_map] using hi)
  simpa only [List.getElem_map] using hf

private theorem exists_relabel_of_drawing {t : PlaneTree ℕ} (d : Drawings t)
    (hd : t.leaves.Nodup) :
    ∃ σ : Equiv.Perm ℕ, (∀ k ∉ t.leaves, σ k = k) ∧ t.relabel σ = d.val := by
  have hs : d.val.leaves = t.leaves := drawing_leaves d
  have hl : (leafOrder t).length = (leafOrder d.val).length := by
    rw [leafOrder_length, leafOrder_length, hs]
  let e := leafPositions t t.leaves rfl hd
  let f := leafPositions d.val t.leaves hs hd
  let g := e.symm.trans ((finCongr hl).trans f)
  let σ := Equiv.Perm.extendDomain g (Equiv.refl {k // k ∈ t.leaves})
  refine ⟨σ, fun k hk => Equiv.Perm.extendDomain_apply_not_subtype g
    (Equiv.refl {k // k ∈ t.leaves}) hk, ?_⟩
  apply eq_of_shape_order
  · exact (orderedShape_relabel t σ).trans d.property.2.symm
  · rw [leafOrder_relabel]
    apply List.ext_getElem (by rwa [List.length_map])
    intro k hk hk'
    have hkt : k < (leafOrder t).length := by simpa only [List.length_map] using hk
    let i : Fin (leafOrder t).length := ⟨k, hkt⟩
    have hh : σ (e i) = (f (finCongr hl i)).val := by
      have he := Equiv.Perm.extendDomain_apply_image g (Equiv.refl {k // k ∈ t.leaves}) (e i)
      change σ (e i) = (g (e i)).val at he
      rw [he]
      simp [g]
    rw [List.getElem_map]
    exact hh

/-- Identify the permutations supported on the leaf set with their resulting drawings. -/
private noncomputable def drawingPermEquiv (t : PlaneTree ℕ) (hd : t.leaves.Nodup) :
    {σ : Equiv.Perm ℕ // (∀ k ∉ t.leaves, σ k = k) ∧ Swapped (t.relabel σ) t} ≃ Drawings t := by
  refine Equiv.ofBijective
    (fun σ => ⟨t.relabel σ.val, σ.property.2, orderedShape_relabel t σ.val⟩) ⟨?_, ?_⟩
  · intro σ τ he
    have he' : t.relabel σ.val = t.relabel τ.val := congrArg Subtype.val he
    apply Subtype.ext
    ext k
    by_cases hk : k ∈ t.leaves
    · exact relabel_eq_on_leaves he' hk
    · rw [σ.property.1 k hk, τ.property.1 k hk]
  · intro d
    obtain ⟨σ, hout, he⟩ := exists_relabel_of_drawing d hd
    exact ⟨⟨σ, hout, he.symm ▸ d.property.1⟩, Subtype.ext he⟩

private theorem balanced_perms (n : ℕ) (hn : 0 < n) :
    Nat.card {σ : Equiv.Perm ℕ // (∀ k, n ≤ k → σ k = k) ∧
      Swapped ((maximallyBalanced 0 n).relabel σ) (maximallyBalanced 0 n)} =
      2 ^ (n - 1 - balancedIndex n) := by
  let t := maximallyBalanced 0 n
  have hl : t.leaves = (Finset.range n).val := balanced_range n hn
  have hd : t.leaves.Nodup := hl.symm ▸ (Finset.range n).nodup
  let e := drawingPermEquiv t hd
  have hf (k : ℕ) : k ∉ t.leaves ↔ n ≤ k := by
    rw [hl]
    change k ∉ Finset.range n ↔ _
    simp
  have he :
      {σ : Equiv.Perm ℕ // (∀ k, n ≤ k → σ k = k) ∧ Swapped (t.relabel σ) t} ≃
        {σ : Equiv.Perm ℕ // (∀ k ∉ t.leaves, σ k = k) ∧ Swapped (t.relabel σ) t} :=
    Equiv.subtypeEquivRight (fun _ => by simp only [hf])
  exact (Nat.card_congr (he.trans e)).trans (balanced_drawings 0 n hn)

end Helpers

/-- **Minimum Colless index** (Coronado, Fischer, Herbst, Rosselló and Wicke 2020). Let $c_n$ be
the least Colless index of a rooted bifurcating tree with $n$ leaves, the minimum over the trees
on the leaves $0, \dots, n - 1$, and let $k_n = \lceil \log_2 n \rceil$.
Here $n$ is a positive integer, and $m,p,\ell$ and all exponents $m_j$ in the binary expansion are
nonnegative integers.

* *Recurrence.* $c_1 = 0$ and, for every $n \ge 2$, $c_n$ is the least value of
  $c_{n_a} + c_{n_b} + n_a - n_b$ over $n_a \ge n_b \ge 1$ with $n_a + n_b = n$, and equals
  $c_{\lceil n/2 \rceil} + c_{\lfloor n/2 \rfloor} + \lceil n/2 \rceil - \lfloor n/2 \rfloor$;
  equivalently, $c_{2n} = 2 c_n$ and $c_{2n+1} = c_{n+1} + c_n + 1$ for every $n \ge 1$.
* *Maximally balanced tree.* For $n \ge 1$, the maximally balanced tree on the leaves
  $0, \dots, n - 1$ has Colless index $c_n$.
* *Binary closed form.* If $n = \sum_{j=1}^{\ell} 2^{m_j}$ with $\ell \ge 1$ and
  $m_1 > \dots > m_\ell$, then $c_n = \sum_{j=2}^{\ell} 2^{m_j} (m_1 - m_j - 2(j - 2))$.
* *Takagi-curve form.* With $s(x)$ the distance from $x$ to the nearest integer and
  $\mathcal{T}(x) = \sum_{i \ge 0} 2^{-i} s(2^i x)$ the Takagi function, for every $n \ge 1$,
  $c_n = \sum_{j=1}^{k_n - 1} 2^j s(2^{-j} n) = 2^{k_n - 1}\, \mathcal{T}(n / 2^{k_n - 1} - 1)$.
* *Properties.* For every $m \ge 0$, $c_{2^m + 1} = m$; for every $n \ge 1$,
  $c_n < 2^{k_n} / 3$ and $c_n < n / 2$; for $m \ge 1$ and $1 \le p \le 2^m - 1$,
  $c_{2^m + p} = c_{2^{m+1} - p}$.
* *Automorphisms.* For every $n \ge 1$, $c_n = n - 1 - \log_2 A$, where $A$ is the number of
  automorphisms of the maximally balanced tree with $n$ leaves, counted as the permutations of
  its leaves that map it to itself up to exchanging children.

Source: T. M. Coronado, M. Fischer, L. Herbst, F. Rosselló and K. Wicke, "On the minimum value
of the Colless index and the bifurcating trees that achieve it", Journal of Mathematical
Biology 80 (2020), 1993–2054, https://doi.org/10.1007/s00285-020-01488-9; in the manuscript,
arXiv:1907.05064v2: Lemma 2 (p. 8), Theorem 1 and Corollary 2 (p. 11), Corollary 3 and
Theorem 2 (p. 12), Theorem 3 (p. 15) and Corollaries 4 and 5 (p. 17). -/
public theorem minimum_collessIndex (c : ℕ → ℕ)
    (hc : ∀ n, c n = sInf (Set.range (RootedBinaryTree.collessIndex (X := Finset.range n)))) :
    c 1 = 0 ∧
    (∀ n, 2 ≤ n →
      IsLeast {x | ∃ na nb, nb ≤ na ∧ 1 ≤ nb ∧ na + nb = n ∧ x = c na + c nb + (na - nb)}
        (c n) ∧
      c n = c ((n + 1) / 2) + c (n / 2) + ((n + 1) / 2 - n / 2)) ∧
    (∀ n, 1 ≤ n → c (2 * n) = 2 * c n ∧ c (2 * n + 1) = c (n + 1) + c n + 1) ∧
    (∀ n, 1 ≤ n → (maximallyBalanced 0 n).leaves = (Finset.range n).val ∧
      (maximallyBalanced 0 n).collessIndex = c n) ∧
    (∀ (n ℓ : ℕ) (m : ℕ → ℕ), 1 ≤ ℓ → (∀ i j, 1 ≤ i → i < j → j ≤ ℓ → m j < m i) →
      n = ∑ j ∈ Finset.Icc 1 ℓ, 2 ^ m j →
      (c n : ℤ) = ∑ j ∈ Finset.Icc 2 ℓ, 2 ^ m j * ((m 1 : ℤ) - m j - 2 * ((j : ℤ) - 2))) ∧
    (∀ n, 1 ≤ n →
      (c n : ℝ) = ∑ j ∈ Finset.Icc 1 (Nat.clog 2 n - 1),
        (2 : ℝ) ^ j * |(n : ℝ) / 2 ^ j - round ((n : ℝ) / 2 ^ j)| ∧
      (c n : ℝ) = (2 : ℝ) ^ ((Nat.clog 2 n : ℤ) - 1) *
        ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i *
          |2 ^ i * ((n : ℝ) / 2 ^ ((Nat.clog 2 n : ℤ) - 1) - 1) -
            round (2 ^ i * ((n : ℝ) / 2 ^ ((Nat.clog 2 n : ℤ) - 1) - 1))|) ∧
    (∀ m, c (2 ^ m + 1) = m) ∧
    (∀ n, 1 ≤ n → (c n : ℝ) < (2 : ℝ) ^ Nat.clog 2 n / 3) ∧
    (∀ n, 1 ≤ n → (c n : ℝ) < n / 2) ∧
    (∀ m p, 1 ≤ m → 1 ≤ p → p ≤ 2 ^ m - 1 → c (2 ^ m + p) = c (2 ^ (m + 1) - p)) ∧
    (∀ n, 1 ≤ n → (c n : ℝ) = n - 1 - Real.logb 2 (Nat.card {σ : Equiv.Perm ℕ //
      (∀ k, n ≤ k → σ k = k) ∧
      Relation.EqvGen PlaneTree.Swap ((maximallyBalanced 0 n).relabel σ)
        (maximallyBalanced 0 n)}))
    := by
  have heq (n : ℕ) (hn : 0 < n) : c n = balancedIndex n := minimum_eq c hc n hn
  refine ⟨(heq 1 (by decide)).trans (by simp [balancedIndex]), minimum_split c heq,
    minimum_parity c heq, minimum_tree c heq, ?binary, ?curve, ?power, ?bound, ?half, ?symmetry,
    ?automorphisms⟩
  case binary =>
    intro n ℓ m hℓ hd hn
    subst n
    obtain ⟨hl, _⟩ := binary_bounds ℓ m hℓ hd
    rw [heq _ (lt_of_lt_of_le (by positivity) hl)]
    exact balanced_binary ℓ m hℓ hd
  case curve =>
    intro n hn
    rw [heq n hn]
    exact balanced_takagi n hn
  case power =>
    intro m
    rw [heq _ (by positivity), balanced_pow_add_one]
  case bound =>
    intro n hn
    by_cases h : n = 1
    · subst n
      rw [heq 1 (by decide)]
      norm_num [balancedIndex]
    · obtain ⟨hl, hu, hm⟩ := clog_block n (by omega)
      rw [heq n hn, balanced_gaps (Nat.clog 2 n - 1) n hl.le (by rwa [hm])]
      have hb := gaps_bound (Nat.clog 2 n - 1) n
      rw [hm] at hb
      have hb' : (3 : ℝ) * gaps (Nat.clog 2 n - 1) n < (2 : ℝ) ^ Nat.clog 2 n := by
        exact_mod_cast hb
      linarith
  case half =>
    intro n hn
    rw [heq n hn]
    have hx := balanced_lt_half n hn
    have hh : 2 * balancedIndex n < n := by split at hx <;> omega
    have hh' : (2 : ℝ) * balancedIndex n < n := by exact_mod_cast hh
    linarith
  case symmetry =>
    intro m p _ _ hp
    have hm : 0 < 2 ^ m := by positivity
    have he : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' _ _
    rw [heq _ (by omega), heq _ (by omega)]
    exact balanced_reflect m p (by omega)
  case automorphisms =>
    intro n hn
    rw [heq n hn, balanced_perms n hn]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have h := balanced_lt_half n hn
    have hh : balancedIndex n ≤ n - 1 := by split at h <;> omega
    push_cast [Nat.cast_sub hh, Nat.cast_sub hn]
    ring

end WantedExt.Biology.MinimumCollessIndexWanted
