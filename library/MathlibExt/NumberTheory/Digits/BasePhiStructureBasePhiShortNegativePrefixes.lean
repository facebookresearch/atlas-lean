/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiShortEndBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Short negative prefixes in base phi

Use the coordinate `s` of `basePhi_negative_window`, the value of the negative part times `φ`.
The first three digits cut its range at `2 - φ`, `φ - 1`, `1` and `3 - φ`. Below `1` each
lattice point gives three consecutive integers, and above `1` it gives just one. Two changes
of integer coordinates identify the resulting strips with generalized Beatty sets.
-/

open scoped goldenRatio

namespace MetaMathlibExt

namespace NegativePrefix

/-- Values of a linear form on lattice points with positive first coordinate in a strip. -/
private def strip (p q r : ℤ) (l u : ℝ) : Set ℤ :=
  {x | ∃ c b : ℤ, 0 < c ∧ l ≤ c * φ - b ∧ c * φ - b < u ∧ x = p * b + q * c + r}

private theorem positive_error {c b : ℤ} (hc : 0 < c) (hl : 0 ≤ c * φ - b) :
    0 < c * φ - b :=
  sub_pos.mpr ((sub_nonneg.mp hl).lt_of_ne
    ((Real.goldenRatio_irrational.intCast_mul hc.ne').ne_int b).symm)

private theorem full_strip (p q r : ℤ) : strip p q r 0 1 = beattySet p q r := by
  ext x
  constructor
  · rintro ⟨c, b, hc, hl, hu, rfl⟩
    have hb := Int.floor_eq_iff.mpr ⟨sub_nonneg.mp hl, sub_lt_iff_lt_add'.mp hu⟩
    refine ⟨c.toNat, by omega, ?_⟩
    rw [generalizedBeatty, ← Int.cast_natCast, Int.toNat_of_nonneg hc.le, hb]
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n, ⌊(n : ℝ) * φ⌋, by omega, ?_, ?_, rfl⟩ <;> rw [Int.cast_natCast]
    · exact sub_nonneg.mpr (Int.floor_le _)
    · exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)

-- The substitution (c,b) = (m+1,m+n+1) reverses the error coordinate:
-- φ (cφ-b) = 1 - (nφ-m). Neither of the lower endpoints used here is attained.
private theorem reversed_strip (p q r : ℤ) {l u : ℝ} (hl : 0 ≤ l) (hu : φ * l + u = 1)
    (hne : ∀ c b : ℤ, 0 < c → (c : ℝ) * φ - b ≠ l) :
    strip p q r l (φ - 1) = strip (p + q) p (p + q + r) 0 u := by
  have hφ := Real.one_lt_goldenRatio
  have scale (c b : ℤ) : φ * (c * φ - b) = 1 - (↑(b - c : ℤ) * φ - ↑(c - 1 : ℤ)) := by
    push_cast
    linear_combination (c : ℝ) * Real.goldenRatio_sq
  have htop : φ * (φ - 1) = 1 := by nlinarith [Real.goldenRatio_sq]
  ext x
  constructor
  · rintro ⟨c, b, hc, h1, h2, rfl⟩
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    have hb : (c : ℝ) < b := by nlinarith
    have h3 := mul_lt_mul_of_pos_left (h1.lt_of_ne (hne c b hc).symm) Real.goldenRatio_pos
    have h4 := mul_lt_mul_of_pos_left h2 Real.goldenRatio_pos
    refine ⟨b - c, c - 1, sub_pos.mpr (by exact_mod_cast hb), ?_, ?_, by ring⟩ <;>
      linarith [scale c b]
  · rintro ⟨n, m, hn, h1, h2, rfl⟩
    have hpos := positive_error hn h1
    have hnm : (0 : ℝ) < n := by exact_mod_cast hn
    have hu' : u ≤ 1 := by nlinarith
    have hm : (-1 : ℝ) < m := by nlinarith
    have hm' : (-1 : ℤ) < m := by exact_mod_cast hm
    have he := scale (m + 1) (m + n + 1)
    rw [show m + n + 1 - (m + 1) = n by ring, add_sub_cancel_right] at he
    refine ⟨m + 1, m + n + 1, by omega, ?_, ?_, by ring⟩
    · apply (mul_le_mul_iff_right₀ Real.goldenRatio_pos).mp
      linarith
    · apply (mul_lt_mul_iff_right₀ Real.goldenRatio_pos).mp
      linarith

-- The substitution (c,b) = (m+n,2m+n) scales the error by 2-φ.
private theorem small_strip (p q r : ℤ) :
    strip p q r 0 (2 - φ) = beattySet (2 * p + q) (p + q) r := by
  rw [← full_strip]
  have hφ := Real.one_lt_goldenRatio
  have hp : 0 < φ + 1 := by linarith
  have htop : (φ + 1) * (2 - φ) = 1 := by nlinarith [Real.goldenRatio_sq]
  have scale (c b : ℤ) :
      (φ + 1) * (c * φ - b) = ↑(2 * c - b : ℤ) * φ - ↑(b - c : ℤ) := by
    push_cast
    linear_combination (c : ℝ) * Real.goldenRatio_sq
  ext x
  constructor
  · rintro ⟨c, b, hc, h1, h2, rfl⟩
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have hb : (b : ℝ) < 2 * c := by nlinarith [Real.goldenRatio_lt_two]
    have hb' : b < 2 * c := by exact_mod_cast hb
    refine ⟨2 * c - b, b - c, by omega, ?_, ?_, by ring⟩ <;> rw [← scale]
    · exact mul_nonneg hp.le h1
    · exact (mul_lt_mul_of_pos_left h2 hp).trans_eq htop
  · rintro ⟨n, m, hn, h1, h2, rfl⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm : (-1 : ℝ) < m := by nlinarith
    have hm' : (-1 : ℤ) < m := by exact_mod_cast hm
    have he := scale (m + n) (2 * m + n)
    rw [show 2 * (m + n) - (2 * m + n) = n by ring,
      show 2 * m + n - (m + n) = m by ring] at he
    refine ⟨m + n, 2 * m + n, by omega, ?_, ?_, by ring⟩
    · exact nonneg_of_mul_nonneg_right (he.trans_ge h1) hp
    · apply (mul_lt_mul_iff_right₀ hp).mp
      rwa [he, htop]

private theorem middle_strip (r : ℤ) :
    strip 1 2 r (φ - 1) 1 = beattySet₀ 4 3 (3 + r) := by
  have hφ := Real.one_lt_goldenRatio
  have hφ' := Real.goldenRatio_lt_two
  have he : strip 1 2 (3 + r) 0 (2 - φ) = beattySet 4 3 (3 + r) := small_strip 1 2 _
  ext x
  constructor
  · rintro ⟨c, b, hc, h1, h2, rfl⟩
    by_cases h : c = 1
    · subst c
      push_cast at h1 h2
      have hb : (0 : ℝ) < b := by linarith
      have hb' : (b : ℝ) ≤ 1 := by linarith
      have : b = 1 := by
        have : 0 < b := by exact_mod_cast hb
        have : b ≤ 1 := by exact_mod_cast hb'
        omega
      exact ⟨0, by simp [generalizedBeatty, this]⟩
    · have hx : 1 * b + 2 * c + r ∈ beattySet 4 3 (3 + r) := by
        rw [← he]
        refine ⟨c - 1, b - 1, by omega, ?_, ?_, by ring⟩ <;> push_cast <;> linarith
      obtain ⟨n, -, hn⟩ := hx
      exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact ⟨1, 1, by decide, by push_cast; linarith, by push_cast; linarith,
        by simp [generalizedBeatty]⟩
    | succ n =>
      have hx : generalizedBeatty 4 3 (3 + r) (n + 1) ∈ strip 1 2 (3 + r) 0 (2 - φ) :=
        he.symm ▸ (show generalizedBeatty 4 3 (3 + r) (n + 1) ∈ beattySet 4 3 (3 + r) from
          ⟨n + 1, by omega, rfl⟩)
      obtain ⟨c, b, hc, h1, h2, hx⟩ := hx
      refine ⟨c + 1, b + 1, by omega, ?_, ?_, by omega⟩ <;> push_cast <;> linarith

private theorem lower_strip (r : ℤ) :
    strip 1 2 r 0 (φ - 1) = beattySet 3 1 (3 + r) := by
  rw [reversed_strip 1 2 r (u := 1) le_rfl (by ring)
    (fun c b hc h => (positive_error hc h.ge).ne' h), full_strip]
  rfl

private theorem inner_strip (r : ℤ) :
    strip 1 2 r (2 - φ) (φ - 1) = beattySet 7 4 (3 + r) := by
  have hne (c b : ℤ) (hc : 0 < c) : (c : ℝ) * φ - b ≠ 2 - φ := by
    intro h
    apply (Real.goldenRatio_irrational.intCast_mul (show c + 1 ≠ 0 by omega)).ne_int (b + 2)
    push_cast
    linarith
  rw [reversed_strip 1 2 r (u := 2 - φ) (by linarith [Real.goldenRatio_lt_two])
    (by nlinarith [Real.goldenRatio_sq]) hne, small_strip]
  rfl

-- For s below one, a-c can be -1, 0 or 1. Above one only -1 is possible;
-- replacing b by b+1 brings the coordinate back below one.
private theorem prefix_strips (N : ℕ) (hN : 2 ≤ N) :
    ∃ S, IsBasePhiExpansion N S ∧
      let s := φ * basePhiValue (S.filter (· < 0))
      (∀ l u : ℝ, 0 ≤ l → u ≤ 1 → (l ≤ s ∧ s < u ↔
        (N : ℤ) ∈ strip 1 2 (-1) l u ∪ strip 1 2 0 l u ∪ strip 1 2 1 l u)) ∧
      (∀ l u : ℝ, 0 ≤ l → u ≤ φ - 1 → (l ≤ s - 1 ∧ s - 1 < u ↔
        (N : ℤ) ∈ strip 1 2 (-2) l u)) := by
  obtain ⟨S, hS, hw⟩ := basePhi_negative_window N
  let s := φ * basePhiValue (S.filter (· < 0))
  obtain ⟨a, b, c, hsum, ht, ht', hs, hs', hj, he⟩ := (hw s).mp rfl
  have hφ := Real.one_lt_goldenRatio
  have hc : 0 < c := by
    by_contra! h
    have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast h
    have hb : b ≤ 0 := by exact_mod_cast (show (b : ℝ) ≤ 0 by nlinarith)
    have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    have ha : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
    nlinarith
  have hlow : c - 1 ≤ a := by
    by_contra! h
    have : (a : ℝ) + 2 ≤ c := by exact_mod_cast (show a + 2 ≤ c by omega)
    nlinarith
  refine ⟨S, hS, ?_, ?_⟩
  · intro l u hl hu
    change l ≤ s ∧ s < u ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      have hhigh : a ≤ c + 1 := by
        by_contra! h
        have : (c : ℝ) + 2 ≤ a := by exact_mod_cast (show c + 2 ≤ a by omega)
        nlinarith
      rw [← he] at h1 h2
      rcases (show a = c - 1 ∨ a = c ∨ a = c + 1 by omega) with h | h | h
      · exact Or.inl (Or.inl ⟨c, b, hc, h1, h2, by omega⟩)
      · exact Or.inl (Or.inr ⟨c, b, hc, h1, h2, by omega⟩)
      · exact Or.inr ⟨c, b, hc, h1, h2, by omega⟩
    · have back (r : ℤ) (hr : -1 ≤ r) (hr' : r ≤ 1) (h : (N : ℤ) ∈ strip 1 2 r l u) :
          l ≤ s ∧ s < u := by
        obtain ⟨n, m, hn, h1, h2, hx⟩ := h
        have hp := positive_error hn (hl.trans h1)
        have hr₁ : (-1 : ℝ) ≤ r := by exact_mod_cast hr
        have hr₂ : (r : ℝ) ≤ 1 := by exact_mod_cast hr'
        have hy : s = (n : ℝ) * φ - m := by
          refine (hw _).mpr ⟨n + r, m, n, by omega, ?_, ?_, hp.le, by linarith,
            fun _ => h2.trans_le hu, rfl⟩ <;> push_cast <;> nlinarith
        rwa [hy, and_iff_right h1]
      rintro ((h | h) | h) <;> exact back _ (by decide) (by decide) h
  · intro l u hl hu
    change l ≤ s - 1 ∧ s - 1 < u ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      have hhigh : a < c := by
        by_contra! h
        have hca : (c : ℝ) ≤ a := by exact_mod_cast h
        have hp := positive_error hc (b := b + 1) (by push_cast; linarith)
        push_cast at hp
        have := hj (by nlinarith)
        linarith
      refine ⟨c, b + 1, hc, ?_, ?_, by omega⟩ <;> push_cast <;> linarith
    · rintro ⟨n, m, hn, h1, h2, hx⟩
      have hy : s = (n : ℝ) * φ - m + 1 := by
        refine (hw _).mpr ⟨n - 1, m - 1, n, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          push_cast <;> first | linarith | intro; linarith
      rw [hy, add_sub_cancel_right]
      exact ⟨h1, h2⟩

-- Compare each tail with the weight of its leading digit. The no-adjacency bound
-- is strict, so the tests include equality precisely on the side with digit one.
private theorem digit_cuts {S : Finset ℤ} (hS : IsBergmanExpansion S) :
    let s := φ * basePhiValue (S.filter (· < 0))
    0 ≤ s ∧ s < φ ∧
    ((-1 : ℤ) ∈ S ↔ 1 ≤ s) ∧
    ((-1 : ℤ) ∉ S → ((-2 : ℤ) ∈ S ↔ φ - 1 ≤ s)) ∧
    ((-2 : ℤ) ∉ S → ((-3 : ℤ) ∈ S ↔ 2 - φ ≤ s - if (-1 : ℤ) ∈ S then 1 else 0)) := by
  let tail (k : ℤ) := φ * basePhiValue (S.filter (· < k))
  have bounds (k : ℤ) : 0 ≤ tail k ∧ tail k < φ ^ (k + 1) := by
    have hb : IsBergmanExpansion (S.filter (· < k)) := fun i hi hj =>
      hS i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
    have ht := BasePhiRepresentations.bergman_value_lt hb (k := k)
      (fun _ hi => (Finset.mem_filter.mp hi).2)
    refine ⟨mul_nonneg Real.goldenRatio_pos.le
      (Finset.sum_nonneg fun i _ => (zpow_pos Real.goldenRatio_pos i).le), ?_⟩
    rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_one, mul_comm]
    exact mul_lt_mul_of_pos_left ht Real.goldenRatio_pos
  have step (k : ℤ) : tail (k + 1) = (if k ∈ S then φ ^ (k + 1) else 0) + tail k := by
    by_cases h : k ∈ S
    · have he : S.filter (· < k + 1) = insert k (S.filter (· < k)) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_filter]
        by_cases hi : i = k
        · subst i; simp [h]
        · simp [hi, show i < k + 1 ↔ i < k by omega]
      have hk : k ∉ S.filter (· < k) := by simp
      simp only [tail, basePhiValue, he, Finset.sum_insert hk, ite_eq_left h,
        zpow_add₀ Real.goldenRatio_ne_zero, zpow_one, mul_add, mul_comm φ (φ ^ k)]
    · have he : S.filter (· < k + 1) = S.filter (· < k) := by
        ext i
        by_cases hi : i = k
        · subst i; simp [h]
        · simp [show i < k + 1 ↔ i < k by omega]
      simp [tail, he, h]
  have digit (k : ℤ) : k ∈ S ↔ φ ^ (k + 1) ≤ tail (k + 1) := by
    rw [step]
    by_cases h : k ∈ S
    · simp [h, (bounds k).1]
    · simp [h, (bounds k).2]
  have p1 : φ ^ (-1 : ℤ) = φ - 1 := by
    rw [zpow_neg_one, Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  have p2 : φ ^ (-2 : ℤ) = 2 - φ := by
    rw [show (-2 : ℤ) = -1 + -1 by decide, zpow_add₀ Real.goldenRatio_ne_zero, p1]
    nlinarith [Real.goldenRatio_sq]
  have d1 := digit (-1)
  have d2 := digit (-2)
  have d3 := digit (-3)
  have t1 := step (-1)
  have t2 := step (-2)
  norm_num only [show (-1 : ℤ) + 1 = 0 by decide, show (-2 : ℤ) + 1 = -1 by decide,
    show (-3 : ℤ) + 1 = -2 by decide, zpow_zero, p1, p2] at d1 d2 d3 t1 t2
  refine ⟨(bounds 0).1, by simpa using (bounds 0).2, d1, ?_, ?_⟩
  · intro h
    rw [ite_eq_right h, zero_add] at t1
    exact d2.trans (by rw [← t1])
  · intro h
    rw [ite_eq_right h, zero_add] at t2
    rw [t2] at t1
    exact d3.trans (by change _ ↔ _ ≤ tail 0 - _; rw [t1, add_sub_cancel_left])

end NegativePrefix

open NegativePrefix

/-- **Short prefixes of the negative parts of base phi expansions.** Let $\varphi$ be the golden
ratio. For integers $p, q, r$ let $V(p, q, r) = \{p \lfloor n\varphi \rfloor + qn + r : n \ge 1\}$
and $V_0(p, q, r) = \{p \lfloor n\varphi \rfloor + qn + r : n \ge 0\}$. For a word $w$ of length
$\ell$ let $R_{\cdot w}$ be the set of natural numbers having a base phi expansion whose digits
$d_{-1} d_{-2} \cdots d_{-\ell}$ spell $w$, where $d_i = 1$ if position $i$ carries a digit $1$
and $d_i = 0$ otherwise. Then for every natural number $N \ge 2$:
$N \in R_{\cdot 0}$ if and only if $N \in V(1, 2, -1) \cup V(1, 2, 0) \cup V(1, 2, 1)$;
$N \in R_{\cdot 1}$ if and only if $N \in V(3, 1, 1)$;
$N \in R_{\cdot 10}$ if and only if $N \in V(3, 1, 1)$;
$N \in R_{\cdot 00}$ if and only if $N \in V(3, 1, 2) \cup V(3, 1, 3) \cup V(3, 1, 4)$;
$N \in R_{\cdot 01}$ if and only if $N \in V_0(4, 3, 2) \cup V_0(4, 3, 3) \cup V_0(4, 3, 4)$;
$N \in R_{\cdot 010}$ if and only if $N \in V_0(4, 3, 2) \cup V_0(4, 3, 3) \cup V_0(4, 3, 4)$;
$N \in R_{\cdot 000}$ if and only if $N \in V(4, 3, -1) \cup V(4, 3, 0) \cup V(4, 3, 1)$;
$N \in R_{\cdot 001}$ if and only if $N \in V(7, 4, 2) \cup V(7, 4, 3) \cup V(7, 4, 4)$;
$N \in R_{\cdot 100}$ if and only if $N \in V(4, 3, -2)$; and
$N \in R_{\cdot 101}$ if and only if $N \in V(7, 4, 1)$.

The bound $N \ge 2$ makes the negative part nonempty: the expansion of $1$ is $1$ itself. In the
first equivalence, replacing $(1,2)$ by $(2,1)$ would miss $6$, whose expansion is
$1010 \cdot 0001$, and include $12$, whose expansion is $100000 \cdot 101001$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Proposition 3 (`integers-2024-A24-prop-3`) (not read; unverified). -/
public theorem basePhi_short_negative_prefixes (N : ℕ) (hN : 2 ≤ N) :
    (N ∈ basePhiOccurrences (-1) [0] ↔
      (N : ℤ) ∈ beattySet 1 2 (-1) ∪ beattySet 1 2 0 ∪ beattySet 1 2 1) ∧
    (N ∈ basePhiOccurrences (-1) [1] ↔ (N : ℤ) ∈ beattySet 3 1 1) ∧
    (N ∈ basePhiOccurrences (-1) [1, 0] ↔ (N : ℤ) ∈ beattySet 3 1 1) ∧
    (N ∈ basePhiOccurrences (-1) [0, 0] ↔
      (N : ℤ) ∈ beattySet 3 1 2 ∪ beattySet 3 1 3 ∪ beattySet 3 1 4) ∧
    (N ∈ basePhiOccurrences (-1) [0, 1] ↔
      (N : ℤ) ∈ beattySet₀ 4 3 2 ∪ beattySet₀ 4 3 3 ∪ beattySet₀ 4 3 4) ∧
    (N ∈ basePhiOccurrences (-1) [0, 1, 0] ↔
      (N : ℤ) ∈ beattySet₀ 4 3 2 ∪ beattySet₀ 4 3 3 ∪ beattySet₀ 4 3 4) ∧
    (N ∈ basePhiOccurrences (-1) [0, 0, 0] ↔
      (N : ℤ) ∈ beattySet 4 3 (-1) ∪ beattySet 4 3 0 ∪ beattySet 4 3 1) ∧
    (N ∈ basePhiOccurrences (-1) [0, 0, 1] ↔
      (N : ℤ) ∈ beattySet 7 4 2 ∪ beattySet 7 4 3 ∪ beattySet 7 4 4) ∧
    (N ∈ basePhiOccurrences (-1) [1, 0, 0] ↔ (N : ℤ) ∈ beattySet 4 3 (-2)) ∧
    (N ∈ basePhiOccurrences (-1) [1, 0, 1] ↔ (N : ℤ) ∈ beattySet 7 4 1) := by
  obtain ⟨S, hS, low, high⟩ := prefix_strips N hN
  have occ (w : List ℕ) : N ∈ basePhiOccurrences (-1) w ↔ HasDigitBlock S (-1) w := by
    constructor
    · rintro ⟨T, hT, hw⟩
      rwa [← (IsBasePhiExpansion.iff_eq_of_bergman_value hS.1 hS.2).mp hT]
    · exact fun h => ⟨S, hS, h⟩
  have hφ := Real.one_lt_goldenRatio
  have hφ' := Real.goldenRatio_lt_two
  have hhalf : 2 - φ < φ - 1 := by nlinarith [Real.goldenRatio_sq]
  have z := low 0 1 le_rfl le_rfl
  have o := high 0 (φ - 1) le_rfl le_rfl
  have zz := low 0 (φ - 1) le_rfl (by linarith)
  have zo := low (φ - 1) 1 (by linarith) le_rfl
  have zzz := low 0 (2 - φ) le_rfl (by linarith)
  have zzo := low (2 - φ) (φ - 1) (by linarith) (by linarith)
  have ozz := high 0 (2 - φ) le_rfl hhalf.le
  have ozo := high (2 - φ) (φ - 1) (by linarith) le_rfl
  simp only [full_strip, lower_strip, middle_strip, small_strip, inner_strip]
    at z o zz zo zzz zzo ozz ozo
  obtain ⟨hs, hs', d1, d2, d3⟩ := digit_cuts hS.1
  have adj1 : (-2 : ℤ) ∈ S → (-1 : ℤ) ∉ S := hS.1 (-2)
  have adj2 : (-3 : ℤ) ∈ S → (-2 : ℤ) ∉ S := hS.1 (-3)
  refine ⟨Iff.trans ?_ z, Iff.trans ?_ o, Iff.trans ?_ o, Iff.trans ?_ zz, Iff.trans ?_ zo,
    Iff.trans ?_ zo, Iff.trans ?_ zzz, Iff.trans ?_ zzo, Iff.trans ?_ ozz, Iff.trans ?_ ozo⟩
  all_goals
    clear low high z o zz zo zzz zzo ozz ozo
    rw [occ]
    norm_num [HasDigitBlock]
    grind

end MetaMathlibExt
