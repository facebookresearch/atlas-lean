/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Combinatorics.BinomialPowerBounds

/-!
# Optimal reversal of a chain with limited memory

To run a chain of $t$ steps backwards (for example to backpropagate through time) when only $m$
states can be stored, the least number of forward steps $C(t, m)$ satisfies a dynamic programming
recursion: advance $y$ steps and store the state, reverse the last $t - y$ steps with one slot
less, then reverse the first $y$ steps.

* `chainReversal_cost`: every solution of the recursion has the closed form
  $C(t, m) = r t - \binom{m + r - 1}{m + 1}$, where $r$ is given by
  $\binom{m + r - 2}{m} < t \le \binom{m + r - 1}{m}$, and satisfies $C(t, m) \le m t^{1 + 1/m}$.

## Implementation notes

The closed form is the maximum over $r$ of the linear functions
$r t - \binom{m + r - 1}{m + 1}$; consecutive ones cross at $t = \binom{m + r - 1}{m}$. Pascal's
rule then gives both the lower bound for every split point and the split point that attains it.

## References

* [A. Gruslys, R. Munos, I. Danihelka, M. Lanctot and A. Graves, *Memory-Efficient Backpropagation
  Through Time* (§3.1, pp. 3–4; Appendix B.1, pp. 11–12)][gruslys2016memory]
* A. Griewank and A. Walther, *Algorithm 799: revolve: an implementation of checkpointing for the
  reverse or adjoint mode of computational differentiation*, ACM Transactions on Mathematical
  Software 26(1), 19–45, 2000 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ChainReversal

-- `b k j = (k + j).choose (k + 1)`: with `k + 1` slots and slope `j + 1`, the cost is linear for
-- chain lengths between `b k j` and `b k (j + 1)`.
private def b (k j : ℕ) : ℕ := (k + j).choose (k + 1)

-- The linear pieces `L k r s = r s - (k + r).choose (k + 2)` of the cost with `k + 1` slots.
private def L (k r : ℕ) (s : ℤ) : ℤ := r * s - ((k + r).choose (k + 2) : ℤ)

-- No chain length lies below the first bracket: `b k 0 = 0`.
private lemma b_zero (k : ℕ) : b k 0 = 0 := Nat.choose_eq_zero_of_lt (by omega)

-- The brackets grow by `(k + j).choose k` from slope `j` to slope `j + 1`.
private lemma b_succ (k j : ℕ) : b k (j + 1) = b k j + (k + j).choose k := by
  unfold b
  rw [show k + (j + 1) = (k + j) + 1 by ring, Nat.choose_succ_succ', add_comm]

-- The bracket ends increase with the slope.
private lemma b_mono (k : ℕ) {j j' : ℕ} (h : j ≤ j') : b k j ≤ b k j' :=
  Nat.choose_le_choose _ (by omega)

-- The bracket end of slope `j` is at least `j`.
private lemma le_b (k j : ℕ) : j ≤ b k j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [b_succ]
    have := Nat.choose_pos (show k ≤ k + j by omega)
    omega

-- Pascal's rule across the number of slots.
private lemma b_pascal (k q : ℕ) : b (k + 1) (q + 1) = b k (q + 1) + b (k + 1) q := by
  unfold b
  rw [show k + 1 + (q + 1) = (k + q + 1) + 1 by ring, show k + 1 + 1 = (k + 1) + 1 by ring,
    Nat.choose_succ_succ', show k + (q + 1) = k + q + 1 by ring,
    show k + 1 + q = k + q + 1 by ring]

-- Consecutive pieces differ by `s - b k j`, so they cross at the bracket end `b k j`.
private lemma L_succ_sub (k j : ℕ) (s : ℤ) : L k (j + 1) s - L k j s = s - b k j := by
  unfold L b
  rw [show k + (j + 1) = (k + j) + 1 by ring, show k + 2 = (k + 1) + 1 by ring,
    Nat.choose_succ_succ']
  push_cast
  ring

-- Every chain length `s ≥ 1` lies in one bracket `b k q < s ≤ b k (q + 1)`.
private lemma exists_bracket (k s : ℕ) (hs : 1 ≤ s) : ∃ q, b k q < s ∧ s ≤ b k (q + 1) := by
  classical
  have hex : ∃ r, s ≤ b k r := ⟨s, le_b k s⟩
  set r := Nat.find hex with hr
  have hrs : s ≤ b k r := Nat.find_spec hex
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, b_zero] at hrs
    omega
  refine ⟨r - 1, ?_, by rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hr0)]⟩
  have := Nat.find_min hex (show r - 1 < r by omega)
  omega

-- On a bracket `b k q ≤ s ≤ b k (q + 1)`, the piece of slope `q + 1` is the largest one.
private lemma L_le (k q s : ℕ) (h1 : b k q ≤ s) (h2 : s ≤ b k (q + 1)) (r : ℕ) :
    L k r s ≤ L k (q + 1) s := by
  rcases le_total r (q + 1) with hr | hr
  · have step : ∀ n, n ≤ q + 1 → L k (q + 1 - n) s ≤ L k (q + 1) s := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hj : q + 1 - (n + 1) + 1 = q + 1 - n := by omega
        have hd := L_succ_sub k (q + 1 - (n + 1)) s
        rw [hj] at hd
        have hb : b k (q + 1 - (n + 1)) ≤ s :=
          (b_mono k (show q + 1 - (n + 1) ≤ q by omega)).trans h1
        have := ih (by omega)
        have hb' : ((b k (q + 1 - (n + 1)) : ℕ) : ℤ) ≤ s := by exact_mod_cast hb
        linarith
    have := step (q + 1 - r) (by omega)
    rwa [show q + 1 - (q + 1 - r) = r by omega] at this
  · induction r, hr using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      have hd := L_succ_sub k r s
      have hb : s ≤ b k r := h2.trans (b_mono k hr)
      have hb' : (s : ℤ) ≤ ((b k r : ℕ) : ℤ) := by exact_mod_cast hb
      linarith

-- The cost identity behind the recursion: `y + L k (q + 2) (t - y) + L (k + 1) (q + 1) y` is
-- `L (k + 1) (q + 2) t`.
private lemma L_split (k q : ℕ) (t y : ℤ) :
    y + L k (q + 2) (t - y) + L (k + 1) (q + 1) y = L (k + 1) (q + 2) t := by
  unfold L
  rw [show k + 1 + (q + 2) = (k + q + 2) + 1 by ring, show k + 1 + 2 = (k + 2) + 1 by ring,
    Nat.choose_succ_succ', show k + 1 + (q + 1) = k + q + 2 by ring,
    show k + (q + 2) = k + q + 2 by ring]
  push_cast
  ring

-- Twice `(n + 1).choose 2` is `(n + 1) n`.
private lemma two_mul_choose_two (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 by ring, Nat.choose_succ_succ', Nat.choose_one_right,
      mul_add, ih]
    ring


/-- **The least number of forward steps to reverse a chain with limited memory.** Let $C(t, m)$, for
integers $t, m \ge 1$, satisfy $C(1, m) = 1$, $C(t, 1) = t(t + 1)/2$, and, for $t, m \ge 2$,
$$C(t, m) = \min_{1 \le y < t} \bigl(y + C(t - y, m - 1) + C(y, m)\bigr).$$
Then for all $t, m \ge 1$:

1. there is an integer $r \ge 1$ with $\binom{m + r - 2}{m} < t \le \binom{m + r - 1}{m}$;
2. for every such $r$, $C(t, m) = r t - \binom{m + r - 1}{m + 1}$;
3. $C(t, m) \le m\, t^{1 + 1/m}$.

Source: [A. Gruslys, R. Munos, I. Danihelka, M. Lanctot and A. Graves, *Memory-Efficient
Backpropagation Through Time* (§3.1, the recursion and the boundary value $C(t, 1)$, pp. 3–4;
Appendix B.1, Proposition, pp. 11–12)][gruslys2016memory]: the recursion, its boundary values and
item 3. Derived here: items 1 and 2 and their proofs, and the proof of item 3 from item 2.
Background: A. Griewank and A. Walther, *Algorithm 799: revolve: an implementation of checkpointing
for the reverse or adjoint mode of computational differentiation*, ACM Transactions on Mathematical
Software 26(1), 19–45, 2000 (not read; unverified). -/
theorem chainReversal_cost {C : ℕ → ℕ → ℕ} (h1 : ∀ m, 1 ≤ m → C 1 m = 1)
    (hm1 : ∀ t, 1 ≤ t → 2 * C t 1 = t * (t + 1))
    (hrec : ∀ t m, 2 ≤ t → 2 ≤ m →
      (∀ y, 1 ≤ y → y < t → C t m ≤ y + C (t - y) (m - 1) + C y m) ∧
      ∃ y, 1 ≤ y ∧ y < t ∧ C t m = y + C (t - y) (m - 1) + C y m) :
    (∀ t m, 1 ≤ t → 1 ≤ m →
      ∃ r, 1 ≤ r ∧ (m + r - 2).choose m < t ∧ t ≤ (m + r - 1).choose m) ∧
    (∀ t m r, 1 ≤ t → 1 ≤ m → 1 ≤ r → (m + r - 2).choose m < t →
      t ≤ (m + r - 1).choose m → C t m + (m + r - 1).choose (m + 1) = r * t) ∧
    ∀ t m, 1 ≤ t → 1 ≤ m → (C t m : ℝ) ≤ m * (t : ℝ) ^ (1 + 1 / (m : ℝ)) := by
  -- The cost with `k + 1` slots on a bracket of slope `q + 1`.
  have key : ∀ k s q, 1 ≤ s → b k q < s → s ≤ b k (q + 1) → (C s (k + 1) : ℤ) = L k (q + 1) s := by
    intro k
    induction k with
    | zero =>
      intro s q hs hq1 hq2
      simp only [b, zero_add, Nat.choose_one_right] at hq1 hq2
      obtain rfl : s = q + 1 := by omega
      have hC := hm1 (q + 1) (by omega)
      have hc := two_mul_choose_two q
      unfold L
      simp only [zero_add]
      have : (2 : ℤ) * C (q + 1) 1 = 2 * (((q + 1 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) -
          ((q + 1).choose 2 : ℤ)) := by
        have hC' : (2 : ℤ) * C (q + 1) 1 = (q + 1) * (q + 1 + 1) := by exact_mod_cast hC
        have hc' : (2 : ℤ) * (q + 1).choose 2 = (q + 1) * q := by exact_mod_cast hc
        push_cast
        linear_combination hC' + hc'
      exact mul_left_cancel₀ two_ne_zero this
    | succ k ih =>
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ihs =>
      intro q hs hq1 hq2
      by_cases hs1 : s = 1
      · subst hs1
        have hq : q = 0 := by
          have := le_b (k + 1) q
          omega
        subst hq
        rw [h1 (k + 1 + 1) (by omega)]
        unfold L
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        norm_num
      have hs2 : 2 ≤ s := by omega
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := by
        refine ⟨q - 1, ?_⟩
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h
          have : b (k + 1) (0 + 1) = 1 := by unfold b; simp
          omega
        · omega
      obtain ⟨hall, y0, hy1, hy2, hy0⟩ := hrec s (k + 1 + 1) hs2 (by omega)
      simp only [show k + 1 + 1 - 1 = k + 1 by omega] at hall hy0
      -- Lower and upper bounds on the costs of the two parts.
      have lo1 : ∀ s' : ℕ, 1 ≤ s' → ∀ r, L k r s' ≤ C s' (k + 1) := fun s' hs' r => by
        obtain ⟨q1, hq1, hq1'⟩ := exists_bracket k s' hs'
        rw [ih s' q1 hs' hq1 hq1']
        exact L_le k q1 s' hq1.le hq1' r
      have up1 : ∀ s' q1 : ℕ, 1 ≤ s' → b k q1 ≤ s' → s' ≤ b k (q1 + 1) →
          (C s' (k + 1) : ℤ) ≤ L k (q1 + 1) s' := fun s' q1 hs' ha hb' => by
        obtain ⟨q2, hq2, hq2'⟩ := exists_bracket k s' hs'
        rw [ih s' q2 hs' hq2 hq2']
        exact L_le k q1 s' ha hb' (q2 + 1)
      have lo2 : ∀ y : ℕ, 1 ≤ y → y < s → ∀ r, L (k + 1) r y ≤ C y (k + 1 + 1) :=
          fun y hy hys r => by
        obtain ⟨q1, hq1, hq1'⟩ := exists_bracket (k + 1) y hy
        rw [ihs y hys q1 hy hq1 hq1']
        exact L_le (k + 1) q1 y hq1.le hq1' r
      have up2 : ∀ y q1 : ℕ, 1 ≤ y → y < s → b (k + 1) q1 ≤ y → y ≤ b (k + 1) (q1 + 1) →
          (C y (k + 1 + 1) : ℤ) ≤ L (k + 1) (q1 + 1) y := fun y q1 hy hys ha hb' => by
        obtain ⟨q2, hq2, hq2'⟩ := exists_bracket (k + 1) y hy
        rw [ihs y hys q2 hy hq2 hq2']
        exact L_le (k + 1) q1 y ha hb' (q2 + 1)
      apply le_antisymm
      · -- An optimal split point.
        have e1 := b_pascal k q'
        have e2 := b_pascal k (q' + 1)
        have hD1 := le_b k (q' + 1)
        have hD12 := b_mono k (show q' + 1 ≤ q' + 1 + 1 by omega)
        have hB12 := b_mono (k + 1) (show q' ≤ q' + 1 by omega)
        set B1 := b (k + 1) q'
        set B2 := b (k + 1) (q' + 1)
        set D1 := b k (q' + 1)
        set D2 := b k (q' + 1 + 1)
        set y := max (max 1 B1) (s - D2) with hy
        have hyB1 : B1 ≤ y := le_trans (le_max_right _ _) (le_max_left _ _)
        have hy1' : 1 ≤ y := le_trans (le_max_left _ _) (le_max_left _ _)
        have hyD2 : s - D2 ≤ y := le_max_right _ _
        have hyB2 : y ≤ B2 := max_le (max_le (by omega) hB12) (by omega)
        have hyD1 : y ≤ s - D1 := max_le (max_le (by omega) (by omega)) (by omega)
        have hys : y < s := by omega
        have hC := hall y hy1' hys
        have hC' : (C s (k + 1 + 1) : ℤ) ≤ y + C (s - y) (k + 1) + C y (k + 1 + 1) := by
          exact_mod_cast hC
        have u1 := up1 (s - y) (q' + 1) (by omega) (by omega) (by omega)
        have u2 := up2 y q' hy1' hys hyB1 hyB2
        have hsplit := L_split k q' s y
        rw [show ((s - y : ℕ) : ℤ) = (s : ℤ) - y by push_cast [Nat.cast_sub hys.le]; ring] at u1
        linarith
      · have hC' : (C s (k + 1 + 1) : ℤ) = y0 + C (s - y0) (k + 1) + C y0 (k + 1 + 1) := by
          exact_mod_cast hy0
        have l1 := lo1 (s - y0) (by omega) (q' + 2)
        have l2 := lo2 y0 hy1 hy2 (q' + 1)
        have hsplit := L_split k q' s y0
        rw [show ((s - y0 : ℕ) : ℤ) = (s : ℤ) - y0 by push_cast [Nat.cast_sub hy2.le]; ring] at l1
        linarith
  refine ⟨fun t m ht hm => ?_, fun t m r ht hm hr ha hb' => ?_, fun t m ht hm => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨q, hq1, hq2⟩ := exists_bracket k t ht
    refine ⟨q + 1, by omega, ?_, ?_⟩
    · rw [show k + 1 + (q + 1) - 2 = k + q by omega]
      exact hq1
    · rw [show k + 1 + (q + 1) - 1 = k + (q + 1) by omega]
      exact hq2
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    have e1 : k + 1 + (q + 1) - 2 = k + q := by omega
    have e2 : k + 1 + (q + 1) - 1 = k + (q + 1) := by omega
    rw [e1] at ha
    rw [e2] at hb' ⊢
    have := key k t q ht ha hb'
    unfold L at this
    rw [show k + 1 + 1 = k + 2 by rfl]
    zify
    push_cast at this ⊢
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨q, hq1, hq2⟩ := exists_bracket k t ht
    have hv := key k t q ht hq1 hq2
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht0 : (0 : ℝ) < t := by linarith
    -- The cost is at most `(q + 1) t`.
    have hCle : (C t (k + 1) : ℝ) ≤ (q + 1) * t := by
      have : (C t (k + 1) : ℤ) ≤ (q + 1) * t := by
        rw [hv]; unfold L; push_cast
        linarith [show (0 : ℤ) ≤ ((k + (q + 1)).choose (k + 2) : ℤ) by positivity]
      exact_mod_cast this
    have hsplit : (t : ℝ) ^ (1 + 1 / ((k + 1 : ℕ) : ℝ)) = t * t ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_add ht0, Real.rpow_one]
    have hroot : (1 : ℝ) ≤ t ^ (1 / ((k + 1 : ℕ) : ℝ)) := Real.one_le_rpow htR (by positivity)
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have hC := hm1 t ht
      have hC' : (2 : ℝ) * C t 1 = t * (t + 1) := by exact_mod_cast hC
      rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, show (1 : ℝ) + 1 / 1 = 2 by norm_num,
        Real.rpow_two]
      nlinarith
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      rw [hsplit]
      have : (C t (k + 1) : ℝ) ≤ t := by simpa using hCle
      have hm : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
      have h3 : (t : ℝ) ≤ t * t ^ (1 / ((k + 1 : ℕ) : ℝ)) := by nlinarith
      have h4 : t * t ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) * (t * t ^ (1 / ((k + 1 : ℕ) : ℝ))) := by
        have : (0 : ℝ) ≤ t * t ^ (1 / ((k + 1 : ℕ) : ℝ)) := by positivity
        nlinarith
      linarith
    -- With `q ≥ 1`: `t > (k + q).choose (k + 1) ≥ ((q + 1) / (k + 1)) ^ (k + 1)`.
    have hN : k + 1 ≤ k + q := by omega
    have hdiv := Nat.div_pow_le_choose hN
    have hlt : ((k + q).choose (k + 1) : ℝ) < t := by exact_mod_cast hq1
    have hkR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hx0 : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
    have hxle : ((q + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ hkR.le
      exact_mod_cast (show q + 1 ≤ k + q by omega)
    have hpow : (((q + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) ≤ t :=
      ((pow_le_pow_left₀ hx0 hxle _).trans hdiv).trans hlt.le
    have hr : ((q + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ t ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
      have := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by
        positivity)
      rw [one_div] at this ⊢
      rwa [Real.pow_rpow_inv_natCast hx0 (by omega)] at this
    have hr' : ((q + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * t ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
      rwa [div_le_iff₀ hkR, mul_comm] at hr
    rw [hsplit]
    push_cast at hr' hCle ⊢
    nlinarith

end Cslib.Algorithms.Lean.ChainReversal
