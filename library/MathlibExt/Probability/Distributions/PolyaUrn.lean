/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Distributions.BetaBinomial

/-!
# The Pólya urn

An urn holds `b` blue and `w` white balls. At each step a ball is drawn uniformly at random and
put back together with a new ball of the same colour, so that after `t` steps the urn holds
`b + w + t` balls. `polyaUrnReal b w t k` is the probability that it then holds `k` blue balls
(Eggenberger and Pólya 1923). Drawing blue from `k` blue balls among `T = b + w + t` has
probability `k / T`, so the law satisfies
`P_{t+1}(k) = P_t(k) (T - k) / T + P_t(k - 1) (k - 1) / T` from `P_0 = δ_b`.

## Main results

* `polyaUrnReal_eq_betaBinomialPMF`: for `b + w > 0`, the number of blue balls after `t` steps is
  `b` plus a beta-binomial variable with `t` trials and shape parameters `b` and `w`
  (`ProbabilityTheory.betaBinomialPMF`), so the urn law inherits the beta-binomial normalization
  and moments.
* `polyaUrnReal_pos`: with balls of both colours, every count `b ≤ k ≤ b + t` has positive
  probability.
* `polyaUrnReal_zero_left`, `polyaUrnReal_zero_right`: an urn with balls of one colour only keeps
  them.
* `sum_Ioo_polyaUrnReal`: summed over the mixed initial compositions of an urn of `T₀` balls, the
  laws give the same weight to every mixed count.
* `polyaUrnReal_one_left_mul_choose`: from one blue and `w` white balls, `a + 1` blue balls after
  `t` steps have probability `C(w + t - a - 1, t - a) / C(w + t, t)`.

## References

* F. Eggenberger, G. Pólya, *Über die Statistik verketteter Vorgänge*, Z. Angew. Math. Mech. 3
  (1923), 279–289.
* N. L. Johnson, S. Kotz, *Urn Models and Their Application*, Wiley (1977), ch. 4.
* I. Dewan, H. Uecker, *Evolutionary rescue of bacterial populations by heterozygosity on
  multicopy plasmids*, J. Math. Biol. 90 (2025), article 26, Proposition 1.
-/

@[expose] public section

open Finset Polynomial

namespace ProbabilityTheory

/-- The **Pólya urn** law: the probability that an urn started with `b` blue and `w` white balls
holds `k` blue balls after `t` steps, where each step draws a ball uniformly at random and puts it
back together with a new ball of the same colour. From `k` blue balls among `T = b + w + t`, the
next step draws blue with probability `k / T`. -/
noncomputable def polyaUrnReal (b w : ℕ) : ℕ → ℕ → ℝ
  | 0, k => if k = b then 1 else 0
  | t + 1, k => polyaUrnReal b w t k * (((b + w + t : ℕ) - k : ℝ) / (b + w + t : ℕ)) +
      if k = 0 then 0 else polyaUrnReal b w t (k - 1) * (((k : ℝ) - 1) / (b + w + t : ℕ))

theorem polyaUrnReal_zero (b w k : ℕ) : polyaUrnReal b w 0 k = if k = b then 1 else 0 := rfl

theorem polyaUrnReal_succ (b w t k : ℕ) :
    polyaUrnReal b w (t + 1) k =
      polyaUrnReal b w t k * (((b + w + t : ℕ) - k : ℝ) / (b + w + t : ℕ)) +
        if k = 0 then 0 else polyaUrnReal b w t (k - 1) * (((k : ℝ) - 1) / (b + w + t : ℕ)) :=
  rfl

-- The Pólya urn law is nonnegative, and it gives positive probability only to counts
-- `b ≤ k ≤ b + t`.
theorem polyaUrnReal_nonneg_and_support (b w t : ℕ) :
    ∀ k, 0 ≤ polyaUrnReal b w t k ∧ (polyaUrnReal b w t k ≠ 0 → b ≤ k ∧ k ≤ b + t) := by
  induction t with
  | zero =>
    intro k
    rw [polyaUrnReal_zero]
    split_ifs with h
    · exact ⟨zero_le_one, fun _ => ⟨h.ge, by omega⟩⟩
    · exact ⟨le_rfl, fun h' => absurd rfl h'⟩
  | succ t ih =>
    intro k
    have hT : (0 : ℝ) ≤ (b + w + t : ℕ) := Nat.cast_nonneg _
    have h1 : 0 ≤ polyaUrnReal b w t k * (((b + w + t : ℕ) - k : ℝ) / (b + w + t : ℕ)) := by
      by_cases hk : polyaUrnReal b w t k = 0
      · rw [hk, zero_mul]
      · have hs := (ih k).2 hk
        refine mul_nonneg (ih k).1 (div_nonneg ?_ hT)
        have : (k : ℝ) ≤ (b + w + t : ℕ) := by exact_mod_cast (by omega : k ≤ b + w + t)
        linarith
    have h2 : 0 ≤ if k = 0 then (0 : ℝ) else
        polyaUrnReal b w t (k - 1) * (((k : ℝ) - 1) / (b + w + t : ℕ)) := by
      split_ifs with hk
      · exact le_rfl
      · refine mul_nonneg (ih (k - 1)).1 (div_nonneg ?_ hT)
        have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
        linarith
    refine ⟨by rw [polyaUrnReal_succ]; exact add_nonneg h1 h2, fun hne => ?_⟩
    rw [polyaUrnReal_succ] at hne
    by_cases hk : polyaUrnReal b w t k = 0
    · rw [hk, zero_mul, zero_add] at hne
      split_ifs at hne with hk0
      · exact absurd rfl hne
      · have hne' : polyaUrnReal b w t (k - 1) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
        have := (ih (k - 1)).2 hne'
        omega
    · have := (ih k).2 hk
      omega

theorem polyaUrnReal_nonneg (b w t k : ℕ) : 0 ≤ polyaUrnReal b w t k :=
  (polyaUrnReal_nonneg_and_support b w t k).1

theorem polyaUrnReal_eq_zero_of_lt {b w t k : ℕ} (h : b + t < k) : polyaUrnReal b w t k = 0 := by
  by_contra hne
  have := (polyaUrnReal_nonneg_and_support b w t k).2 hne
  omega

/-- **Positivity.** For an urn with balls of both colours (`b ≥ 1`, `w ≥ 1`), every count
`b ≤ k ≤ b + t` of blue balls after `t` steps has positive probability. -/
theorem polyaUrnReal_pos {b w : ℕ} (hb : 1 ≤ b) (hw : 1 ≤ w) (t : ℕ) :
    ∀ k, b ≤ k → k ≤ b + t → 0 < polyaUrnReal b w t k := by
  induction t with
  | zero =>
    intro k h1 h2
    rw [polyaUrnReal_zero, ite_eq_left (by omega)]
    exact zero_lt_one
  | succ t ih =>
    intro k h1 h2
    have hT : (0 : ℝ) < (b + w + t : ℕ) := by exact_mod_cast (by omega : 0 < b + w + t)
    rw [polyaUrnReal_succ]
    rcases Nat.lt_or_ge k (b + t + 1) with hk | hk
    · have hpos := ih k h1 (by omega)
      have : (k : ℝ) + 1 ≤ (b + w + t : ℕ) := by exact_mod_cast (by omega : k + 1 ≤ b + w + t)
      have h1' : 0 < polyaUrnReal b w t k * (((b + w + t : ℕ) - k : ℝ) / (b + w + t : ℕ)) :=
        mul_pos hpos (div_pos (by linarith) hT)
      have h2' : 0 ≤ if k = 0 then (0 : ℝ) else
          polyaUrnReal b w t (k - 1) * (((k : ℝ) - 1) / (b + w + t : ℕ)) := by
        split_ifs with hk0
        · exact le_rfl
        · refine mul_nonneg (polyaUrnReal_nonneg _ _ _ _) (div_nonneg ?_ hT.le)
          have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
          linarith
      linarith
    · have hk' : k = b + t + 1 := by omega
      subst hk'
      have hpos := ih (b + t) (by omega) le_rfl
      have h1' : 0 ≤ polyaUrnReal b w t (b + t + 1) *
          (((b + w + t : ℕ) - (b + t + 1 : ℕ) : ℝ) / (b + w + t : ℕ)) := by
        rw [polyaUrnReal_eq_zero_of_lt (by omega), zero_mul]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      have : (1 : ℝ) ≤ (b + t : ℕ) := by exact_mod_cast (by omega : 1 ≤ b + t)
      have h2' : 0 < polyaUrnReal b w t (b + t) *
          ((((b + t + 1 : ℕ) : ℝ) - 1) / (b + w + t : ℕ)) := by
        refine mul_pos hpos (div_pos ?_ hT)
        push_cast at this ⊢
        linarith
      linarith

/-- An urn without blue balls never gets one: `polyaUrnReal 0 w t k = [k = 0]` for `w ≥ 1`. -/
theorem polyaUrnReal_zero_left {w : ℕ} (hw : 1 ≤ w) (t k : ℕ) :
    polyaUrnReal 0 w t k = if k = 0 then 1 else 0 := by
  induction t generalizing k with
  | zero => rw [polyaUrnReal_zero]
  | succ t ih =>
    have hT : ((0 + w + t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 + w + t ≠ 0)
    rw [polyaUrnReal_succ]
    simp only [ih]
    rcases k with _ | k
    · simp only [↓reduceIte, one_mul, Nat.cast_zero, sub_zero, add_zero]
      exact div_self hT
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_mul, zero_add, Nat.add_sub_cancel]
      split_ifs with hk
      · subst hk; simp
      · exact zero_mul _

/-- An urn without white balls never gets one: `polyaUrnReal b 0 t k = [k = b + t]` for
`b ≥ 1`. -/
theorem polyaUrnReal_zero_right {b : ℕ} (hb : 1 ≤ b) (t k : ℕ) :
    polyaUrnReal b 0 t k = if k = b + t then 1 else 0 := by
  induction t generalizing k with
  | zero => rw [polyaUrnReal_zero, add_zero]
  | succ t ih =>
    have hT : ((b + 0 + t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : b + 0 + t ≠ 0)
    rw [polyaUrnReal_succ]
    simp only [ih]
    by_cases hk : k = b + (t + 1)
    · subst hk
      have h1 : b + (t + 1) ≠ b + t := by omega
      have h2 : b + (t + 1) ≠ 0 := by omega
      have h3 : b + (t + 1) - 1 = b + t := by omega
      have hT' : ((b + t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : b + t ≠ 0)
      simp only [h1, h2, h3, ↓reduceIte, zero_mul, zero_add, one_mul, add_zero]
      rw [div_eq_one_iff_eq hT']
      push_cast
      ring
    · rw [ite_eq_right hk]
      by_cases hk' : k = b + t
      · subst hk'
        have h3 : b + t - 1 ≠ b + t := by omega
        simp [h3]
      · simp only [hk', ↓reduceIte, zero_mul, zero_add]
        split_ifs with h0 h1
        · rfl
        · omega
        · exact zero_mul _

-- The beta-binomial masses satisfy the urn recursion.
private lemma betaBinomialPMF_succ {α β : ℝ} (h : 0 < α + β) (t x : ℕ) :
    betaBinomialPMF (t + 1) α β x =
      betaBinomialPMF t α β x * ((β + t - x) / (α + β + t)) +
        if x = 0 then 0 else betaBinomialPMF t α β (x - 1) * ((α + x - 1) / (α + β + t)) := by
  have hD : (ascPochhammer ℝ t).eval (α + β) ≠ 0 := (ascPochhammer_pos t _ h).ne'
  have hT : α + β + t ≠ 0 := by positivity
  have hD' : (ascPochhammer ℝ (t + 1)).eval (α + β) =
      (ascPochhammer ℝ t).eval (α + β) * (α + β + t) := ascPochhammer_succ_eval _ _
  unfold betaBinomialPMF
  rw [hD']
  rcases Nat.lt_or_ge (t + 1) x with hx | hx
  · -- `x > t + 1`: every term vanishes
    rw [Nat.choose_eq_zero_of_lt hx, Nat.choose_eq_zero_of_lt (by omega),
      ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rcases Nat.eq_zero_or_pos x with hx0 | hx0
  · subst hx0
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ascPochhammer_zero, eval_one,
      Nat.sub_zero, ↓reduceIte, add_zero, Nat.cast_zero, sub_zero]
    rw [show t + 1 = t + 1 from rfl, ascPochhammer_succ_eval]
    field_simp
  · rw [ite_eq_right (by omega)]
    have hc : ((t + 1).choose x : ℝ) = (t.choose x : ℝ) + (t.choose (x - 1) : ℝ) := by
      have := Nat.choose_succ_succ' t (x - 1)
      rw [show x - 1 + 1 = x by omega] at this
      rw [this]; push_cast; ring
    have hαx : (ascPochhammer ℝ x).eval α = (ascPochhammer ℝ (x - 1)).eval α * (α + x - 1) := by
      have := ascPochhammer_succ_eval (S := ℝ) (x - 1) α
      rw [show x - 1 + 1 = x by omega] at this
      rw [this]; push_cast [Nat.cast_sub (by omega : 1 ≤ x)]; ring
    have hβx : (ascPochhammer ℝ (t + 1 - x)).eval β =
        (ascPochhammer ℝ (t - (x - 1))).eval β := by
      rw [show t + 1 - x = t - (x - 1) by omega]
    rcases Nat.lt_or_ge t x with htx | htx
    · -- `x = t + 1`
      have hxt : x = t + 1 := by omega
      subst hxt
      rw [Nat.choose_eq_zero_of_lt (by omega : t < t + 1)]
      simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.add_sub_cancel, Nat.choose_self,
        Nat.cast_one, one_mul, Nat.sub_self, ascPochhammer_zero, eval_one, mul_one]
      rw [ascPochhammer_succ_eval]
      field_simp
      push_cast
      ring
    · have hβt : (ascPochhammer ℝ (t + 1 - x)).eval β =
          (ascPochhammer ℝ (t - x)).eval β * (β + t - x) := by
        have := ascPochhammer_succ_eval (S := ℝ) (t - x) β
        rw [show t - x + 1 = t + 1 - x by omega] at this
        rw [this]; push_cast [Nat.cast_sub htx]; ring
      rw [hc, hαx, ← hβx, hβt]
      field_simp

/-- **The Pólya urn law is beta-binomial** (Dewan and Uecker 2025, Proposition 1). For `b + w > 0`,
the number of blue balls after `t` steps is `b` plus a beta-binomial variable with `t` trials and
shape parameters `b` and `w`: `polyaUrnReal b w t k = betaBinomialPMF t b w (k - b)` for `k ≥ b`,
and `0` for `k < b`. -/
theorem polyaUrnReal_eq_betaBinomialPMF {b w : ℕ} (h : 0 < b + w) (t k : ℕ) :
    polyaUrnReal b w t k = if b ≤ k then betaBinomialPMF t b w (k - b) else 0 := by
  have hαβ : (0 : ℝ) < b + w := by exact_mod_cast h
  induction t generalizing k with
  | zero =>
    rw [polyaUrnReal_zero]
    by_cases hk : k = b
    · subst hk; simp [betaBinomialPMF]
    · rw [ite_eq_right hk]
      split_ifs with hbk
      · rw [betaBinomialPMF, Nat.choose_eq_zero_of_lt (by omega)]; simp
      · rfl
  | succ t ih =>
    rw [polyaUrnReal_succ, ih k]
    have hT : ((b + w + t : ℕ) : ℝ) = (b : ℝ) + w + t := by push_cast; ring
    by_cases hbk : b ≤ k
    · rw [ite_eq_left hbk, ite_eq_left hbk, betaBinomialPMF_succ hαβ, hT]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        obtain rfl : b = 0 := by omega
        simp
      · rw [ite_eq_right (by omega : k ≠ 0), ih (k - 1)]
        by_cases hbk1 : b ≤ k - 1
        · rw [ite_eq_left hbk1, ite_eq_right (by omega : k - b ≠ 0),
            show k - 1 - b = k - b - 1 by omega]
          have : ((k - b : ℕ) : ℝ) = (k : ℝ) - b := Nat.cast_sub hbk
          rw [this]
          ring_nf
        · have hkb : k = b := by omega
          subst hkb
          rw [ite_eq_right hbk1, Nat.sub_self, ite_eq_left rfl]
          simp only [Nat.cast_zero, sub_zero, add_zero]
          ring
    · rw [ite_eq_right hbk, ite_eq_right hbk, zero_mul, zero_add]
      split_ifs with hk0
      · rfl
      · rw [ih (k - 1), ite_eq_right (by omega), zero_mul]

-- Sums against the urn law are sums against the beta-binomial law, shifted by `b`.
private lemma sum_mul_polyaUrnReal_eq {b w : ℕ} (h : 0 < b + w) (t : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ range (b + t + 1), g k * polyaUrnReal b w t k =
      ∑ x ∈ range (t + 1), g (b + x) * betaBinomialPMF t b w x := by
  rw [show b + t + 1 = b + (t + 1) by ring, Finset.sum_range_add,
    Finset.sum_eq_zero fun k hk => by
      rw [polyaUrnReal_eq_betaBinomialPMF h, ite_eq_right (by simp at hk; omega), mul_zero],
    zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [polyaUrnReal_eq_betaBinomialPMF h, ite_eq_left (by omega), Nat.add_sub_cancel_left]

-- Normalization, from `sum_betaBinomialPMF`.
theorem sum_polyaUrnReal {b w : ℕ} (h : 0 < b + w) (t : ℕ) :
    ∑ k ∈ range (b + t + 1), polyaUrnReal b w t k = 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [polyaUrnReal_zero_left (by omega : 1 ≤ w)]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [polyaUrnReal_zero_right hb]
  have e := sum_mul_polyaUrnReal_eq h t fun _ => 1
  simp only [one_mul] at e
  rw [e, sum_betaBinomialPMF t (by exact_mod_cast hb) (by exact_mod_cast hw)]

-- Mean `b (b + w + t) / (b + w)`, from `sum_betaBinomialPMF` and `sum_mul_betaBinomialPMF`.
theorem sum_mul_polyaUrnReal {b w : ℕ} (h : 0 < b + w) (t : ℕ) :
    ∑ k ∈ range (b + t + 1), (k : ℝ) * polyaUrnReal b w t k =
      b * (b + w + t : ℕ) / (b + w : ℕ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [polyaUrnReal_zero_left (by omega : 1 ≤ w)]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    simp [polyaUrnReal_zero_right hb]
    field_simp
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  rw [sum_mul_polyaUrnReal_eq h t fun k => (k : ℝ)]
  have e : ∀ x ∈ range (t + 1), ((b + x : ℕ) : ℝ) * betaBinomialPMF t b w x =
      (b : ℝ) * betaBinomialPMF t b w x + (x : ℝ) * betaBinomialPMF t b w x := fun x _ => by
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_betaBinomialPMF t hb' hw', sum_mul_betaBinomialPMF hb' hw']
  have : (b : ℝ) + w ≠ 0 := by positivity
  push_cast
  field_simp

-- Mixed second moment `E[B (T - B)] = b w T (T + 1) / ((b + w) (b + w + 1))`, `T = b + w + t`,
-- from the beta-binomial moments.
theorem sum_mul_sub_mul_polyaUrnReal {b w : ℕ} (h : 0 < b + w) (t : ℕ) :
    ∑ k ∈ range (b + t + 1), (k : ℝ) * ((b + w + t : ℕ) - k) * polyaUrnReal b w t k =
      b * w * (b + w + t : ℕ) * (b + w + t + 1 : ℕ) / ((b + w : ℕ) * (b + w + 1 : ℕ)) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [polyaUrnReal_zero_left (by omega : 1 ≤ w)]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [polyaUrnReal_zero_right hb]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  rw [sum_mul_polyaUrnReal_eq h t fun k => (k : ℝ) * (((b + w + t : ℕ) : ℝ) - k)]
  have e : ∀ x ∈ range (t + 1),
      ((b + x : ℕ) : ℝ) * (((b + w + t : ℕ) : ℝ) - ((b + x : ℕ) : ℝ)) * betaBinomialPMF t b w x =
        ((b : ℝ) * (w + t)) * betaBinomialPMF t b w x +
          ((w : ℝ) + t - b - 1) * ((x : ℝ) * betaBinomialPMF t b w x) -
            (x : ℝ) * ((x : ℝ) - 1) * betaBinomialPMF t b w x := fun x _ => by
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_betaBinomialPMF t hb' hw', sum_mul_betaBinomialPMF hb' hw',
    sum_mul_sub_one_betaBinomialPMF hb' hw']
  have h1 : (b : ℝ) + w ≠ 0 := by positivity
  have h2 : (b : ℝ) + w + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Averaging over the mixed initial compositions.** For an urn of `T₀ ≥ 1` balls, the Pólya urn
laws after `t` steps, summed over the initial numbers `0 < b < T₀` of blue balls, give the same
weight `(T₀ - 1) / (T₀ + t - 1)` to every count `1 ≤ k ≤ T₀ + t - 1`, and `0` to the other
counts. -/
theorem sum_Ioo_polyaUrnReal {T₀ : ℕ} (hT₀ : 1 ≤ T₀) (t k : ℕ) :
    ∑ b ∈ Ioo 0 T₀, polyaUrnReal b (T₀ - b) t k =
      if 1 ≤ k ∧ k + 1 ≤ T₀ + t then ((T₀ : ℝ) - 1) / (((T₀ + t : ℕ) : ℝ) - 1) else 0 := by
  induction t generalizing k with
  | zero =>
    simp only [polyaUrnReal_zero, add_zero]
    rw [Finset.sum_ite_eq]
    by_cases hk : 1 ≤ k ∧ k + 1 ≤ T₀
    · obtain ⟨hk1, hk2⟩ := hk
      have hT : ((T₀ : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ T₀ := by exact_mod_cast (by omega : 2 ≤ T₀)
        linarith
      rw [ite_eq_left (Finset.mem_Ioo.2 ⟨by omega, by omega⟩), ite_eq_left ⟨hk1, hk2⟩,
        div_self hT]
    · rw [ite_eq_right (fun h => hk (by rw [Finset.mem_Ioo] at h; omega)), ite_eq_right hk]
  | succ t ih =>
    have hT : ∀ b ∈ Ioo 0 T₀, b + (T₀ - b) + t = T₀ + t := fun b hb => by
      simp only [mem_Ioo] at hb; omega
    have e : ∑ b ∈ Ioo 0 T₀, polyaUrnReal b (T₀ - b) (t + 1) k =
        (∑ b ∈ Ioo 0 T₀, polyaUrnReal b (T₀ - b) t k) *
            ((((T₀ + t : ℕ) : ℝ) - k) / ((T₀ + t : ℕ) : ℝ)) +
          if k = 0 then 0 else (∑ b ∈ Ioo 0 T₀, polyaUrnReal b (T₀ - b) t (k - 1)) *
            (((k : ℝ) - 1) / ((T₀ + t : ℕ) : ℝ)) := by
      rw [Finset.sum_mul]
      split_ifs with hk
      · rw [add_zero]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [polyaUrnReal_succ, hT b hb, ite_eq_left hk, add_zero]
      · rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [polyaUrnReal_succ, hT b hb, ite_eq_right hk]
    rw [e, ih k, ih (k - 1)]
    have hT1 : (1 : ℝ) ≤ ((T₀ + t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ T₀ + t)
    have hTpos : (0 : ℝ) < ((T₀ + t : ℕ) : ℝ) := by linarith
    have hcast : (((T₀ + (t + 1) : ℕ) : ℝ) - 1) = ((T₀ + t : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simp
    have hk1 : k ≠ 0 := by omega
    have h1 : 1 ≤ k := hk0
    rw [ite_eq_right hk1]
    by_cases hlo : k + 1 ≤ T₀ + t
    · -- `1 ≤ k ≤ T₀ + t - 1`: both terms carry the common weight
      have hT2 : ((T₀ + t : ℕ) : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ ((T₀ + t : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ T₀ + t)
        linarith
      have h3 : k + 1 ≤ T₀ + (t + 1) := by omega
      have h4 : k - 1 + 1 ≤ T₀ + t := by omega
      by_cases hk2 : 1 ≤ k - 1
      · simp only [h1, hlo, h3, hk2, h4, and_self, ↓reduceIte]
        field_simp
        ring
      · have : k = 1 := by omega
        subst this
        simp only [h1, hlo, h3, hk2, and_self, false_and, ↓reduceIte]
        field_simp
        push_cast
        ring
    · by_cases hhi : k = T₀ + t
      · -- `k = T₀ + t`: only the step from `k - 1` contributes
        have h3 : k + 1 ≤ T₀ + (t + 1) := by omega
        by_cases hk2 : 1 ≤ k - 1
        · have hT2 : ((T₀ + t : ℕ) : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ ((T₀ + t : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ T₀ + t)
            linarith
          have h4 : k - 1 + 1 ≤ T₀ + t := by omega
          simp only [h1, hlo, h3, hk2, h4, and_self, and_false, ↓reduceIte, zero_mul, zero_add]
          rw [hhi]
          field_simp
        · have hk' : k = 1 := by omega
          have hT₀1 : T₀ = 1 := by omega
          subst hk'
          subst hT₀1
          simp
      · have h3 : ¬ (k + 1 ≤ T₀ + (t + 1)) := by omega
        have h4 : ¬ (k - 1 + 1 ≤ T₀ + t) := by omega
        simp [hlo, h3, h4]

/-- **One blue ball.** For an urn started with one blue and `w ≥ 1` white balls, the probability of
`a + 1` blue balls after `t ≥ a` steps is `C(w + t - a - 1, t - a) / C(w + t, t)`. -/
theorem polyaUrnReal_one_left_mul_choose {w : ℕ} (hw : 1 ≤ w) (t : ℕ) :
    ∀ a ≤ t, polyaUrnReal 1 w t (a + 1) * ((w + t).choose t : ℝ) =
      ((w + t - a - 1).choose (t - a) : ℝ) := by
  induction t with
  | zero =>
    intro a ha
    obtain rfl : a = 0 := by omega
    simp [polyaUrnReal_zero]
  | succ t ih =>
    intro a ha
    have hT : ((1 + w + t : ℕ) : ℝ) ≠ 0 := by positivity
    have hc : ((w + (t + 1)).choose (t + 1) : ℝ) * (t + 1) =
        ((w + t).choose t : ℝ) * ((1 + w + t : ℕ) : ℝ) := by
      have := Nat.add_one_mul_choose_eq (w + t) t
      rw [show w + (t + 1) = w + t + 1 by ring]
      have h' : (((w + t + 1).choose (t + 1) * (t + 1) : ℕ) : ℝ) =
          (((w + t).choose t * (1 + w + t) : ℕ) : ℝ) := by
        rw [← this]; push_cast; ring
      push_cast at h' ⊢
      linarith
    have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
    rw [polyaUrnReal_succ, ite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel]
    -- multiply out
    have key : (polyaUrnReal 1 w t (a + 1) * (((1 + w + t : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ)) +
        polyaUrnReal 1 w t a * (((a + 1 : ℕ) : ℝ) - 1)) * ((w + t).choose t : ℝ) =
        ((w + (t + 1) - a - 1).choose (t + 1 - a) : ℝ) * (t + 1) := by
      rcases Nat.lt_or_ge t a with hlt | hle
      · -- `a = t + 1`
        have hat : a = t + 1 := by omega
        subst hat
        rw [polyaUrnReal_eq_zero_of_lt (by omega), zero_mul, zero_add, mul_comm, ← mul_assoc,
          mul_comm ((w + t).choose t : ℝ), ih t le_rfl]
        simp
      · have h1 := ih a hle
        rw [add_mul, mul_right_comm, h1]
        rcases Nat.eq_zero_or_pos a with ha0 | ha0
        · subst ha0
          simp only [zero_add, Nat.cast_one, sub_self, mul_zero, Nat.sub_zero]
          -- `C(w + t - 1, t) (w + t) = C(w + t, t + 1) (t + 1)`
          have := Nat.add_one_mul_choose_eq (w + t - 1) t
          rw [show w + t - 1 + 1 = w + t by omega] at this
          rw [show w + (t + 1) - 1 = w + t by omega]
          have h' : (((w + t) * (w + t - 1).choose t : ℕ) : ℝ) =
              (((w + t).choose (t + 1) * (t + 1) : ℕ) : ℝ) := by rw [this]
          push_cast at h' ⊢
          rw [zero_mul, add_zero]
          linarith
        · have h2 := ih (a - 1) (by omega)
          rw [show a - 1 + 1 = a by omega] at h2
          rw [mul_right_comm (polyaUrnReal 1 w t a), h2]
          -- `N C(N - 1, K) + a C(N, K + 1) = (t + 1) C(N, K + 1)` with `N = w + t - a`, `K = t - a`
          have := Nat.add_one_mul_choose_eq (w + t - a - 1) (t - a)
          rw [show w + t - a - 1 + 1 = w + t - a by omega] at this
          rw [show w + t - (a - 1) - 1 = w + t - a by omega, show t - (a - 1) = t - a + 1 by omega,
            show w + (t + 1) - a - 1 = w + t - a by omega, show t + 1 - a = t - a + 1 by omega]
          have h' : (((w + t - a) * (w + t - a - 1).choose (t - a) : ℕ) : ℝ) =
              (((w + t - a).choose (t - a + 1) * (t - a + 1) : ℕ) : ℝ) := by rw [this]
          push_cast at h' ⊢
          have e1 : ((w + t - a : ℕ) : ℝ) = (w : ℝ) + t - a := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have e2 : ((t - a : ℕ) : ℝ) = (t : ℝ) - a := by rw [Nat.cast_sub hle]
          rw [e1, e2] at h'
          nlinarith [h']
    have hfinal : (polyaUrnReal 1 w t (a + 1) * ((((1 + w + t : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ)) /
        ((1 + w + t : ℕ) : ℝ)) + polyaUrnReal 1 w t a * ((((a + 1 : ℕ) : ℝ) - 1) /
          ((1 + w + t : ℕ) : ℝ))) * ((w + (t + 1)).choose (t + 1) : ℝ) =
        ((w + (t + 1) - a - 1).choose (t + 1 - a) : ℝ) := by
      have : ((w + (t + 1)).choose (t + 1) : ℝ) = ((w + t).choose t : ℝ) *
          ((1 + w + t : ℕ) : ℝ) / (t + 1) := by
        rw [← hc]; field_simp
      rw [this]
      have := key
      field_simp
      linarith [this]
    convert hfinal using 3

end ProbabilityTheory
