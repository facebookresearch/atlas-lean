/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Count
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Every action with positive prior is played infinitely often by PUCT

The PUCT selection rule, used at the nodes of Monte Carlo tree search, plays after `t` plays an
action maximizing `Q_t(j) + c p(j) √t / (1 + n_j(t))`, where `p` is a prior on the actions, `Q_t`
gives values in `[0, 1]` and `n_j(t)` counts the earlier plays of `j`. For every run of this rule,
with arbitrary values, every action with positive prior has been played more than `m` times after
a deterministic time quadratic in `m`. No probability or independence assumption is used.

## Main results

* `count_gt_and_tendsto_count_of_prior_pos`: the explicit deterministic lower bound on the play
  count of every action with positive prior, and the fact that this count tends to infinity.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.PUCT

open Real Finset Filter

variable {K : ℕ} {p : Fin K → ℝ} {c : ℝ} {Q : ℕ → Fin K → ℝ} {A : ℕ → Fin K}

-- The explicit rate used in `count_gt_and_tendsto_count_of_prior_pos`.
private theorem count_gt (hc : 0 < c) (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j ≤ 1)
    (hQ : ∀ t j, Q t j ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ t j, Q t j + c * p j * √t / (1 + Nat.count (A · = j) t) ≤
      Q t (A t) + c * p (A t) * √t / (1 + Nat.count (A · = A t) t))
    {a : Fin K} (ha : 0 < p a) {m t : ℕ}
    (ht : (2 * ((m : ℝ) + 1) / (c * p a)) ^ 2 + 2 * ((m : ℝ) + 1) / p a + 1 < t) :
    m < Nat.count (A · = a) t := by
  classical
  by_contra hnot
  have hcat : Nat.count (A · = a) t ≤ m := Nat.le_of_not_gt hnot
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set B : ℝ := 2 * ((m : ℝ) + 1) / (c * p a) with hB
  have hB0 : 0 ≤ B := by positivity
  set t₀ := ⌈B ^ 2⌉₊ with ht₀
  have ht₀X : (t₀ : ℝ) < B ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg B)
  have hXt₀ : B ^ 2 ≤ t₀ := Nat.le_ceil _
  have hrest : 0 ≤ 2 * ((m : ℝ) + 1) / p a := by positivity
  have ht₀t : t₀ < t := by
    have : (t₀ : ℝ) < t := by linarith
    exact_mod_cast this
  -- An action played at a time `s ∈ [t₀, t)` had few earlier plays, relative to its prior.
  have hplayed {s : ℕ} (hs₀ : t₀ ≤ s) (hst : s < t) :
      (1 + (Nat.count (A · = A s) s : ℝ)) * p a ≤ 2 * ((m : ℝ) + 1) * p (A s) := by
    have hcas : Nat.count (A · = a) s ≤ m :=
      (Nat.count_monotone _ hst.le).trans hcat
    by_cases hb : A s = a
    · have h1 : Nat.count (A · = a) (s + 1) ≤ m :=
        (Nat.count_monotone _ (Nat.succ_le_of_lt hst)).trans hcat
      rw [Nat.count_succ, ite_eq_left hb] at h1
      rw [hb]
      have h2 : (1 + (Nat.count (A · = a) s : ℝ)) ≤ m := by
        exact_mod_cast (show 1 + Nat.count (A · = a) s ≤ m by omega)
      nlinarith
    · -- The index of `a` is at least `2`, so the played action's bonus is at least half of it.
      set r := √(s : ℝ) with hr
      have hsX : B ^ 2 ≤ (s : ℝ) := hXt₀.trans (by exact_mod_cast hs₀)
      have hBr : B ≤ r := by
        rw [hr, ← Real.sqrt_sq hB0]
        exact Real.sqrt_le_sqrt hsX
      have hu : 2 * ((m : ℝ) + 1) ≤ c * p a * r := by
        have hcpa : 0 < c * p a := mul_pos hc ha
        have : B * (c * p a) = 2 * ((m : ℝ) + 1) := by
          rw [hB]; field_simp
        nlinarith
      have hrpos : 0 < r := by
        have : 0 < c * p a * r := lt_of_lt_of_le (by positivity) hu
        exact pos_of_mul_pos_right this (mul_pos hc ha).le
      have hna : (Nat.count (A · = a) s : ℝ) ≤ m := by exact_mod_cast hcas
      have hDa : (0 : ℝ) < 1 + Nat.count (A · = a) s := by positivity
      have hDb : (0 : ℝ) < 1 + Nat.count (A · = A s) s := by positivity
      have hidx := hA s a
      have hQa := (hQ s a).1
      have hQb := (hQ s (A s)).2
      have h1 : c * p a * r / ((m : ℝ) + 1) ≤ c * p a * r / (1 + Nat.count (A · = a) s) :=
        div_le_div_of_nonneg_left (by positivity) hDa (by linarith)
      have h2 : 2 ≤ c * p a * r / ((m : ℝ) + 1) := by
        rw [le_div_iff₀ hm1]; linarith
      have hw : c * p a * r / ((m : ℝ) + 1) / 2 ≤
          c * p (A s) * r / (1 + Nat.count (A · = A s) s) := by
        rw [← hr] at hidx
        linarith
      rw [le_div_iff₀ hDb] at hw
      have hkey : (1 + (Nat.count (A · = A s) s : ℝ)) * p a * (c * r) ≤
          2 * ((m : ℝ) + 1) * p (A s) * (c * r) := by
        have e : c * p a * r / ((m : ℝ) + 1) / 2 * (1 + Nat.count (A · = A s) s) *
            (2 * ((m : ℝ) + 1)) = (1 + (Nat.count (A · = A s) s : ℝ)) * p a * (c * r) := by
          field_simp
        have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
        rw [e] at this
        linarith
      exact le_of_mul_le_mul_right hkey (mul_pos hc hrpos)
  -- Each action is played at most `2 (m + 1) p(b) / p(a)` times in `[t₀, t)`.
  set d := t - t₀ with hd
  have ht₀d : t₀ + d = t := Nat.add_sub_of_le ht₀t.le
  have htail (b : Fin K) :
      (Nat.count (fun n ↦ A (t₀ + n) = b) d : ℝ) * p a ≤ 2 * ((m : ℝ) + 1) * p b := by
    have hall (n : ℕ) (hn : n ≤ d) :
        (Nat.count (fun r ↦ A (t₀ + r) = b) n : ℝ) * p a ≤ 2 * ((m : ℝ) + 1) * p b := by
      induction n with
      | zero =>
          simp only [Nat.count_zero, Nat.cast_zero, zero_mul]
          exact mul_nonneg (by positivity) (hp b)
      | succ n ih =>
          have ihn := ih (by omega)
          rw [Nat.count_succ]
          by_cases hb : A (t₀ + n) = b
          · rw [ite_eq_left hb]
            have hp' := hplayed (s := t₀ + n) (by omega) (by omega)
            rw [hb] at hp'
            have hadd := Nat.count_add (fun r ↦ A r = b) t₀ n
            have hle : Nat.count (fun r ↦ A (t₀ + r) = b) n ≤ Nat.count (A · = b) (t₀ + n) := by
              rw [hadd]
              omega
            have hle' : (Nat.count (fun r ↦ A (t₀ + r) = b) n : ℝ) ≤
                Nat.count (A · = b) (t₀ + n) := by exact_mod_cast hle
            push_cast
            nlinarith
          · rw [ite_eq_right hb, add_zero]
            exact ihn
    exact hall d le_rfl
  have hsum (n : ℕ) : (∑ b : Fin K, Nat.count (fun r ↦ A (t₀ + r) = b) n) = n := by
    induction n with
    | zero => simp
    | succ n ih =>
        simp only [Nat.count_succ, sum_add_distrib, ih]
        simp
  have hdpa : (d : ℝ) * p a ≤ 2 * ((m : ℝ) + 1) := by
    have h1 : (d : ℝ) = ∑ b : Fin K, (Nat.count (fun r ↦ A (t₀ + r) = b) d : ℝ) := by
      rw [← Nat.cast_sum, hsum d]
    calc (d : ℝ) * p a = ∑ b : Fin K, (Nat.count (fun r ↦ A (t₀ + r) = b) d : ℝ) * p a := by
          rw [h1, sum_mul]
      _ ≤ ∑ b : Fin K, 2 * ((m : ℝ) + 1) * p b := sum_le_sum fun b _ ↦ htail b
      _ = 2 * ((m : ℝ) + 1) * ∑ b, p b := by rw [mul_sum]
      _ ≤ 2 * ((m : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ = 2 * ((m : ℝ) + 1) := mul_one _
  have hd' : (d : ℝ) ≤ 2 * ((m : ℝ) + 1) / p a := by
    rw [le_div_iff₀ ha]
    exact hdpa
  have htt : (t : ℝ) = t₀ + d := by exact_mod_cast ht₀d.symm
  linarith

/-- **PUCT plays every action with positive prior, at a square-root rate.** Consider $K$ actions,
a prior $p$ on them with $p(j) \ge 0$ for every action $j$ and $\sum_j p(j) \le 1$, a constant
$c > 0$, and values $Q_t(j) \in [0, 1]$ for every time $t$ and every action $j$. The values are
arbitrary: they may be the mean results of the plays so far or any other numbers in $[0, 1]$.
After $t$ plays, write $n_j(t)$ for the number of times action $j$ has been played. A run of the
PUCT rule plays, after $t$ plays, an action maximizing

$$
Q_t(j) + \frac{c\, p(j) \sqrt{t}}{1 + n_j(t)},
$$

with ties broken arbitrarily. For every action $a$ with $p(a) > 0$:

1. for every $m \in \mathbb{N}$ and every
   $t > \bigl(2(m+1)/(c\, p(a))\bigr)^2 + 2(m+1)/p(a) + 1$, $n_a(t) > m$;
2. $n_a(t) \to \infty$ as $t \to \infty$.

The statements are deterministic and require neither independence nor a probability measure.

Source: derived here. -/
theorem count_gt_and_tendsto_count_of_prior_pos (hc : 0 < c) (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j ≤ 1) (hQ : ∀ t j, Q t j ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ t j, Q t j + c * p j * √t / (1 + Nat.count (A · = j) t) ≤
      Q t (A t) + c * p (A t) * √t / (1 + Nat.count (A · = A t) t))
    {a : Fin K} (ha : 0 < p a) :
    (∀ {m t : ℕ}, (2 * ((m : ℝ) + 1) / (c * p a)) ^ 2 + 2 * ((m : ℝ) + 1) / p a + 1 < t →
      m < Nat.count (A · = a) t) ∧
      Tendsto (fun t ↦ Nat.count (A · = a) t) atTop atTop := by
  refine ⟨fun ht ↦ count_gt hc hp hp1 hQ hA ha ht, ?_⟩
  refine tendsto_atTop.2 fun m ↦ ?_
  obtain ⟨T, hT⟩ := exists_nat_gt
    ((2 * ((m : ℝ) + 1) / (c * p a)) ^ 2 + 2 * ((m : ℝ) + 1) / p a + 1)
  filter_upwards [eventually_gt_atTop T] with t ht
  have htT : (T : ℝ) < t := by exact_mod_cast ht
  exact (count_gt hc hp hp1 hQ hA ha (m := m) (t := t) (by linarith)).le

end Cslib.Algorithms.Lean.MarkovDecision.PUCT
