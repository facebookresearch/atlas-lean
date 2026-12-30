/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ShareOfLargestPowers
import CSLibExt.Databases.ThresholdAlgorithm
import Mathlib.Algebra.BigOperators.Field

/-!
# Temperature and truncation

A sampler raises the probabilities $p(y)$ of the answers to the power $\beta = 1/T$, for a
temperature $T > 0$, and keeps only some of the most probable answers. How do the two settings
interact, and does the order of the two steps matter?

Setting: a finite set of answers with positive weights $p$ and $p_\beta = p^\beta / \sum p^\beta$
with $\beta = 1/T$. A set holds largest weights when no answer outside it has a larger weight than
an answer in it. Three truncations are compared: top-k keeps a set of $k$ largest weights; min-p
keeps the answers with $p(y) \ge \tau \max p$; top-p at the level $c$ keeps a set of largest weights
of probability at least $c$, of the least possible size. This size is the least one over all sets of
largest weights, so it does not depend on how ties are broken.

* `restrictLaw`: a law restricted to a set and renormalized.
* `topPSize`: the number of answers kept by top-p.
* `topPSize_power_antitone`: a lower temperature keeps at most as many answers, and truncating after
  a temperature $T \ge 1$ keeps at least as many answers as truncating before.
* `topK_minP_commute`: top-k commutes with the temperature, and min-p with the threshold $\tau$
  after the temperature $T$ keeps the answers of min-p with the threshold $\tau^T$ before.
* `temperature_truncation_examples`: two examples with exact numbers.

**Reading.** With top-p, a change of the temperature can also change how many answers are kept:
raising the temperature never makes the probability of a set of most probable answers larger, and it
keeps at least as many answers. With one answer of weight $900$ and $100$ answers of weight $1$ at
the level $9/10$, one answer is kept at the temperature $1$ and $88$ at the temperature $2$. With
top-k, when ties are broken in the same way before and after, and with min-p when the threshold
$\tau$ is changed to $\tau^T$, the two settings can be separated. Nothing is claimed about which
setting gives better answers, nor about sequences of tokens.
-/

@[expose] public section

open Finset
open MathlibExt (powerLaw IsTopSet)

namespace Cslib.MachineLearning.TemperatureAndTruncation

/-- **Weights restricted to a set and normalized.** For real weights $q$ on a set $Y$ and a finite
set $S$ of points of $Y$, the point $y \in S$ gets the number $q(y) / \sum_{z \in S} q(z)$ and every
other point the number $0$, with the value $0$ everywhere when the sum is $0$. For nonnegative
weights whose sum on $S$ is positive this is the law $q$ restricted to $S$ and renormalized.

Source: introduced here. -/
noncomputable def restrictLaw {Y : Type*} (q : Y → ℝ) (S : Finset Y) : Y → ℝ :=
  (S : Set Y).indicator fun y ↦ q y / ∑ z ∈ S, q z

/-- **Number of answers kept by top-p.** For real weights $q$ on a finite set $Y$ and a real number
$c$, the number of answers kept by top-p at the level $c$ is the least size of a set $S$ of largest
weights, $q(z) \le q(y)$ for every $y \in S$ and $z \notin S$, with
$\sum_{y \in S} q(y) \ge c \sum_{y \in Y} q(y)$, and $0$ when there is no such set. The size is the
least one over all sets of largest weights, so it does not depend on how ties are broken. For
nonnegative weights of positive sum: if $c \le 0$ the size is $0$ (the empty set), if $0 < c \le 1$
it is at least $1$ and the whole set is such a set, and if $c > 1$ there is no such set and the size
is $0$ by convention (not formalized).

Source: introduced here. -/
noncomputable def topPSize {Y : Type*} [Fintype Y] (q : Y → ℝ) (c : ℝ) : ℕ :=
  sInf {k | ∃ S : Finset Y, IsTopSet q S ∧ S.card = k ∧ c * ∑ y, q y ≤ ∑ y ∈ S, q y}

/-! ### Sets of largest weights -/

-- Every size up to the number of answers is the size of a set of largest weights.
private theorem exists_isTopSet_card {Y : Type*} [Fintype Y] (p : Y → ℝ) :
    ∀ k ≤ Fintype.card Y, ∃ S : Finset Y, IsTopSet p S ∧ S.card = k := by
  intro k hk
  obtain ⟨S, hS⟩ := Cslib.Databases.exists_isTopKAmong p k Finset.univ
  have h := (Cslib.Databases.isTopKAmong_univ_iff hk).1 hS
  exact ⟨S, h.2, h.1⟩

-- Nonnegative powers keep the sets of largest weights.
private theorem isTopSet_rpow {Y : Type*} {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) {S : Finset Y}
    (hS : IsTopSet p S) {β : ℝ} (hβ : 0 ≤ β) : IsTopSet (fun y ↦ p y ^ β) S :=
  fun y hy z hz ↦ Real.rpow_le_rpow (hp z) (hS y hy z hz) hβ

-- Positive powers give back the sets of largest weights.
private theorem isTopSet_of_rpow {Y : Type*} {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) {S : Finset Y}
    {β : ℝ} (hβ : 0 < β) (hS : IsTopSet (fun y ↦ p y ^ β) S) : IsTopSet p S :=
  fun y hy z hz ↦ (Real.rpow_le_rpow_iff (hp z) (hp y) hβ).1 (hS y hy z hz)

-- The share of a set as a quotient.
private theorem sum_powerLaw {Y : Type*} [Fintype Y] (p : Y → ℝ) (β : ℝ) (S : Finset Y) :
    ∑ y ∈ S, powerLaw p β y = (∑ y ∈ S, p y ^ β) / ∑ z, p z ^ β := by
  simp only [powerLaw, ← sum_div]

-- Reaching the share `c` in unnormalized form.
private theorem reach_iff {Y : Type*} [Fintype Y] {p : Y → ℝ} (hp : ∀ y, 0 < p y) [Nonempty Y]
    (β c : ℝ) (S : Finset Y) :
    c * ∑ y, p y ^ β ≤ ∑ y ∈ S, p y ^ β ↔ c ≤ ∑ y ∈ S, powerLaw p β y := by
  have hZ : 0 < ∑ z, p z ^ β :=
    Finset.sum_pos (fun z _ ↦ Real.rpow_pos_of_pos (hp z) β) Finset.univ_nonempty
  rw [sum_powerLaw, le_div_iff₀ hZ]

/-! ### The theorems -/

/-- **For positive weights $p$ on a finite set and powers $0 \le \beta \le \beta'$, top-p at every
level keeps at most as many answers of $p^{\beta'}$ as of $p^\beta$; so a lower temperature keeps at
most as many answers, and truncating after a temperature $T \ge 1$ keeps at least as many answers as
truncating before.** Let $Y$ be a finite set, $p(y) > 0$ for every $y \in Y$,
$0 \le \beta \le \beta'$ and $c$ a real number. Let $K_\beta(c)$ be the number of answers kept by
top-p at the level $c$ from the weights $p^\beta$: the least size of a set $S$ of largest weights of
$p^\beta$ with $\sum_{y \in S} p(y)^\beta \ge c \sum_{y \in Y} p(y)^\beta$, the least over all such
sets, and $0$ when there is none. Then:

1. $K_{\beta'}(c) \le K_\beta(c)$;
2. if $\beta \le 1$, then $K_1(c) \le K_\beta(c)$: for $0 < \beta \le 1$, truncating $p$ at the
   level $c$ before the temperature $T = 1/\beta \ge 1$ keeps at most as many answers as truncating
   after it.

For $\beta = 0$ the weights $p^\beta$ are all equal, the limit $T \to \infty$, and item 1 compares
sizes only: raising to the power $0$ does not commute with keeping a set, since $0^0 = 1$. If
$c \le 0$ both numbers are $0$, and if $c > 1$ both are $0$ by convention, so the statement says
something only for $0 < c \le 1$ (not formalized).

Source: derived here. -/
theorem topPSize_power_antitone {Y : Type*} [Fintype Y] {p : Y → ℝ} (hp : ∀ y, 0 < p y)
    {β β' : ℝ} (hβ : 0 ≤ β) (hββ' : β ≤ β') (c : ℝ) :
    topPSize (fun y ↦ p y ^ β') c ≤ topPSize (fun y ↦ p y ^ β) c ∧
    (β ≤ 1 → topPSize p c ≤ topPSize (fun y ↦ p y ^ β) c) := by
  classical
  have hp0 : ∀ y, 0 ≤ p y := fun y ↦ (hp y).le
  -- the general comparison
  have hcomp : ∀ γ γ' : ℝ, 0 ≤ γ → γ ≤ γ' →
      topPSize (fun y ↦ p y ^ γ') c ≤ topPSize (fun y ↦ p y ^ γ) c := by
    intro γ γ' hγ hγγ'
    rcases isEmpty_or_nonempty Y with hY | hY
    · have h0 : ∀ γ : ℝ, topPSize (fun y ↦ p y ^ γ) c = 0 := fun γ ↦ by
        refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, fun y ↦ isEmptyElim y, rfl, ?_⟩)
        simp
      rw [h0, h0]
    set T : ℝ → Set ℕ := fun δ ↦ {k | ∃ S : Finset Y, IsTopSet (fun y ↦ p y ^ δ) S ∧
      S.card = k ∧ c * ∑ y, p y ^ δ ≤ ∑ y ∈ S, p y ^ δ} with hT
    -- every size reached at `γ` is reached at `γ'`
    have hsub : ∀ k ∈ T γ, k ∈ T γ' := by
      rintro k ⟨S, hS, hcard, hreach⟩
      obtain ⟨S', hS', hcard', hreach'⟩ : ∃ S' : Finset Y, IsTopSet p S' ∧ S'.card = k ∧
          c ≤ ∑ y ∈ S', powerLaw p γ y := by
        rcases hγ.eq_or_lt with h0 | hpos
        · subst h0
          obtain ⟨S', hS', hc'⟩ := exists_isTopSet_card p k (hcard ▸ Finset.card_le_univ S)
          refine ⟨S', hS', hc', ?_⟩
          rw [← reach_iff hp]
          simpa [Real.rpow_zero, hc', hcard] using hreach
        · exact ⟨S, isTopSet_of_rpow hp0 hpos hS, hcard, (reach_iff hp _ _ _).1 hreach⟩
      refine ⟨S', isTopSet_rpow hp0 hS' (hγ.trans hγγ'), hcard', ?_⟩
      rw [reach_iff hp]
      exact hreach'.trans (MathlibExt.top_set_share_mono hp hS' hγγ').1
    by_cases hne : (T γ).Nonempty
    · exact Nat.sInf_le (hsub _ (Nat.sInf_mem hne))
    · -- no size is reached at `γ`, hence `c > 1`, hence none at `γ'`
      have hempty : T γ' = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro k ⟨S, -, -, hreach⟩
        have hc1 : c ≤ 1 := by
          have h1 := (reach_iff hp _ _ _).1 hreach
          have h2 : ∑ y ∈ S, powerLaw p γ' y ≤ 1 := by
            rw [sum_powerLaw, div_le_one (Finset.sum_pos
              (fun z _ ↦ Real.rpow_pos_of_pos (hp z) γ') Finset.univ_nonempty)]
            exact Finset.sum_le_univ_sum_of_nonneg fun y ↦
              (Real.rpow_pos_of_pos (hp y) γ').le
          linarith
        refine hne ⟨Fintype.card Y, Finset.univ, fun y _ z hz ↦ absurd (Finset.mem_univ z) hz,
          Finset.card_univ, ?_⟩
        have hZ : 0 ≤ ∑ y, p y ^ γ :=
          Finset.sum_nonneg fun y _ ↦ (Real.rpow_pos_of_pos (hp y) γ).le
        nlinarith
      simp only [topPSize]
      rw [show {k | ∃ S : Finset Y, IsTopSet (fun y ↦ p y ^ γ') S ∧ S.card = k ∧
        c * ∑ y, p y ^ γ' ≤ ∑ y ∈ S, p y ^ γ'} = T γ' from rfl, hempty, Nat.sInf_empty]
      exact Nat.zero_le _
  refine ⟨hcomp β β' hβ hββ', fun h1 ↦ ?_⟩
  have := hcomp β 1 hβ h1
  simpa [Real.rpow_one] using this

-- `(a / t) / (A / t) = a / A` when `t = 0` forces `a = 0`.
private theorem div_div_div_of_zero {a A t : ℝ} (h : t = 0 → a = 0) :
    a / t / (A / t) = a / A := by
  by_cases ht : t = 0
  · simp [ht, h ht]
  · exact div_div_div_cancel_right₀ ht a A

/-- **For nonnegative weights $p$ on a finite set and a power $\beta > 0$, the temperature
$T = 1/\beta$ keeps the sets of largest weights and commutes with restricting the law to a set, so
that top-k commutes with it, and min-p with the threshold $\tau \ge 0$ after the temperature keeps
the answers of min-p with the threshold $\tau^T$ before it.** Let $Y$ be a finite set, $p(y) \ge 0$
for every $y \in Y$, $\beta > 0$, $T = 1/\beta$ and $p_\beta(y) = p(y)^\beta / \sum_{z} p(z)^\beta$,
with $p_\beta = 0$ when the sum is $0$. For a set $S \subseteq Y$, let $q|_S$ be the law $q$
restricted to $S$ and renormalized. Then:

1. for every $S \subseteq Y$, $S$ is a set of largest weights of $p_\beta$ exactly when it is one of
   $p$, and $(p_\beta)|_S = (p|_S)_\beta$;
2. for every answer $y^\ast$, every $\tau \ge 0$ and every answer $y$,
   $p_\beta(y) \ge \tau\, p_\beta(y^\ast)$ exactly when $p(y) \ge \tau^T p(y^\ast)$.

For a most probable answer $y^\ast$, item 2 says that min-p keeps the same answers with the
threshold $\tau$ after the temperature $T$ and with the threshold $\tau^T$ before it.

Source: derived here. -/
theorem topK_minP_commute {Y : Type*} [Fintype Y] {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y)
    {β : ℝ} (hβ : 0 < β) :
    (∀ S : Finset Y, (IsTopSet (powerLaw p β) S ↔ IsTopSet p S) ∧
      restrictLaw (powerLaw p β) S = powerLaw (restrictLaw p S) β) ∧
    ∀ ystar : Y, ∀ τ : ℝ, 0 ≤ τ → ∀ y : Y,
      (τ * powerLaw p β ystar ≤ powerLaw p β y ↔ τ ^ β⁻¹ * p ystar ≤ p y) := by
  classical
  have hpow0 : ∀ y, 0 ≤ p y ^ β := fun y ↦ Real.rpow_nonneg (hp y) β
  have hZ0 : 0 ≤ ∑ z, p z ^ β := Finset.sum_nonneg fun z _ ↦ hpow0 z
  -- if the normalizer vanishes, every weight vanishes
  have hzero : ∑ z, p z ^ β = 0 → ∀ y, p y = 0 := by
    intro h y
    have hy := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hpow0 z).1 h y (Finset.mem_univ y)
    exact ((Real.rpow_eq_zero_iff_of_nonneg (hp y)).1 hy).1
  refine ⟨fun S ↦ ⟨?_, ?_⟩, fun ystar τ hτ y ↦ ?_⟩
  · -- the sets of largest weights are the same
    rcases hZ0.eq_or_lt with h0 | hpos
    · have hall := hzero h0.symm
      constructor <;> intro _ y _ z _ <;> simp [powerLaw, hall]
    · constructor
      · intro hS y hy z hz
        have h := hS y hy z hz
        simp only [powerLaw] at h
        rw [div_le_div_iff_of_pos_right hpos] at h
        exact (Real.rpow_le_rpow_iff (hp z) (hp y) hβ).1 h
      · intro hS y hy z hz
        simp only [powerLaw]
        rw [div_le_div_iff_of_pos_right hpos]
        exact Real.rpow_le_rpow (hp z) (hS y hy z hz) hβ.le
  · -- restricting commutes with the powers
    funext y
    have hr : ∀ z, restrictLaw p S z ^ β =
        if z ∈ S then p z ^ β / (∑ x ∈ S, p x) ^ β else 0 := fun z ↦ by
      by_cases hz : z ∈ S
      · rw [restrictLaw, Set.indicator_of_mem (Finset.mem_coe.2 hz)]
        simp only [hz, ↓reduceIte]
        exact Real.div_rpow (hp z) (Finset.sum_nonneg fun x _ ↦ hp x) β
      · rw [restrictLaw, Set.indicator_of_notMem (by simpa using hz)]
        simp only [hz, ↓reduceIte]
        exact Real.zero_rpow hβ.ne'
    have hsum : ∑ z, restrictLaw p S z ^ β = (∑ x ∈ S, p x ^ β) / (∑ x ∈ S, p x) ^ β := by
      simp only [hr, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
    by_cases hy : y ∈ S
    · have hL : restrictLaw (powerLaw p β) S y =
          powerLaw p β y / ∑ z ∈ S, powerLaw p β z := by
        rw [restrictLaw, Set.indicator_of_mem (Finset.mem_coe.2 hy)]
      rw [hL]
      simp only [powerLaw]
      rw [← Finset.sum_div, hr y, hsum]
      simp only [hy, ↓reduceIte]
      rw [div_div_div_of_zero (fun h ↦ by
          have := hzero h y
          rw [this, Real.zero_rpow hβ.ne']),
        div_div_div_of_zero (fun h ↦ by
          have hs := (Real.rpow_eq_zero_iff_of_nonneg
            (Finset.sum_nonneg fun x _ ↦ hp x)).1 h
          have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hp x).1 hs.1 y hy
          rw [hy0, Real.zero_rpow hβ.ne'])]
    · have hL : restrictLaw (powerLaw p β) S y = 0 := by
        rw [restrictLaw, Set.indicator_of_notMem (by simpa using hy)]
      rw [hL]
      simp only [powerLaw]
      rw [hr y]
      simp only [hy, ↓reduceIte, zero_div]
  · -- min-p: the threshold `τ` after the powers is `τ ^ (1 / β)` before
    have key : τ * p ystar ^ β ≤ p y ^ β ↔ τ ^ β⁻¹ * p ystar ≤ p y := by
      have hτ' : 0 ≤ τ ^ β⁻¹ := Real.rpow_nonneg hτ _
      rw [← Real.rpow_le_rpow_iff (mul_nonneg hτ' (hp ystar)) (hp y) hβ,
        Real.mul_rpow hτ' (hp ystar), Real.rpow_inv_rpow hτ hβ.ne']
    rcases hZ0.eq_or_lt with h0 | hpos
    · have hall := hzero h0.symm
      simp [powerLaw, hall, Real.zero_rpow hβ.ne']
    · simp only [powerLaw]
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos, key]

/-! ### The examples -/

-- The sum of `1 + a 1{y = 0}` over a set is its size plus `a` if it contains `0`.
private theorem sum_one_add_ite {n : ℕ} (a : ℝ) (S : Finset (Fin (n + 1))) :
    ∑ x ∈ S, (if x = 0 then 1 + a else 1) = S.card + if (0 : Fin (n + 1)) ∈ S then a else 0 := by
  have h : ∀ x : Fin (n + 1), (if x = 0 then 1 + a else 1) = 1 + if x = 0 then a else 0 :=
    fun x ↦ by split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq']

-- The weights of the first example, before and after the power `1/2`.
private theorem first_example_weights :
    ((fun x : Fin 101 ↦ if x = 0 then (900 : ℝ) else 1) =
      fun x ↦ if x = 0 then 1 + 899 else 1) ∧
    ((fun x : Fin 101 ↦ (if x = 0 then (900 : ℝ) else 1) ^ (1 / 2 : ℝ)) =
      fun x ↦ if x = 0 then 1 + 29 else 1) := by
  refine ⟨funext fun x ↦ by split_ifs <;> norm_num, funext fun x ↦ ?_⟩
  split_ifs
  · rw [show (900 : ℝ) = 30 ^ 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
    norm_num
  · exact Real.one_rpow _

-- The weights of the second example after the power `1/2`.
private theorem second_example_weights :
    (fun x ↦ (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) x ^ (1 / 2 : ℝ)) =
      ![3 / 4, 1 / 2, 1 / 4, 1 / 4, 1 / 4] := by
  funext x
  rw [← Real.sqrt_eq_rpow]
  fin_cases x
  · change √(9 / 16 : ℝ) = 3 / 4
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · change √(4 / 16 : ℝ) = 1 / 2
    rw [show (4 / 16 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  all_goals
    change √(1 / 16 : ℝ) = 1 / 4
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **With one answer of weight $900$ and $100$ answers of weight $1$, top-p at the level $9/10$
keeps $1$ answer at the temperature $1$ and $88$ answers at the temperature $2$; with the
probabilities $9/16, 4/16, 1/16, 1/16, 1/16$, top-p at the level $3/4$ keeps $2$ answers at the
temperature $1$ and $3$ answers at the temperature $2$.** At the temperature $2$, the power $1/2$,
the weights become $30$ and $1$, and $3/4, 1/2, 1/4, 1/4, 1/4$. With $K_T$ the number of answers
kept by top-p at the temperature $T$:

1. in the first example, $K_1 = 1$ and $K_2 = 88$;
2. in the second example, $K_1 = 2$ and $K_2 = 3$, so truncating at the level $3/4$ before the
   temperature $2$ keeps $2$ answers and truncating after it keeps $3$.

Source: derived here. -/
theorem temperature_truncation_examples :
    topPSize (fun x : Fin 101 ↦ if x = 0 then (900 : ℝ) else 1) (9 / 10) = 1 ∧
    topPSize (fun x : Fin 101 ↦ (if x = 0 then (900 : ℝ) else 1) ^ (1 / 2 : ℝ)) (9 / 10) = 88 ∧
    topPSize (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) (3 / 4) = 2 ∧
    topPSize (fun x ↦ (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) x ^ (1 / 2 : ℝ))
      (3 / 4) = 3 := by
  obtain ⟨hA, hA'⟩ := first_example_weights
  -- sets of largest weights of `1 + a 1{y = 0}` with `a ≥ 0`
  have topA : ∀ (a : ℝ), 0 ≤ a → ∀ S : Finset (Fin 101), (0 : Fin 101) ∈ S →
      IsTopSet (fun x : Fin 101 ↦ if x = 0 then 1 + a else 1) S := by
    intro a ha S h0 y _ z hz
    have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ h0)
    simp only [hz0, ↓reduceIte]
    split_ifs <;> linarith
  have hcardA : ∀ a : ℝ, ∑ y : Fin 101, (if y = 0 then 1 + a else 1) = 101 + a := fun a ↦ by
    rw [sum_one_add_ite]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA]
    refine le_antisymm (Nat.sInf_le ⟨{0}, topA 899 (by norm_num) _ (Finset.mem_singleton_self _),
      Finset.card_singleton _, ?_⟩) (le_csInf ⟨1, {0}, topA 899 (by norm_num) _
        (Finset.mem_singleton_self _), Finset.card_singleton _, ?_⟩ ?_)
    · beta_reduce
      rw [hcardA 899, sum_one_add_ite]
      simp
      norm_num
    · beta_reduce
      rw [hcardA 899, sum_one_add_ite]
      simp
      norm_num
    · rintro k ⟨S, -, rfl, hreach⟩
      rw [hcardA 899, sum_one_add_ite] at hreach
      rcases Nat.eq_zero_or_pos S.card with h | h
      · rw [Finset.card_eq_zero.1 h] at hreach
        simp at hreach
        norm_num at hreach
      · exact h
  · rw [hA']
    set S : Finset (Fin 101) := Finset.univ.map (Fin.castLEEmb (by norm_num : 88 ≤ 101)) with hS
    have hS0 : (0 : Fin 101) ∈ S := by
      rw [hS, Finset.mem_map]
      exact ⟨0, Finset.mem_univ _, rfl⟩
    have hScard : S.card = 88 := by rw [hS, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    refine le_antisymm (Nat.sInf_le ⟨S, topA 29 (by norm_num) S hS0, hScard, ?_⟩)
      (le_csInf ⟨88, S, topA 29 (by norm_num) S hS0, hScard, ?_⟩ ?_)
    · beta_reduce
      rw [hcardA 29, sum_one_add_ite, hScard]
      simp only [hS0, ↓reduceIte]
      norm_num
    · beta_reduce
      rw [hcardA 29, sum_one_add_ite, hScard]
      simp only [hS0, ↓reduceIte]
      norm_num
    · rintro k ⟨T, -, rfl, hreach⟩
      rw [hcardA 29, sum_one_add_ite] at hreach
      have h29 : (if (0 : Fin 101) ∈ T then (29 : ℝ) else 0) ≤ 29 := by split_ifs <;> norm_num
      have : (88 : ℝ) ≤ T.card := by linarith
      exact_mod_cast this
  · have hsum : ∑ y, (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) y = 1 := by
      simp [Fin.sum_univ_five]
      norm_num
    have htop : IsTopSet (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) {0, 1} := by
      intro y hy z hz
      fin_cases y <;> fin_cases z <;> simp_all <;> norm_num
    refine le_antisymm (Nat.sInf_le ⟨{0, 1}, htop, rfl, ?_⟩)
      (le_csInf ⟨2, {0, 1}, htop, rfl, ?_⟩ ?_)
    · rw [hsum]
      simp
      norm_num
    · rw [hsum]
      simp
      norm_num
    · rintro k ⟨T, -, rfl, hreach⟩
      by_contra hlt
      push Not at hlt
      have hle : ∑ y ∈ T, (![9 / 16, 4 / 16, 1 / 16, 1 / 16, 1 / 16] : Fin 5 → ℝ) y ≤
          T.card * (9 / 16) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        fin_cases y <;> simp <;> norm_num
      have : (T.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : T.card ≤ 1)
      rw [hsum] at hreach
      nlinarith
  · rw [second_example_weights]
    have hsum : ∑ y, (![3 / 4, 1 / 2, 1 / 4, 1 / 4, 1 / 4] : Fin 5 → ℝ) y = 2 := by
      simp [Fin.sum_univ_five]
      norm_num
    have htop : IsTopSet (![3 / 4, 1 / 2, 1 / 4, 1 / 4, 1 / 4] : Fin 5 → ℝ) {0, 1, 2} := by
      intro y hy z hz
      fin_cases y <;> fin_cases z <;> simp_all <;> norm_num
    refine le_antisymm (Nat.sInf_le ⟨{0, 1, 2}, htop, rfl, ?_⟩)
      (le_csInf ⟨3, {0, 1, 2}, htop, rfl, ?_⟩ ?_)
    · rw [hsum]
      simp
      norm_num
    · rw [hsum]
      simp
      norm_num
    · rintro k ⟨T, -, rfl, hreach⟩
      by_contra hlt
      push Not at hlt
      -- the weights are `1/4` plus nonnegative parts of total `3/4`
      have hle : ∑ y ∈ T, (![3 / 4, 1 / 2, 1 / 4, 1 / 4, 1 / 4] : Fin 5 → ℝ) y ≤
          T.card * (1 / 4) + 3 / 4 := by
        have hdec : ∀ y : Fin 5, (![3 / 4, 1 / 2, 1 / 4, 1 / 4, 1 / 4] : Fin 5 → ℝ) y =
            1 / 4 + (![1 / 2, 1 / 4, 0, 0, 0] : Fin 5 → ℝ) y := fun y ↦ by
          fin_cases y <;> simp <;> norm_num
        have hnn : ∀ y : Fin 5, 0 ≤ (![1 / 2, 1 / 4, 0, 0, 0] : Fin 5 → ℝ) y := fun y ↦ by
          fin_cases y <;> simp
        have htot : ∑ y ∈ T, (![1 / 2, 1 / 4, 0, 0, 0] : Fin 5 → ℝ) y ≤ 3 / 4 := by
          refine (Finset.sum_le_univ_sum_of_nonneg hnn).trans ?_
          simp [Fin.sum_univ_five]
          norm_num
        simp only [hdec, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        linarith
      have : (T.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : T.card ≤ 2)
      rw [hsum] at hreach
      nlinarith

end Cslib.MachineLearning.TemperatureAndTruncation
