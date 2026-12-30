/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.ConstrainedOptimization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Several attempts at an uncertain answer

A model may give `K` answers, drawn independently from a law `π` on a finite set of answers, and it
is rewarded if one of them is right. At most one answer is right, and the model does not know
which: it is answer `y` with probability `b(y) ≥ 0`, so that `∑_y b(y) ≤ 1`. The probability of
success is `S_K(π) = ∑_y b(y) (1 - (1 - π(y))^K)`; the results on the maximizers of `S_K` hold for
every `b ≥ 0`. With one attempt a point mass at a most likely answer is optimal. With two or more
attempts a point mass is optimal only when no other answer can be right: if some answer can be
right, the best law is unique, it charges the answers with `b(y)` above a level `λ`, with
`π(y) = 1 - (λ / b(y))^{1/(K-1)}` there, and the best law for `K + 1` attempts charges at least the
answers charged by the best law for `K` attempts. For two answers and two attempts it gives each
answer its probability of being right, divided by the sum of the two.

## Statements

* `severalAttempts_isMaxOn_iff`: the optimality condition, and when a point mass is optimal.
* `severalAttempts_best_law`: existence, uniqueness and form of the best law, the answers used
  for more attempts, and the case of two answers and two attempts.

## References

* L. D. Stone, *Theory of Optimal Search*, Academic Press, 1975 (not read; unverified).
-/

@[expose] public section

open Finset MathlibExt.Analysis.Convex.ConstrainedOptimization

namespace Cslib.MachineLearning.VerifiableRewards

variable {n : ℕ}

/-! ### The tangent inequality -/

-- The tangent inequality of `x ↦ x^(m+1)` on `[0, ∞)`:
-- `v^(m+1) + (m+1) v^m (u - v) ≤ u^(m+1)` for `u, v ≥ 0`.
private theorem tangent_le (m : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v ^ (m + 1) + (m + 1) * v ^ m * (u - v) ≤ u ^ (m + 1) := by
  rcases hv.lt_or_eq with hv0 | hv0
  · have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ (u - v) / v by
      rw [le_div_iff₀ hv0]; linarith) (m + 1)
    have e1 : u ^ (m + 1) = v ^ (m + 1) * (1 + (u - v) / v) ^ (m + 1) := by
      rw [← mul_pow]; congr 1; field_simp; ring
    have e2 : v ^ (m + 1) + (m + 1) * v ^ m * (u - v) =
        v ^ (m + 1) * (1 + ((m + 1 : ℕ) : ℝ) * ((u - v) / v)) := by
      push_cast; field_simp; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · subst hv0
    rcases m with _ | m
    · simp
    · simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, mul_zero, zero_mul, add_zero, sub_zero]
      positivity

/-! ### The success probability on the simplex -/

-- The coordinates of a point of the simplex are at most `1`.
private theorem le_one_of_mem {π : Fin n → ℝ} (hπ : π ∈ simplex n) (y : Fin n) : π y ≤ 1 :=
  (simplex_subset_Icc n hπ).2 y

-- Moving mass `t ≤ π y` from `y` to `z` stays in the simplex.
private theorem move_mem {π : Fin n → ℝ} (hπ : π ∈ simplex n) {y z : Fin n} (hyz : y ≠ z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ π y) :
    (fun w ↦ π w + t * ((if w = z then 1 else 0) - (if w = y then 1 else 0))) ∈ simplex n := by
  refine ⟨fun w ↦ ?_, ?_⟩
  · by_cases hwz : w = z
    · subst hwz
      simp only [↓reduceIte, Ne.symm hyz]
      linarith [hπ.1 w]
    · by_cases hwy : w = y
      · subst hwy; simp only [hwz, ↓reduceIte]; linarith
      · simp only [hwz, hwy, ↓reduceIte]; linarith [hπ.1 w]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [mem_univ, ↓reduceIte, hπ.2]
    ring

-- The first-order condition at a maximizer: an answer charged by `π` has the largest value of
-- `b(y) (1 - π(y))^{K-1}`.
private theorem le_of_isMaxOn (b : Fin n → ℝ) {K : ℕ} (hK : 1 ≤ K) {π : Fin n → ℝ}
    (hπ : π ∈ simplex n)
    (hmax : IsMaxOn (fun π ↦ ∑ y, b y * (1 - (1 - π y) ^ K)) (simplex n) π) {y z : Fin n}
    (hy : 0 < π y) : b z * (1 - π z) ^ (K - 1) ≤ b y * (1 - π y) ^ (K - 1) := by
  by_contra hlt
  push Not at hlt
  have hyz : y ≠ z := by rintro rfl; exact lt_irrefl _ hlt
  set d : Fin n → ℝ := fun w ↦ (if w = z then 1 else 0) - (if w = y then 1 else 0) with hd
  set f : ℝ → ℝ := fun t ↦ ∑ w, b w * (1 - (1 - (π w + t * d w)) ^ K) with hf
  -- The derivative of the success probability in the direction `d`.
  have hder : HasDerivAt f (K * (b z * (1 - π z) ^ (K - 1) - b y * (1 - π y) ^ (K - 1))) 0 := by
    have h : ∀ w ∈ (univ : Finset (Fin n)), HasDerivAt
        (fun t ↦ b w * (1 - (1 - (π w + t * d w)) ^ K))
        (b w * (K * (1 - π w) ^ (K - 1) * d w)) 0 := fun w _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - (π w + t * d w)) (-d w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d w)).const_add (π w) |>.const_sub 1
      have h2 := (h1.pow K).const_sub 1 |>.const_mul (b w)
      convert h2 using 1
      simp only [zero_mul, add_zero]
      ring
    refine (HasDerivAt.fun_sum h).congr_deriv ?_
    have e : ∀ w, b w * (K * (1 - π w) ^ (K - 1) * d w) =
        K * (b w * (1 - π w) ^ (K - 1)) * (if w = z then 1 else 0) -
          K * (b w * (1 - π w) ^ (K - 1)) * (if w = y then 1 else 0) := fun w ↦ by
      simp only [hd]; ring
    rw [Finset.sum_congr rfl fun w _ ↦ e w, Finset.sum_sub_distrib]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  have hpos : 0 < K * (b z * (1 - π z) ^ (K - 1) - b y * (1 - π y) ^ (K - 1)) :=
    mul_pos (by exact_mod_cast hK) (by linarith)
  have hslope := hder.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t⁻¹ • (f (0 + t) - f 0) :=
    hslope.eventually (lt_mem_nhds hpos)
  have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo 0 (π y) :=
    Ioo_mem_nhdsGT hy
  obtain ⟨t, ht1, ht2⟩ := (hev.and hev2).exists
  have hmem := move_mem hπ hyz ht2.1.le ht2.2.le
  have hle := (isMaxOn_iff.1 hmax) _ hmem
  have hf0 : f 0 = ∑ w, b w * (1 - (1 - π w) ^ K) := by simp [hf]
  have hft : f (0 + t) = ∑ w, b w * (1 - (1 - (π w + t * d w)) ^ K) := by simp [hf]
  rw [smul_eq_mul, hft, hf0] at ht1
  have : 0 < ∑ w, b w * (1 - (1 - (π w + t * d w)) ^ K) - ∑ w, b w * (1 - (1 - π w) ^ K) :=
    pos_of_mul_pos_right ht1 (inv_pos.2 ht2.1).le
  simp only [hd] at this
  linarith

/-- **The optimal law of several attempts equalizes the marginal gains of the answers it uses.**
Let $Y$ be a finite set of answers, $b(y) \ge 0$ for every $y \in Y$ and $K \ge 1$. For a
probability vector $\pi$ on $Y$, let
$$S(\pi) = \sum_y b(y)\,\big(1 - (1 - \pi(y))^K\big)$$
When at most one answer is right, answer $y$ with probability $b(y)$, so that $\sum_y b(y) \le 1$,
this is the probability that one of $K$ independent draws from $\pi$ is right. The statements hold
for every $b \ge 0$:

1. a probability vector $\pi$ maximizes $S$ over the probability vectors if and only if there is
   a real number $\nu$ with $b(y)(1 - \pi(y))^{K-1} \le \nu$ for every $y$, with equality
   whenever $\pi(y) > 0$;
2. for $K = 1$, the point mass at $y_0$ maximizes $S$ if and only if $b(y) \le b(y_0)$ for
   every $y$;
3. for $K \ge 2$, the point mass at $y_0$ maximizes $S$ if and only if $b(y) = 0$ for every
   $y \ne y_0$.

Source: derived here. Background: L. D. Stone, *Theory of Optimal Search*, Academic Press, 1975
(not read; unverified). -/
theorem severalAttempts_isMaxOn_iff {n : ℕ} (b : Fin n → ℝ) (hb : ∀ y, 0 ≤ b y) {K : ℕ}
    (hK : 1 ≤ K) :
    let S : (Fin n → ℝ) → ℝ := fun π ↦ ∑ y, b y * (1 - (1 - π y) ^ K)
    (∀ π ∈ simplex n, (IsMaxOn S (simplex n) π ↔
      ∃ ν, ∀ y, b y * (1 - π y) ^ (K - 1) ≤ ν ∧ (0 < π y → b y * (1 - π y) ^ (K - 1) = ν))) ∧
    (K = 1 → ∀ y₀, (IsMaxOn S (simplex n) (Pi.single y₀ 1) ↔ ∀ y, b y ≤ b y₀)) ∧
    (2 ≤ K → ∀ y₀, (IsMaxOn S (simplex n) (Pi.single y₀ 1) ↔ ∀ y ≠ y₀, b y = 0)) := by
  intro S
  -- The optimality condition.
  have hcond : ∀ π ∈ simplex n, (IsMaxOn S (simplex n) π ↔
      ∃ ν, ∀ y, b y * (1 - π y) ^ (K - 1) ≤ ν ∧
        (0 < π y → b y * (1 - π y) ^ (K - 1) = ν)) := by
    intro π hπ
    constructor
    · intro hmax
      obtain ⟨y₁, hy₁⟩ : ∃ y, 0 < π y := by
        by_contra h
        push Not at h
        have : ∑ y, π y ≤ 0 := Finset.sum_nonpos fun y _ ↦ h y
        linarith [hπ.2]
      refine ⟨b y₁ * (1 - π y₁) ^ (K - 1), fun y ↦ ⟨le_of_isMaxOn b hK hπ hmax hy₁,
        fun hy ↦ le_antisymm (le_of_isMaxOn b hK hπ hmax hy₁) (le_of_isMaxOn b hK hπ hmax hy)⟩⟩
    · rintro ⟨ν, hν⟩
      refine isMaxOn_iff.2 fun π' hπ' ↦ ?_
      obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hν
      -- The tangent inequality, coordinate by coordinate.
      have htan : ∀ y, b y * (1 - (1 - π' y) ^ (m + 1)) ≤ b y * (1 - (1 - π y) ^ (m + 1)) +
          (m + 1) * (b y * (1 - π y) ^ m) * (π' y - π y) := fun y ↦ by
        have h := tangent_le m (sub_nonneg.2 (le_one_of_mem hπ' y))
          (sub_nonneg.2 (le_one_of_mem hπ y))
        have := mul_le_mul_of_nonneg_left h (hb y)
        nlinarith
      have h1 : ∑ y, b y * (1 - π y) ^ m * π' y ≤ ν := by
        calc ∑ y, b y * (1 - π y) ^ m * π' y ≤ ∑ y, ν * π' y :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hν y).1 (hπ'.1 y)
          _ = ν := by rw [← Finset.mul_sum, hπ'.2, mul_one]
      have h2 : ∑ y, b y * (1 - π y) ^ m * π y = ν := by
        calc ∑ y, b y * (1 - π y) ^ m * π y = ∑ y, ν * π y :=
              Finset.sum_congr rfl fun y _ ↦ by
                rcases (hπ.1 y).lt_or_eq with h | h
                · rw [(hν y).2 h]
                · rw [← h, mul_zero, mul_zero]
          _ = ν := by rw [← Finset.mul_sum, hπ.2, mul_one]
      calc S π' = ∑ y, b y * (1 - (1 - π' y) ^ (m + 1)) := rfl
        _ ≤ ∑ y, (b y * (1 - (1 - π y) ^ (m + 1)) +
              (m + 1) * (b y * (1 - π y) ^ m) * (π' y - π y)) :=
            Finset.sum_le_sum fun y _ ↦ htan y
        _ = S π + (m + 1) * (∑ y, b y * (1 - π y) ^ m * π' y -
              ∑ y, b y * (1 - π y) ^ m * π y) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ ≤ S π := by
            have : (0 : ℝ) ≤ m + 1 := by positivity
            nlinarith
  -- The vertices.
  have hvert : ∀ y₀ : Fin n, (Pi.single y₀ 1 : Fin n → ℝ) ∈ simplex n := fun y₀ ↦ by
    refine ⟨fun y ↦ ?_, by simp⟩
    by_cases h : y = y₀
    · subst h; simp
    · simp [h]
  refine ⟨hcond, fun hK1 y₀ ↦ ?_, fun hK2 y₀ ↦ ?_⟩
  · subst hK1
    rw [hcond _ (hvert y₀)]
    simp only [Nat.sub_self, pow_zero, mul_one]
    constructor
    · rintro ⟨ν, hν⟩ y
      rw [(hν y₀).2 (by simp)]
      exact (hν y).1
    · intro h
      refine ⟨b y₀, fun y ↦ ⟨h y, fun hy ↦ ?_⟩⟩
      by_cases hyy : y = y₀
      · rw [hyy]
      · simp [hyy] at hy
  · rw [hcond _ (hvert y₀)]
    have hz : (0 : ℝ) ^ (K - 1) = 0 := zero_pow (by omega)
    constructor
    · rintro ⟨ν, hν⟩ y hy
      have h0 := (hν y₀).2 (by simp)
      simp only [Pi.single_eq_same, sub_self, hz, mul_zero] at h0
      have h1 := (hν y).1
      simp only [Pi.single_eq_of_ne hy, sub_zero, one_pow, mul_one] at h1
      linarith [hb y]
    · intro h
      refine ⟨0, fun y ↦ ?_⟩
      by_cases hyy : y = y₀
      · subst hyy; simp [hz]
      · simp [Pi.single_eq_of_ne hyy, h y hyy]

-- The level of a maximizer for `K ≥ 2` attempts: there is `ν ≥ 0` such that `π` charges exactly
-- the answers with `b(y) > ν`, with `b(y) (1 - π(y))^{K-1} = ν` on them.
private theorem level_of_isMaxOn (b : Fin n → ℝ) (hb : ∀ y, 0 ≤ b y) (hb0 : ∃ y, b y ≠ 0)
    {K : ℕ} (hK : 2 ≤ K) {π : Fin n → ℝ} (hπ : π ∈ simplex n)
    (hmax : IsMaxOn (fun π ↦ ∑ y, b y * (1 - (1 - π y) ^ K)) (simplex n) π) :
    ∃ ν, 0 ≤ ν ∧ ∀ y, (0 < π y ↔ ν < b y) ∧
      (0 < π y → b y * (1 - π y) ^ (K - 1) = ν) := by
  obtain ⟨ν, hν⟩ := ((severalAttempts_isMaxOn_iff b hb (by omega : 1 ≤ K)).1 π hπ).1 hmax
  obtain ⟨z, hz⟩ := hb0
  have hzpos : 0 < b z := lt_of_le_of_ne (hb z) (Ne.symm hz)
  have hK1 : K - 1 ≠ 0 := by omega
  have hle1 := le_one_of_mem hπ
  have hν0 : 0 ≤ ν := le_trans (mul_nonneg (hb z) (pow_nonneg (sub_nonneg.2 (hle1 z)) _))
    (hν z).1
  -- An answer with `b(y) = 0` is not charged.
  have hzero : ∀ y, b y = 0 → π y = 0 := by
    intro y hy
    by_contra hpos
    have hpos' : 0 < π y := lt_of_le_of_ne (hπ.1 y) (Ne.symm hpos)
    have h0 : ν = 0 := by rw [← (hν y).2 hpos', hy, zero_mul]
    have h1 := (hν z).1
    rw [h0] at h1
    have h2 : (1 - π z) ^ (K - 1) ≤ 0 := by
      by_contra h; push Not at h; nlinarith
    have h3 : (1 - π z) ^ (K - 1) = 0 :=
      le_antisymm h2 (pow_nonneg (sub_nonneg.2 (hle1 z)) _)
    have h4 : π z = 1 := by
      have := (pow_eq_zero_iff hK1).1 h3
      linarith
    have hyz : y ≠ z := by rintro rfl; exact hz hy
    have : π y + π z ≤ ∑ w, π w := by
      rw [← Finset.sum_pair hyz]
      exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ ↦ hπ.1 w
    linarith [hπ.2]
  refine ⟨ν, hν0, fun y ↦ ⟨⟨fun hy ↦ ?_, fun hy ↦ ?_⟩, (hν y).2⟩⟩
  · have hby : 0 < b y := lt_of_le_of_ne (hb y) fun h ↦ (hzero y h.symm ▸ hy).ne' rfl
    have hlt : (1 - π y) ^ (K - 1) < 1 :=
      pow_lt_one₀ (sub_nonneg.2 (hle1 y)) (by linarith) hK1
    rw [← (hν y).2 hy]
    nlinarith
  · by_contra h
    have h0 : π y = 0 := le_antisymm (not_lt.1 h) (hπ.1 y)
    have := (hν y).1
    rw [h0, sub_zero, one_pow, mul_one] at this
    linarith

-- Two points of the simplex, one below the other coordinate by coordinate, are equal.
private theorem eq_of_le {π π' : Fin n → ℝ} (hπ : π ∈ simplex n) (hπ' : π' ∈ simplex n)
    (hle : ∀ y, π' y ≤ π y) : π' = π := by
  have h := (Finset.sum_eq_sum_iff_of_le fun y (_ : y ∈ univ) ↦ hle y).1 (hπ'.2.trans hπ.2.symm)
  exact funext fun y ↦ h y (mem_univ y)

/-- **With several attempts the best law is unique and charges exactly the answers whose weight is
above a level.** Let $Y$ be a finite set of answers and $b(y) \ge 0$ for every $y \in Y$, with
$b(y) > 0$ for some $y$. For $K \ge 1$ and a probability vector $\pi$ on $Y$, let
$S_K(\pi) = \sum_y b(y)\,\big(1 - (1 - \pi(y))^K\big)$. When at most one answer is right, answer
$y$ with probability $b(y)$, so that $\sum_y b(y) \le 1$, this is the probability that one of $K$
independent draws from $\pi$ is right. The statements hold for every such $b$:

1. for every $K \ge 2$ there is exactly one probability vector that maximizes $S_K$ over the
   probability vectors;
2. for every $K \ge 2$ and every maximizer $\pi$ of $S_K$ there is $\lambda \ge 0$ such that, for
   every $y$, $\pi(y) = \max\big(0, 1 - (\lambda / b(y))^{1/(K-1)}\big)$ if $b(y) > 0$ and
   $\pi(y) = 0$ if $b(y) = 0$, and $\pi(y) > 0$ exactly when $b(y) > \lambda$;
3. for every $K \ge 2$, every answer charged by a maximizer of $S_K$ is charged by every maximizer
   of $S_{K+1}$;
4. if $Y$ has two elements, the vector $b / \sum_z b(z)$ maximizes $S_2$.

Source: derived here. Background: L. D. Stone, *Theory of Optimal Search*, Academic Press, 1975
(not read; unverified). -/
theorem severalAttempts_best_law {n : ℕ} (b : Fin n → ℝ) (hb : ∀ y, 0 ≤ b y)
    (hb0 : ∃ y, b y ≠ 0) :
    let S : ℕ → (Fin n → ℝ) → ℝ := fun K π ↦ ∑ y, b y * (1 - (1 - π y) ^ K)
    (∀ K, 2 ≤ K → ∃! π, π ∈ simplex n ∧ IsMaxOn (S K) (simplex n) π) ∧
    (∀ K, 2 ≤ K → ∀ π ∈ simplex n, IsMaxOn (S K) (simplex n) π →
      ∃ l, 0 ≤ l ∧ ∀ y,
        π y = (if 0 < b y then max 0 (1 - (l / b y) ^ (1 / ((K : ℝ) - 1))) else 0) ∧
        (0 < π y ↔ l < b y)) ∧
    (∀ K, 2 ≤ K → ∀ π ∈ simplex n, ∀ π' ∈ simplex n, IsMaxOn (S K) (simplex n) π →
      IsMaxOn (S (K + 1)) (simplex n) π' → ∀ y, 0 < π y → 0 < π' y) ∧
    (n = 2 → IsMaxOn (S 2) (simplex n) fun y ↦ b y / ∑ z, b z) := by
  intro S
  have hle1 : ∀ {π : Fin n → ℝ}, π ∈ simplex n → ∀ y, π y ≤ 1 := fun hπ ↦ le_one_of_mem hπ
  -- Two maximizers for the same `K`: the one of larger level is below the other.
  have hcomp : ∀ K, 2 ≤ K → ∀ π ∈ simplex n, ∀ π' ∈ simplex n, ∀ ν ν' : ℝ, 0 ≤ ν → ν ≤ ν' →
      (∀ y, (0 < π y ↔ ν < b y) ∧ (0 < π y → b y * (1 - π y) ^ (K - 1) = ν)) →
      (∀ y, (0 < π' y ↔ ν' < b y) ∧ (0 < π' y → b y * (1 - π' y) ^ (K - 1) = ν')) →
      ∀ y, π' y ≤ π y := by
    intro K hK π hπ π' hπ' ν ν' hν0 hνν' h h' y
    rcases (hπ'.1 y).lt_or_eq with hy | hy
    · have hb' := (h' y).1.1 hy
      have hpy : 0 < π y := (h y).1.2 (lt_of_le_of_lt hνν' hb')
      have hby : 0 < b y := by linarith
      have e1 := (h y).2 hpy
      have e2 := (h' y).2 hy
      have hpow : (1 - π y) ^ (K - 1) ≤ (1 - π' y) ^ (K - 1) := by
        by_contra hc; push Not at hc; nlinarith
      have := (pow_le_pow_iff_left₀ (sub_nonneg.2 (hle1 hπ y)) (sub_nonneg.2 (hle1 hπ' y))
        (by omega : K - 1 ≠ 0)).1 hpow
      linarith
    · rw [← hy]; exact hπ.1 y
  refine ⟨fun K hK ↦ ?_, fun K hK π hπ hmax ↦ ?_, fun K hK π hπ π' hπ' hmax hmax' ↦ ?_,
    fun hn ↦ ?_⟩
  · -- Existence and uniqueness.
    obtain ⟨z, hz⟩ := hb0
    have hne : (simplex n).Nonempty := ⟨simplexCenter n, simplexCenter_mem_simplex
      (fun h ↦ by subst h; exact Fin.elim0 z)⟩
    have hcont : ContinuousOn (S K) (simplex n) :=
      (continuous_finsetSum _ fun y _ ↦ continuous_const.mul
        (continuous_const.sub ((continuous_const.sub (continuous_apply y)).pow K))).continuousOn
    obtain ⟨π, hπ, hmax⟩ := (isCompact_simplex n).exists_isMaxOn hne hcont
    refine ⟨π, ⟨hπ, hmax⟩, fun π' ⟨hπ', hmax'⟩ ↦ ?_⟩
    obtain ⟨ν, hν0, hν⟩ := level_of_isMaxOn b hb ⟨z, hz⟩ hK hπ hmax
    obtain ⟨ν', hν0', hν'⟩ := level_of_isMaxOn b hb ⟨z, hz⟩ hK hπ' hmax'
    rcases le_total ν ν' with h | h
    · exact eq_of_le hπ hπ' (hcomp K hK π hπ π' hπ' ν ν' hν0 h hν hν')
    · exact (eq_of_le hπ' hπ (hcomp K hK π' hπ' π hπ ν' ν hν0' h hν' hν)).symm
  · -- The formula for the best law.
    obtain ⟨ν, hν0, hν⟩ := level_of_isMaxOn b hb hb0 hK hπ hmax
    refine ⟨ν, hν0, fun y ↦ ⟨?_, (hν y).1⟩⟩
    have hr : (1 / ((K : ℝ) - 1)) = (((K - 1 : ℕ) : ℝ))⁻¹ := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, one_div]
    have hr0 : (0 : ℝ) ≤ 1 / ((K : ℝ) - 1) := by
      rw [hr]; positivity
    split_ifs with hby
    · rcases (hπ.1 y).lt_or_eq with hpy | hpy
      · have e := (hν y).2 hpy
        have hx : (1 - π y) = (ν / b y) ^ (1 / ((K : ℝ) - 1)) := by
          rw [← e, mul_div_cancel_left₀ _ hby.ne', hr,
            Real.pow_rpow_inv_natCast (sub_nonneg.2 (hle1 hπ y)) (by omega)]
        rw [← hx, max_eq_right (by linarith)]
        ring
      · have hge : b y ≤ ν := not_lt.1 fun h ↦ ((hν y).1.2 h).ne' hpy.symm
        have h1 : 1 ≤ ν / b y := by rw [le_div_iff₀ hby]; linarith
        have h2 : 1 ≤ (ν / b y) ^ (1 / ((K : ℝ) - 1)) := Real.one_le_rpow h1 hr0
        rw [← hpy, max_eq_left (by linarith)]
    · have hb0' : b y = 0 := le_antisymm (not_lt.1 hby) (hb y)
      have : ¬ 0 < π y := fun h ↦ by have := (hν y).1.1 h; linarith
      exact le_antisymm (not_lt.1 this) (hπ.1 y)
  · -- More attempts use more answers.
    obtain ⟨ν, hν0, hν⟩ := level_of_isMaxOn b hb hb0 hK hπ hmax
    obtain ⟨ν', hν0', hν'⟩ := level_of_isMaxOn b hb hb0 (by omega) hπ' hmax'
    simp only [Nat.add_sub_cancel] at hν'
    intro y hy
    rcases le_or_gt ν' ν with h | h
    · exact (hν' y).1.2 (lt_of_le_of_lt h ((hν y).1.1 hy))
    · have hle : ∀ w, π' w ≤ π w := by
        intro w
        rcases (hπ'.1 w).lt_or_eq with hw | hw
        · have hb' := (hν' w).1.1 hw
          have hpw : 0 < π w := (hν w).1.2 (by linarith)
          have hbw : 0 < b w := by linarith
          have e1 := (hν w).2 hpw
          have e2 := (hν' w).2 hw
          have hz0 : 0 ≤ 1 - π' w := sub_nonneg.2 (hle1 hπ' w)
          have hx0 : 0 ≤ 1 - π w := sub_nonneg.2 (hle1 hπ w)
          have hzK : (1 - π' w) ^ K ≤ (1 - π' w) ^ (K - 1) :=
            pow_le_pow_of_le_one hz0 (by linarith [hπ'.1 w]) (by omega)
          have hpow : (1 - π w) ^ (K - 1) < (1 - π' w) ^ (K - 1) := by
            by_contra hc; push Not at hc; nlinarith
          have := (pow_lt_pow_iff_left₀ hx0 hz0 (by omega : K - 1 ≠ 0)).1 hpow
          linarith
        · rw [← hw]; exact hπ.1 w
      rw [eq_of_le hπ hπ' hle]
      exact hy
  · -- Two answers and two attempts.
    subst hn
    have hs : ∑ z, b z = b 0 + b 1 := Fin.sum_univ_two b
    have hpos : 0 < b 0 + b 1 := by
      rw [← hs]
      obtain ⟨y, hy⟩ := hb0
      exact Finset.sum_pos' (fun z _ ↦ hb z) ⟨y, mem_univ y, lt_of_le_of_ne (hb y) (Ne.symm hy)⟩
    have hmem : (fun y ↦ b y / ∑ z, b z) ∈ simplex 2 := by
      refine ⟨fun y ↦ div_nonneg (hb y) (by rw [hs]; exact hpos.le), ?_⟩
      rw [← Finset.sum_div, div_self (by rw [hs]; exact hpos.ne')]
    refine ((severalAttempts_isMaxOn_iff b hb (le_refl 1 |>.trans (by norm_num : 1 ≤ 2))).1 _
      hmem).2 ⟨b 0 * b 1 / (b 0 + b 1), fun y ↦ ?_⟩
    have e : b y * (1 - b y / ∑ z, b z) ^ (2 - 1) = b 0 * b 1 / (b 0 + b 1) := by
      rw [hs]
      fin_cases y <;> simp <;> field_simp <;> ring
    exact ⟨e.le, fun _ ↦ e⟩

end Cslib.MachineLearning.VerifiableRewards
