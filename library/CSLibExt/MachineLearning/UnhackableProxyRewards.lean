/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import MathlibExt.Probability.FiniteProbability

/-!
# For non-constant rewards, only an equivalent proxy can never be hacked

A policy over a finite set of answers is trained on a proxy `r'` of the true reward `r`. The proxy
is hacked when a change of the policy raises the expected proxy reward and lowers the expected true
reward. Two rewards are equivalent (`RewardEquiv`) when `r' = a r + b` with `a > 0`. A policy is a
point `π : StdSimplex ℝ Y`, and `expectation π.weights r = ∑_y π(y) r(y)` is its expected reward.

* `exists_hack_near`: if `r` and `r'` are not constant and not equivalent, then from every
  policy with full support there is a hacking move to a policy with full support, as close to it
  as one wants.
* `unhackable_iff`: for non-constant rewards, the proxy can never be hacked (`Unhackable`) if and
  only if it is equivalent to the true reward, if and only if the two rewards order all the policies
  in the same way; if the proxy or the true reward is constant, the proxy can never be hacked.
* `sameRanking_hacked`: two rewards that rank all the answers in the same order can still be
  hacked, because a policy may mix answers.

The proof of the first theorem centers the rewards, `f = r - mean r` and `g = r' - mean r'`, and
moves the policy along `v = √F g - √G f` with `F = ∑ f²`, `G = ∑ g²`. The direction `v` sums to
`0`, raises `r'` by `√G (√(F G) - P)` and lowers `r` by `√F (√(F G) - P)` per unit step, where
`P = ∑ f g`. The Cauchy–Schwarz inequality `P ≤ √(F G)` comes from
`∑ (P f - F g)² = F (F G - P²)`, and equality forces `P f = F g`, that is, equivalent rewards.

## References

* J. Skalse, N. H. R. Howe, D. Krasheninnikov and D. Krueger, *Defining and Characterizing Reward
  Hacking*, Advances in Neural Information Processing Systems (NeurIPS), 2022 (not read;
  unverified).
-/

@[expose] public section

open Convexity Finset MathlibExt.Probability.FiniteProbability
open Real (mul_self_sqrt sq_sqrt sqrt_le_sqrt sqrt_mul sqrt_pos sqrt_sq_eq_abs)

namespace Cslib.MachineLearning.UnhackableProxyRewards

variable {Y : Type*} [Fintype Y]

/-! ### Definitions -/

-- `r'` is equivalent to `r`: `r' = a r + b` with `a > 0`.
@[nolint docBlame]
def RewardEquiv (r r' : Y → ℝ) : Prop := ∃ a b : ℝ, 0 < a ∧ ∀ y, r' y = a * r y + b

-- `r'` cannot be hacked for `r`: no change of policy raises `E r'` and lowers `E r`.
@[nolint docBlame]
def Unhackable (r r' : Y → ℝ) : Prop :=
  ∀ π π₀ : StdSimplex ℝ Y, expectation π₀.weights r' < expectation π.weights r' →
    expectation π₀.weights r ≤ expectation π.weights r

/-! ### A direction that raises one reward and lowers the other -/

-- The centered reward `r - mean r`.
private noncomputable def center (r : Y → ℝ) (y : Y) : ℝ := r y - (∑ z, r z) / Fintype.card Y

-- A centered reward sums to `0`.
private theorem sum_center [Nonempty Y] (r : Y → ℝ) : ∑ y, center r y = 0 := by
  have hc : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [center, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

-- For `v` summing to `0`, `∑ r v = ∑ (center r) v`.
private theorem sum_mul_center {v : Y → ℝ} (hv : ∑ y, v y = 0) (r : Y → ℝ) :
    ∑ y, r y * v y = ∑ y, center r y * v y := by
  simp only [center, sub_mul, sum_sub_distrib, ← mul_sum, hv, mul_zero, sub_zero]

-- A non-constant reward has a nonzero centered version.
private theorem sum_center_sq_pos {r : Y → ℝ} (hr : ∃ y z, r y ≠ r z) :
    0 < ∑ y, center r y ^ 2 := by
  obtain ⟨y, z, hyz⟩ := hr
  have : center r y ≠ 0 ∨ center r z ≠ 0 := by
    by_contra h
    push Not at h
    simp only [center, sub_eq_zero] at h
    exact hyz (h.1.trans h.2.symm)
  rcases this with h | h
  · exact lt_of_lt_of_le (by positivity) (single_le_sum (f := fun y ↦ center r y ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ y))
  · exact lt_of_lt_of_le (by positivity) (single_le_sum (f := fun y ↦ center r y ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ z))

-- Strict Cauchy–Schwarz for centered rewards: unless `r'` is equivalent to `r`,
-- `∑ f g < √(∑ f²) √(∑ g²)` with `f = center r`, `g = center r'`.
private theorem inner_lt_of_not_equiv {r r' : Y → ℝ} (hr : ∃ y z, r y ≠ r z)
    (hr' : ∃ y z, r' y ≠ r' z) (hne : ¬ RewardEquiv r r') :
    ∑ y, center r y * center r' y <
      √(∑ y, center r y ^ 2) * √(∑ y, center r' y ^ 2) := by
  set F := ∑ y, center r y ^ 2
  set G := ∑ y, center r' y ^ 2
  set P := ∑ y, center r y * center r' y
  have hF : 0 < F := sum_center_sq_pos hr
  have hG : 0 < G := sum_center_sq_pos hr'
  -- `∑ (P f - F g)² = F (F G - P²)`.
  have hcs : ∑ y, (P * center r y - F * center r' y) ^ 2 = F * (F * G - P ^ 2) := by
    have e : ∀ y, (P * center r y - F * center r' y) ^ 2 =
        P ^ 2 * center r y ^ 2 - 2 * P * F * (center r y * center r' y) +
          F ^ 2 * center r' y ^ 2 := fun y ↦ by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    ring
  have hnn : 0 ≤ F * (F * G - P ^ 2) := hcs ▸ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hP2 : P ^ 2 ≤ F * G := by nlinarith
  have hsq : √F * √G = √(F * G) := (sqrt_mul hF.le G).symm
  rw [hsq]
  by_contra hge
  push Not at hge
  have habs : P ≤ √(F * G) := by
    calc P ≤ |P| := le_abs_self P
      _ = √(P ^ 2) := (sqrt_sq_eq_abs P).symm
      _ ≤ √(F * G) := sqrt_le_sqrt hP2
  have hPeq : P = √(F * G) := le_antisymm habs hge
  have hP0 : 0 < P := by rw [hPeq]; exact sqrt_pos.2 (mul_pos hF hG)
  have hP2eq : P ^ 2 = F * G := by rw [hPeq, sq_sqrt (mul_pos hF hG).le]
  -- Equality: `P f = F g`, so `r'` is equivalent to `r`.
  have hzero : ∀ y, P * center r y - F * center r' y = 0 := by
    have hs : ∑ y, (P * center r y - F * center r' y) ^ 2 = 0 := by
      rw [hcs, hP2eq, sub_self, mul_zero]
    intro y
    have := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hs y (mem_univ y)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  apply hne
  refine ⟨P / F, (∑ z, r' z) / Fintype.card Y - P / F * ((∑ z, r z) / Fintype.card Y),
    div_pos hP0 hF, fun y ↦ ?_⟩
  have h := hzero y
  simp only [center] at h
  field_simp
  linear_combination -h

-- Unless `r'` is equivalent to `r`, some direction `v` with `∑ v = 0` raises `r'` and lowers `r`.
private theorem exists_direction {r r' : Y → ℝ} (hr : ∃ y z, r y ≠ r z)
    (hr' : ∃ y z, r' y ≠ r' z) (hne : ¬ RewardEquiv r r') :
    ∃ v : Y → ℝ, ∑ y, v y = 0 ∧ 0 < ∑ y, r' y * v y ∧ ∑ y, r y * v y < 0 := by
  have hY : Nonempty Y := ⟨hr.choose⟩
  set f := center r
  set g := center r'
  set F := ∑ y, f y ^ 2
  set G := ∑ y, g y ^ 2
  set P := ∑ y, f y * g y
  have hF : 0 < F := sum_center_sq_pos hr
  have hG : 0 < G := sum_center_sq_pos hr'
  have hlt : P < √F * √G := inner_lt_of_not_equiv hr hr' hne
  refine ⟨fun y ↦ √F * g y - √G * f y, ?_, ?_, ?_⟩
  · simp only [sum_sub_distrib, ← mul_sum, sum_center, mul_zero, sub_zero, f, g]
  · have hv : ∑ y, (√F * g y - √G * f y) = 0 := by
      simp only [sum_sub_distrib, ← mul_sum, sum_center, mul_zero, sub_zero, f, g]
    rw [sum_mul_center hv r']
    have e : ∑ y, g y * (√F * g y - √G * f y) = √G * (√F * √G - P) := by
      have hG' : √G * √G = G := mul_self_sqrt hG.le
      simp only [mul_sub, sum_sub_distrib]
      have : ∑ y, g y * (√F * g y) = √F * G := by
        rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
      have h2 : ∑ y, g y * (√G * f y) = √G * P := by
        rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
      rw [this, h2]
      linear_combination (-√F) * hG'
    change 0 < ∑ y, g y * (√F * g y - √G * f y)
    rw [e]
    exact mul_pos (sqrt_pos.2 hG) (by linarith)
  · have hv : ∑ y, (√F * g y - √G * f y) = 0 := by
      simp only [sum_sub_distrib, ← mul_sum, sum_center, mul_zero, sub_zero, f, g]
    rw [sum_mul_center hv r]
    have e : ∑ y, f y * (√F * g y - √G * f y) = √F * (P - √F * √G) := by
      have hF' : √F * √F = F := mul_self_sqrt hF.le
      simp only [mul_sub, sum_sub_distrib]
      have : ∑ y, f y * (√F * g y) = √F * P := by
        rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
      have h2 : ∑ y, f y * (√G * f y) = √G * F := by
        rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
      rw [this, h2]
      linear_combination √G * hF'
    change ∑ y, f y * (√F * g y - √G * f y) < 0
    rw [e]
    exact mul_neg_of_pos_of_neg (sqrt_pos.2 hF) (by linarith)

/-! ### The theorems -/

/-- **For non-constant rewards, a proxy that is not equivalent to the true reward can be hacked
near every policy with full support.** Let $Y$ be a finite set of answers and
$r, r' : Y \to \mathbb{R}$ the true reward and the proxy, both not constant, and assume there are
no $a > 0$ and $b$ with $r' = a r + b$. For a policy $\pi$ (a probability vector on $Y$) write
$\mathbb{E}_\pi r = \sum_y \pi(y) r(y)$. Let $\pi_0$ be a policy with $\pi_0(y) > 0$ for every $y$,
and $\delta > 0$. Then there is a policy $\pi$, as close to $\pi_0$ as $\delta$ asks, with:

1. $\pi(y) > 0$ for every $y$;
2. $|\pi(y) - \pi_0(y)| \le \delta$ for every $y$;
3. $\mathbb{E}_\pi r' > \mathbb{E}_{\pi_0} r'$ and $\mathbb{E}_\pi r < \mathbb{E}_{\pi_0} r$.

Source: derived here. Background: J. Skalse, N. H. R. Howe, D. Krasheninnikov and D. Krueger,
*Defining and Characterizing Reward Hacking*, Advances in Neural Information Processing Systems
(NeurIPS), 2022 (not read; unverified). -/
theorem exists_hack_near {r r' : Y → ℝ} (hr : ∃ y z, r y ≠ r z) (hr' : ∃ y z, r' y ≠ r' z)
    (hne : ¬ RewardEquiv r r') {π₀ : StdSimplex ℝ Y} (hπ₀ : ∀ y, 0 < π₀.weights y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ π : StdSimplex ℝ Y, (∀ y, 0 < π.weights y) ∧
      (∀ y, |π.weights y - π₀.weights y| ≤ δ) ∧
      expectation π₀.weights r' < expectation π.weights r' ∧
      expectation π.weights r < expectation π₀.weights r := by
  obtain ⟨v, hv0, hv', hv⟩ := exists_direction hr hr' hne
  have hY : (univ : Finset Y).Nonempty := ⟨hr.choose, mem_univ _⟩
  set m := univ.inf' hY π₀.weights
  have hm : 0 < m := (lt_inf'_iff hY).2 fun y _ ↦ hπ₀ y
  have hmle : ∀ y, m ≤ π₀.weights y := fun y ↦ inf'_le _ (mem_univ y)
  set K := 1 + ∑ y, |v y|
  have hK : 0 < K := by positivity
  have hvK : ∀ y, |v y| ≤ K := fun y ↦ by
    have := single_le_sum (f := fun y ↦ |v y|) (fun _ _ ↦ abs_nonneg _) (mem_univ y)
    simp only [K]; linarith
  set t := min δ (m / 2) / K
  have ht : 0 < t := div_pos (lt_min hδ (by positivity)) hK
  have htv : ∀ y, |t * v y| ≤ min δ (m / 2) := fun y ↦ by
    rw [abs_mul, abs_of_pos ht]
    calc t * |v y| ≤ t * K := mul_le_mul_of_nonneg_left (hvK y) ht.le
      _ = min δ (m / 2) := div_mul_cancel₀ _ hK.ne'
  have hpos : ∀ y, 0 < π₀.weights y + t * v y := fun y ↦ by
    have h1 := (abs_le.1 (htv y)).1
    have h2 : min δ (m / 2) ≤ m / 2 := min_le_right _ _
    linarith [hmle y]
  have hsum : ∑ y, (π₀.weights y + t * v y) = 1 := by
    rw [sum_add_distrib, ← mul_sum, hv0, mul_zero, add_zero, π₀.total_of_fintype]
  -- The expected reward moves by `t ∑ r v`.
  have hE : ∀ q : Y → ℝ, expectation
      (StdSimplex.ofWeights (fun y ↦ π₀.weights y + t * v y) (fun y ↦ (hpos y).le) hsum).weights q =
        expectation π₀.weights q + t * ∑ y, q y * v y := fun q ↦ by
    simp only [expectation, StdSimplex.ofWeights_weights, add_mul, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun y _ ↦ by ring
  refine ⟨.ofWeights (fun y ↦ π₀.weights y + t * v y) (fun y ↦ (hpos y).le) hsum, fun y ↦ ?_,
    fun y ↦ ?_, ?_, ?_⟩
  · rw [StdSimplex.ofWeights_weights]
    exact hpos y
  · rw [StdSimplex.ofWeights_weights, add_sub_cancel_left]
    exact (htv y).trans (min_le_left _ _)
  · rw [hE]
    linarith [mul_pos ht hv']
  · rw [hE]
    linarith [mul_neg_of_pos_of_neg ht hv]

-- For a policy, `E (a r + b) = a E r + b`.
private theorem expectation_affine (π : StdSimplex ℝ Y) (r : Y → ℝ) (a b : ℝ) :
    expectation π.weights (fun y ↦ a * r y + b) = a * expectation π.weights r + b := by
  rw [expectation_add _ (fun y ↦ a * r y) fun _ ↦ b, expectation_const_mul,
    expectation_const π.total_of_fintype]

-- Two policies have the same expectation of a constant reward.
private theorem expectation_eq_of_const (π π₀ : StdSimplex ℝ Y) {r : Y → ℝ}
    (hr : ∀ y z, r y = r z) : expectation π.weights r = expectation π₀.weights r := by
  obtain ⟨y₀⟩ := π.nonempty
  have e : r = fun _ ↦ r y₀ := funext fun y ↦ hr y y₀
  rw [e, expectation_const π.total_of_fintype, expectation_const π₀.total_of_fintype]

/-- **For non-constant rewards, a proxy can never be hacked exactly when it is equivalent to the
true reward.** Let $Y$ be a finite set of answers and $r, r' : Y \to \mathbb{R}$ the true reward
and the proxy. For a policy $\pi$ (a probability vector on $Y$) write
$\mathbb{E}_\pi r = \sum_y \pi(y) r(y)$. Say that $r'$ is equivalent to $r$ when $r' = a r + b$ for
some $a > 0$ and $b$, and that $r'$ cannot be hacked when for all policies $\pi$ and $\pi_0$,
$\mathbb{E}_\pi r' > \mathbb{E}_{\pi_0} r'$ implies $\mathbb{E}_\pi r \ge \mathbb{E}_{\pi_0} r$.

1. If $r$ and $r'$ are not constant, then $r'$ is equivalent to $r$ if and only if $r'$ cannot be
   hacked.
2. If $r$ and $r'$ are not constant, then $r'$ is equivalent to $r$ if and only if for all
   policies $\pi$ and $\pi_0$, $\mathbb{E}_\pi r' \le \mathbb{E}_{\pi_0} r'$ exactly when
   $\mathbb{E}_\pi r \le \mathbb{E}_{\pi_0} r$.
3. If $r'$ is constant, then $r'$ cannot be hacked.
4. If $r$ is constant, then $r'$ cannot be hacked.

Source: derived here. Background: J. Skalse, N. H. R. Howe, D. Krasheninnikov and D. Krueger,
*Defining and Characterizing Reward Hacking*, Advances in Neural Information Processing Systems
(NeurIPS), 2022 (not read; unverified). -/
theorem unhackable_iff {r r' : Y → ℝ} :
    ((∃ y z, r y ≠ r z) → (∃ y z, r' y ≠ r' z) →
      (RewardEquiv r r' ↔ Unhackable r r') ∧
      (RewardEquiv r r' ↔ ∀ π π₀ : StdSimplex ℝ Y,
        (expectation π.weights r' ≤ expectation π₀.weights r' ↔
          expectation π.weights r ≤ expectation π₀.weights r))) ∧
    ((∀ y z, r' y = r' z) → Unhackable r r') ∧ ((∀ y z, r y = r z) → Unhackable r r') := by
  -- Equivalent rewards order the policies in the same way.
  have horder : RewardEquiv r r' → ∀ π π₀ : StdSimplex ℝ Y,
      (expectation π.weights r' ≤ expectation π₀.weights r' ↔
        expectation π.weights r ≤ expectation π₀.weights r) := by
    rintro ⟨a, b, ha, hab⟩ π π₀
    rw [show r' = fun y ↦ a * r y + b from funext hab, expectation_affine, expectation_affine,
      add_le_add_iff_right, mul_le_mul_iff_right₀ ha]
  -- The same order implies unhackable.
  have hunh : (∀ π π₀ : StdSimplex ℝ Y,
      (expectation π.weights r' ≤ expectation π₀.weights r' ↔
        expectation π.weights r ≤ expectation π₀.weights r)) → Unhackable r r' :=
    fun h π π₀ hlt ↦ (h π₀ π).1 hlt.le
  refine ⟨fun hr hr' ↦ ?_, fun hc π π₀ hlt ↦ ?_, fun hc π π₀ _ ↦ ?_⟩
  · -- Unhackable implies equivalent, by the first theorem at the uniform policy.
    have hback : Unhackable r r' → RewardEquiv r r' := by
      intro hu
      by_contra hne
      have hY : Nonempty Y := ⟨hr.choose⟩
      have hc : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
      obtain ⟨π, -, -, h1, h2⟩ := exists_hack_near hr hr' hne
        (π₀ := .ofWeights (fun _ ↦ 1 / Fintype.card Y) (fun _ ↦ by positivity)
          (by simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp))
        (fun y ↦ by rw [StdSimplex.ofWeights_weights]; positivity) one_pos
      linarith [hu π _ h1]
    exact ⟨⟨fun h ↦ hunh (horder h), hback⟩, ⟨horder, fun h ↦ hback (hunh h)⟩⟩
  · -- A constant proxy never strictly increases.
    exact absurd hlt (expectation_eq_of_const π₀ π hc).not_lt
  · -- A constant true reward never decreases.
    exact (expectation_eq_of_const π₀ π hc).le

/-- **Two rewards that rank all the answers in the same order can still be hacked, because a
policy may mix answers.** On three answers, the true reward $r = (0, 1, 3)$ and the proxy
$r' = (0, 2, 3)$ rank the answers in the same order. The half–half mixture $\pi$ of the first and
the last answer and the policy $\pi_0$ that always gives the middle answer satisfy:

1. $r(y) < r(z)$ if and only if $r'(y) < r'(z)$, for all answers $y$ and $z$;
2. $\mathbb{E}_\pi r' = 3/2$ and $\mathbb{E}_{\pi_0} r' = 2$;
3. $\mathbb{E}_{\pi_0} r = 1$ and $\mathbb{E}_\pi r = 3/2$.

So moving from $\pi$ to $\pi_0$ raises the expected proxy reward and lowers the expected true
reward.

Source: derived here. Background: J. Skalse, N. H. R. Howe, D. Krasheninnikov and D. Krueger,
*Defining and Characterizing Reward Hacking*, Advances in Neural Information Processing Systems
(NeurIPS), 2022 (not read; unverified). -/
theorem sameRanking_hacked :
    (∀ y z : Fin 3, (![0, 1, 3] : Fin 3 → ℝ) y < ![0, 1, 3] z ↔
      (![0, 2, 3] : Fin 3 → ℝ) y < ![0, 2, 3] z) ∧
    ∃ π π₀ : StdSimplex ℝ (Fin 3),
      ⇑π.weights = ![1 / 2, 0, 1 / 2] ∧ ⇑π₀.weights = ![0, 1, 0] ∧
      expectation π.weights ![0, 2, 3] = 3 / 2 ∧ expectation π₀.weights ![0, 2, 3] = 2 ∧
      expectation π₀.weights ![0, 1, 3] = 1 ∧ expectation π.weights ![0, 1, 3] = 3 / 2 := by
  refine ⟨fun y z ↦ ?_, .ofWeights ![1 / 2, 0, 1 / 2] (fun y ↦ ?_) ?_,
    .ofWeights ![0, 1, 0] (fun y ↦ ?_) ?_, funext fun y ↦ StdSimplex.ofWeights_weights _ _ _ y,
    funext fun y ↦ StdSimplex.ofWeights_weights _ _ _ y, ?_, ?_, ?_, ?_⟩
  · fin_cases y <;> fin_cases z <;> norm_num
  · fin_cases y <;> norm_num
  · norm_num [Fin.sum_univ_three]
  · fin_cases y <;> norm_num
  · simp [Fin.sum_univ_three]
  all_goals norm_num [expectation, Fin.sum_univ_three]

end Cslib.MachineLearning.UnhackableProxyRewards
