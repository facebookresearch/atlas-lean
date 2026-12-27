/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.TrackAndStopAllocation

/-! # Half of the pulls on the best arm

To find the best arm with few samples one should pull the arms in proportions that depend on the
unknown means. How much is lost by the simple rule that puts half of the pulls on the best arm and
shares the rest among the others?

For proportions $w$ of the pulls among the arms, a probability law on the arms, and a family of
alternatives $\ell$ with divergences $D(\ell, a) \ge 0$, the rate of $w$ is
$r(w) = \inf_\ell \sum_a w_a D(\ell, a)$, and the characteristic time is $1/\sup_w r(w)$. For
Bernoulli arms these are the information rate of the proportions and the characteristic time of
best-arm identification.

* `withShare`: from proportions with a share $w_b < 1$ on the best arm, the proportions that give it
  the share $\beta$ and rescale the others.
* `min_mul_rate_le_rate_withShare`: changing the share of the best arm from $w_b < 1$ to $\beta$ in
  this way keeps at least $\min(\beta/w_b, (1 - \beta)/(1 - w_b))$ of the rate.
* `min_mul_iSup_rate_le_iSup_share`: with at least two arms, the supremum of the rates of the
  proportions with the share $\beta$ on the best arm is at least $\min(\beta, 1 - \beta)$ times the
  supremum over all proportions.
* `allocationRate_half_on_best`: for Bernoulli arms, at least two, one half on the best arm at most
  doubles the characteristic time, for the supremum over the ways to share the other half.
* `equalGapRate`, `equalGapRate_best_share`: for $K \ge 2$ Gaussian arms with equal gaps and unit
  variance, the best rate for a given share of the best arm, and a best share.
* `equal_gaps_ratio`: the factor $2K/(1 + \sqrt{K - 1})^2$ between the best rate and the rate with
  one half on the best arm, for $K \ge 2$ Gaussian arms of unit variance with equal gaps
  $\Delta > 0$: $1$ for $K = 2$, $10/9$ for $K = 5$, $5/4$ for $K = 10$, with the limit $2$.

**Reading.** With at least two arms, one half on the best arm multiplies the characteristic time by
at most $2$, in the sense of the supremum over the ways to share the other half, which need not be
reached for a general family of alternatives. For ten Gaussian arms of unit variance with equal gaps
$\Delta > 0$ the factor is $5/4$. The factor $2$ cannot be improved for all numbers of arms at once.
Nothing is claimed on sampling rules that reach these proportions, on how to share the pulls among
the other arms when the gaps are unequal, or on stopping rules.

## References

* A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th Annual
  Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49 (2016),
  998–1027 (not read; unverified).
* E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in
  Multi-Armed Bandit Models*, JMLR 17 (2016), 1–42, Theorem 6 and equations (8)–(9), p. 11 (not
  read; unverified).
-/

@[expose] public section

open Finset Filter Topology
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit.HalfOnTheBestArm

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
-- The masses of a law on a finite set sum to one.
private theorem sum_pmf (w : PMF α) : ∑ a, w a = 1 := by
  rw [← tsum_fintype (L := .unconditional _), PMF.tsum_coe]

-- The masses off one point sum to one minus its mass.
private theorem sum_erase_pmf (w : PMF α) (b : α) : ∑ a ∈ univ.erase b, w a = 1 - w b := by
  have h := sum_pmf w
  rw [← add_sum_erase _ _ (mem_univ b)] at h
  exact ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top w b) (by rw [add_comm]; exact h)

/-- **Proportions with a given share of the best arm.** Let $w$ be a probability law on a finite set
of arms, $b$ an arm with $w_b < 1$ and $0 \le \beta \le 1$. The law $w^\beta$ gives the mass $\beta$
to $b$ and the mass
$$w_a \, \frac{1 - \beta}{1 - w_b}$$
to every other arm $a$: the other arms keep their relative proportions and share $1 - \beta$.

Source: introduced here. -/
noncomputable def withShare (w : PMF α) (b : α) (hb : w b < 1) (β : ℝ≥0∞) (hβ : β ≤ 1) :
    PMF α :=
  PMF.ofFintype (fun a ↦ if a = b then β else w a * ((1 - β) / (1 - w b))) (by
    rw [← add_sum_erase _ _ (mem_univ b),
      sum_congr rfl (g := fun a ↦ w a * ((1 - β) / (1 - w b))) fun a ha ↦ by
        simp [ne_of_mem_erase ha],
      ← sum_mul, sum_erase_pmf,
      ENNReal.mul_div_cancel (tsub_pos_of_lt hb).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top)]
    simpa using add_tsub_cancel_of_le hβ)

omit [DecidableEq α] in
-- A rate grows at least by `c` when every proportion grows at least by `c`.
private theorem mul_rate_le {Λ : Type*} (D : Λ → α → ℝ≥0∞) {w w' : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a, c * w a ≤ w' a) : c * ⨅ l, ∑ a, w a * D l a ≤ ⨅ l, ∑ a, w' a * D l a :=
  le_iInf fun l ↦ by
    calc c * ⨅ l, ∑ a, w a * D l a ≤ c * ∑ a, w a * D l a := by gcongr; exact iInf_le _ l
      _ = ∑ a, c * w a * D l a := by rw [mul_sum]; simp only [mul_assoc]
      _ ≤ ∑ a, w' a * D l a := by gcongr with a; exact h a

/-- **When the best arm $b$ has a share $w_b < 1$, changing it to $\beta$ and rescaling the other
arms keeps at least $\min(\beta/w_b, (1 - \beta)/(1 - w_b))$ of the rate, for every family of
alternatives.** Let $\alpha$ be a finite set of arms with a best arm $b$, and let a family of
alternatives $\ell$, of any index set, have divergences $D(\ell, a) \in [0, +\infty]$ for every arm
$a$. For proportions $w$, a probability law on the arms, the rate of $w$ is
$r(w) = \inf_\ell \sum_a w_a D(\ell, a)$, in $[0, +\infty]$. Let $w$ be proportions with $w_b < 1$,
let $0 \le \beta \le 1$, and let $w^\beta$ be the proportions with the share $\beta$ on $b$ and
$w_a(1 - \beta)/(1 - w_b)$ on every other arm. Then:

1. $w^\beta_b = \beta$;
2. $\min\left(\frac{\beta}{w_b}, \frac{1 - \beta}{1 - w_b}\right) r(w) \le r(w^\beta)$.

The arithmetic is that of $[0, +\infty]$: $\beta/0 = +\infty$ for $\beta > 0$, $0/0 = 0$ and
$0 \cdot (+\infty) = 0$. So for $w_b = 0$ the factor is $1 - \beta$ when $\beta > 0$, and it is $0$
when $\beta = 0$, where the bound says nothing although $w^\beta = w$.

Source: derived here. -/
theorem min_mul_rate_le_rate_withShare {Λ : Type*} (D : Λ → α → ℝ≥0∞) (w : PMF α) (b : α)
    (hb : w b < 1) {β : ℝ≥0∞} (hβ : β ≤ 1) :
    withShare w b hb β hβ b = β ∧
    min (β / w b) ((1 - β) / (1 - w b)) * ⨅ l, ∑ a, w a * D l a ≤
      ⨅ l, ∑ a, withShare w b hb β hβ a * D l a := by
  have hb' : withShare w b hb β hβ b = β := by simp [withShare]
  refine ⟨hb', mul_rate_le D fun a ↦ ?_⟩
  by_cases ha : a = b
  · subst ha
    rw [hb']
    exact ENNReal.mul_le_of_le_div (min_le_left _ _)
  · have : withShare w b hb β hβ a = w a * ((1 - β) / (1 - w b)) := by simp [withShare, ha]
    rw [this]
    calc min (β / w b) ((1 - β) / (1 - w b)) * w a ≤ (1 - β) / (1 - w b) * w a := by
          gcongr; exact min_le_right _ _
      _ = w a * ((1 - β) / (1 - w b)) := mul_comm _ _

omit [DecidableEq α] in
/-- **With at least two arms and the share $\beta \in [0, 1]$ on the best arm, the supremum of the
rates is at least $\min(\beta, 1 - \beta)$ times the supremum over all proportions, for every family
of alternatives.** Let $\alpha$ be a finite set of arms with a best arm $b$, and let a family of
alternatives $\ell$, of any index set, have divergences $D(\ell, a) \in [0, +\infty]$ for every arm
$a$. For proportions $w$, a probability law on the arms, the rate of $w$ is
$r(w) = \inf_\ell \sum_a w_a D(\ell, a)$, in $[0, +\infty]$. Assume that there are at least two
arms, and let $0 \le \beta \le 1$. Then
$$\min(\beta, 1 - \beta) \sup_w r(w) \le \sup_{w : w_b = \beta} r(w).$$

So for $0 < \beta < 1$ the reciprocal of the supremum with the share $\beta$ on the best arm is at
most $1/\min(\beta, 1 - \beta)$ times the reciprocal of the supremum over all proportions (not
formalized); this factor is least, equal to $2$, at $\beta = 1/2$. The suprema need not be reached.

Source: derived here. -/
theorem min_mul_iSup_rate_le_iSup_share [Nontrivial α] {Λ : Type*} (D : Λ → α → ℝ≥0∞) (b : α)
    {β : ℝ≥0∞} (hβ : β ≤ 1) :
    min β (1 - β) * ⨆ w : PMF α, ⨅ l, ∑ a, w a * D l a ≤
      ⨆ (w : PMF α) (_ : w b = β), ⨅ l, ∑ a, w a * D l a := by
  classical
  rw [ENNReal.mul_iSup]
  refine iSup_le fun w ↦ ?_
  rcases (PMF.coe_le_one w b).lt_or_eq with hb | hb
  · -- Rescale the other arms.
    obtain ⟨hb', hle⟩ := min_mul_rate_le_rate_withShare D w b hb hβ
    refine le_trans ?_ (le_iSup₂_of_le (withShare w b hb β hβ) hb' hle)
    have h1 : β ≤ β / w b := by
      calc β = β / 1 := (div_one β).symm
        _ ≤ β / w b := ENNReal.div_le_div_left (PMF.coe_le_one w b) β
    have h2 : 1 - β ≤ (1 - β) / (1 - w b) := by
      calc 1 - β = (1 - β) / 1 := (div_one _).symm
        _ ≤ (1 - β) / (1 - w b) := ENNReal.div_le_div_left tsub_le_self _
    have hmin : min β (1 - β) ≤ min (β / w b) ((1 - β) / (1 - w b)) := min_le_min h1 h2
    gcongr
  · -- All the mass is on the best arm: move `1 - β` of it to another arm.
    obtain ⟨a₀, ha₀⟩ := exists_ne b
    have hzero : ∀ a, a ≠ b → w a = 0 := fun a ha ↦ by
      have h := sum_erase_pmf w b
      rw [hb, tsub_self] at h
      exact (sum_eq_zero_iff.1 h) a (mem_erase.2 ⟨ha, mem_univ a⟩)
    let w' : PMF α := PMF.ofFintype (fun a ↦ if a = b then β else if a = a₀ then 1 - β else 0)
      (by
        rw [← add_sum_erase _ _ (mem_univ b),
          sum_congr rfl (g := fun a ↦ if a = a₀ then 1 - β else 0) fun a ha ↦ by
            simp [ne_of_mem_erase ha],
          sum_ite_eq' _ a₀]
        simpa [ha₀] using add_tsub_cancel_of_le hβ)
    have hw' : w' b = β := by simp [w']
    refine le_trans ?_ (le_iSup₂_of_le w' hw' le_rfl)
    refine mul_rate_le D fun a ↦ ?_
    by_cases ha : a = b
    · subst ha
      rw [hw', hb, mul_one]
      exact min_le_left _ _
    · rw [hzero a ha, mul_zero]
      exact zero_le

/-- **For at least two Bernoulli arms with interior success probabilities and a unique best arm, one
half of the pulls on the best arm at most doubles the characteristic time, and the share $\beta$ on
the best arm keeps at least $\min(\beta, 1 - \beta)$ of the best information rate, for the supremum
over the ways to share the other pulls.** Let $\mu$ have $k \ge 2$ arms with success probabilities
in $(0, 1)$ and a unique best arm $b$. For proportions $w$ let
$r(w) = \inf_\lambda \sum_a w_a\, d(\mu_a, \lambda_a)$, the infimum over the instances $\lambda$ of
the same kind whose best arm is not $b$, with $d$ the relative entropy of two Bernoulli laws; the
characteristic time is $T^*(\mu) = 1/\sup_w r(w)$. Then:

1. for every $0 \le \beta \le 1$,
   $\min(\beta, 1 - \beta) \sup_w r(w) \le \sup_{w : w_b = \beta} r(w)$;
2. $T_{1/2}(\mu) \le 2\, T^*(\mu)$, where $T_{1/2}(\mu) = 1/\sup_{w : w_b = 1/2} r(w)$.

Source: derived here. The rate and the characteristic time are those of A. Garivier and E. Kaufmann,
*Optimal Best Arm Identification with Fixed Confidence*, 29th Annual Conference on Learning Theory
(COLT 2016), Proceedings of Machine Learning Research 49 (2016), 998–1027 (not read; unverified). -/
theorem allocationRate_half_on_best {k : ℕ} (hk : 2 ≤ k) (μ : BernoulliIdentificationInstance k) :
    (∀ β : ℝ≥0∞, β ≤ 1 → min β (1 - β) * ⨆ w, μ.allocationRate w ≤
      ⨆ (w : PMF (Fin k)) (_ : w μ.best = β), μ.allocationRate w) ∧
    (⨆ (w : PMF (Fin k)) (_ : w μ.best = 2⁻¹), μ.allocationRate w)⁻¹ ≤
      2 * μ.characteristicTime := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have hgen : ∀ β : ℝ≥0∞, β ≤ 1 → min β (1 - β) * ⨆ w, μ.allocationRate w ≤
      ⨆ (w : PMF (Fin k)) (_ : w μ.best = β), μ.allocationRate w := fun β hβ ↦
    min_mul_iSup_rate_le_iSup_share
      (fun (l : {l : BernoulliIdentificationInstance k // l.best ≠ μ.best}) a ↦
        MathlibExt.InformationTheory.binaryRelativeEntropy (μ.prob a) (l.val.prob a)) μ.best hβ
  refine ⟨hgen, ?_⟩
  have h := hgen 2⁻¹ (ENNReal.inv_le_one.2 one_le_two)
  rw [ENNReal.one_sub_inv_two, min_self] at h
  rw [BernoulliIdentificationInstance.characteristicTime_eq_inv_iSup_allocationRate]
  calc (⨆ (w : PMF (Fin k)) (_ : w μ.best = 2⁻¹), μ.allocationRate w)⁻¹
      ≤ (2⁻¹ * ⨆ w, μ.allocationRate w)⁻¹ := ENNReal.inv_le_inv.2 h
    _ = 2 * (⨆ w, μ.allocationRate w)⁻¹ := by
      rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), inv_inv]

/-- **The rate of proportions for Gaussian arms with equal gaps and unit variance.** For $K \ge 2$
arms with a best arm $b$, a gap $\Delta$ and proportions $w$, the rate of $w$ is
$$\min_{a \ne b} \frac{w_b w_a}{w_b + w_a} \frac{\Delta^2}{2},$$
with $0/0 = 0$; for one arm there is no term and the value is $0$. For $\Delta > 0$ and Gaussian
arms of unit variance with the means $\mu_b$ and $\mu_a = \mu_b - \Delta$ for $a \ne b$, this is the
infimum of $\sum_c w_c (\mu_c - \lambda_c)^2/2$ over the alternatives $\lambda$ with
$\lambda_a \ge \lambda_b$ for some $a \ne b$, since for each $a$ the least value of
$(w_b(\mu_b - \lambda_b)^2 + w_a(\mu_a - \lambda_a)^2)/2$ under $\lambda_a \ge \lambda_b$ is
$\frac{w_b w_a}{w_b + w_a} \frac{\Delta^2}{2}$ (not formalized); here the formula is the definition.

Source: introduced here. -/
noncomputable def equalGapRate {K : ℕ} (b : Fin K) (Δ : ℝ) (w : Fin K → ℝ) : ℝ :=
  ⨅ a : {a // a ≠ b}, w b * w a / (w b + w a) * Δ ^ 2 / 2

/-- **For $K \ge 2$ Gaussian arms with equal gaps and unit variance, with the share
$\beta \in (0, 1)$ on the best arm the best rate is
$\beta(1 - \beta)/(1 + (K - 2)\beta) \cdot \Delta^2/2$, reached by sharing the rest equally; this
rate is largest at the share $1/(1 + \sqrt{K - 1})$, where it equals $2K/(1 + \sqrt{K - 1})^2$ times
the rate with one half on the best arm.** Let $K \ge 2$, $b$ an arm, $\Delta$ a real number,
$s = \sqrt{K - 1}$, and
$$g(\beta) = \frac{\beta(1 - \beta)}{1 + (K -
2)\beta} \frac{\Delta^2}{2},$$ and let the rate of proportions $w$ be
$\min_{a \ne b} \frac{w_b w_a}{w_b + w_a} \frac{\Delta^2}{2}$. Then:

1. for $0 < \beta < 1$ and every probability law $w$ on the arms with $w_b = \beta$, the rate of $w$
   is at most $g(\beta)$: the least of the $K - 1$ terms is at most the term at the mean share
   $(1 - \beta)/(K - 1)$ of the other arms;
2. for $0 < \beta < 1$, the proportions with $\beta$ on $b$ and $(1 - \beta)/(K - 1)$ on every other
   arm have the rate $g(\beta)$, so sharing equally is best;
3. $g(\beta) \le g(1/(1 + s))$ for every $\beta \in [0, 1]$;
4. $g(1/(1 + s)) = \frac{2K}{(1 + s)^2}\, g(1/2)$.

Source: derived here, except that the value for $K = 2$ is known. For two Gaussian arms of unit
variance with the gap $\Delta > 0$, the best rate, the supremum over the proportions of the infimum
of the weighted divergences over the alternatives, is $\Delta^2/8$, and its reciprocal $8/\Delta^2$
is the characteristic time: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed
Confidence*, 29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027, equation (1)
(PDF p. 4) and Section 2.2, two-arm and Gaussian cases (PDF p. 6) (not read; unverified). The
infimum over the alternatives of the armwise maximum of the divergences has the same value
$\Delta^2/8$: E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification
in Multi-Armed Bandit Models*, JMLR 17 (2016), 1–42, Theorem 6 and equations (8)–(9), p. 11 (not
read; unverified). -/
theorem equalGapRate_best_share {K : ℕ} (hK : 2 ≤ K) (b : Fin K) (Δ : ℝ) :
    let s := Real.sqrt (K - 1)
    let g : ℝ → ℝ := fun β ↦ β * (1 - β) / (1 + (K - 2) * β) * Δ ^ 2 / 2
    (∀ (β : ℝ) (w : Fin K → ℝ), 0 < β → β < 1 → (∀ a, 0 ≤ w a) → w b = β → ∑ a, w a = 1 →
      equalGapRate b Δ w ≤ g β) ∧
    (∀ β : ℝ, 0 < β → β < 1 →
      equalGapRate b Δ (fun a ↦ if a = b then β else (1 - β) / (K - 1)) = g β) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 → g β ≤ g (1 / (1 + s))) ∧
    g (1 / (1 + s)) = 2 * K / (1 + s) ^ 2 * g (1 / 2) := by
  intro s g
  have : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.2 hK
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hs2 : s ^ 2 = (K : ℝ) - 1 := Real.sq_sqrt hK1.le
  have hs1 : 1 ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hKs : (K : ℝ) = s ^ 2 + 1 := by linarith
  have hD : 0 ≤ Δ ^ 2 / 2 := by positivity
  -- The value at the equal share of the other arms.
  have hval : ∀ β : ℝ, 0 < β → β < 1 →
      β * ((1 - β) / (K - 1)) / (β + (1 - β) / (K - 1)) * Δ ^ 2 / 2 = g β := by
    intro β hβ0 hβ1
    have h1 : (K : ℝ) - 1 ≠ 0 := hK1.ne'
    have h2 : 0 < 1 + ((K : ℝ) - 2) * β := by nlinarith
    have h3 : 0 < β * ((K : ℝ) - 1) + (1 - β) := by nlinarith
    simp only [g]
    have e : β + (1 - β) / ((K : ℝ) - 1) = (1 + ((K : ℝ) - 2) * β) / ((K : ℝ) - 1) := by
      field_simp
      ring
    rw [e]
    field_simp
  -- A larger share of the other arm gives a larger term.
  have hmono : ∀ β x y : ℝ, 0 < β → 0 ≤ x → x ≤ y →
      β * x / (β + x) * Δ ^ 2 / 2 ≤ β * y / (β + y) * Δ ^ 2 / 2 := by
    intro β x y hβ hx hxy
    have h : β * x / (β + x) ≤ β * y / (β + y) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg β)]
    have := mul_le_mul_of_nonneg_right h (sq_nonneg Δ)
    simp only [mul_div_assoc] at this ⊢
    nlinarith
  have hbdd : ∀ w : Fin K → ℝ, BddBelow (Set.range fun a : {a // a ≠ b} ↦
      w b * w a / (w b + w a) * Δ ^ 2 / 2) := fun w ↦ (Set.finite_range _).bddBelow
  -- The value of the best share.
  have hgs : g (1 / (1 + s)) = 1 / (1 + s) ^ 2 * (Δ ^ 2 / 2) := by
    have hs0 : s ≠ 0 := by positivity
    have hs1' : s + s ^ 2 ≠ 0 := by positivity
    have hs2' : 1 + s ≠ 0 := by positivity
    simp only [g]
    rw [hKs]
    field_simp
    rw [div_eq_iff (by nlinarith)]
    ring
  refine ⟨fun β w hβ0 hβ1 hw hwb hw1 ↦ ?_, fun β hβ0 hβ1 ↦ ?_, fun β hβ0 hβ1 ↦ ?_, ?_⟩
  · -- Some other arm has at most the mean share of the others.
    have hrest : ∑ a ∈ univ.erase b, w a = 1 - β := by
      rw [← add_sum_erase _ _ (mem_univ b), hwb] at hw1
      linarith
    have hcard : ((univ.erase b).card : ℝ) = (K : ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega)]
      simp
    obtain ⟨a, ha, hwa⟩ := exists_le_of_sum_le (s := univ.erase b)
      (f := w) (g := fun _ ↦ (1 - β) / ((K : ℝ) - 1)) ⟨(exists_ne b).choose,
        mem_erase.2 ⟨(exists_ne b).choose_spec, mem_univ _⟩⟩ (by
        rw [hrest, sum_const, nsmul_eq_mul, hcard]
        field_simp
        rfl)
    calc equalGapRate b Δ w ≤ w b * w a / (w b + w a) * Δ ^ 2 / 2 :=
          ciInf_le (hbdd w) ⟨a, ne_of_mem_erase ha⟩
      _ ≤ β * ((1 - β) / (K - 1)) / (β + (1 - β) / (K - 1)) * Δ ^ 2 / 2 := by
          rw [hwb]; exact hmono β _ _ hβ0 (hw a) hwa
      _ = g β := hval β hβ0 hβ1
  · obtain ⟨a₀, ha₀⟩ := exists_ne b
    have : Nonempty {a // a ≠ b} := ⟨⟨a₀, ha₀⟩⟩
    set w₀ : Fin K → ℝ := fun a ↦ if a = b then β else (1 - β) / ((K : ℝ) - 1) with hw₀
    have hterm : ∀ a : {a // a ≠ b}, w₀ b * w₀ a / (w₀ b + w₀ a) * Δ ^ 2 / 2 = g β := fun a ↦ by
      rw [← hval β hβ0 hβ1]
      simp [w₀, a.2]
    apply le_antisymm
    · exact (ciInf_le (hbdd w₀) ⟨a₀, ha₀⟩).trans_eq (hterm _)
    · exact le_ciInf fun a ↦ (hterm a).ge
  · rw [hgs]
    simp only [g]
    have h2 : 0 < 1 + ((K : ℝ) - 2) * β := by nlinarith
    have key : β * (1 - β) / (1 + ((K : ℝ) - 2) * β) ≤ 1 / (1 + s) ^ 2 := by
      rw [div_le_div_iff₀ h2 (by positivity), hKs]
      nlinarith [sq_nonneg ((1 + s) * β - 1)]
    have := mul_le_mul_of_nonneg_right key hD
    simp only [mul_div_assoc] at this ⊢
    linarith
  · rw [hgs]
    simp only [g]
    have hK0 : (0 : ℝ) < K := by linarith
    field_simp
    ring

/-- **The factor $\rho(K) = 2K/(1 + \sqrt{K - 1})^2$ is $1$ for $K = 2$, $10/9$ for $K = 5$ and
$5/4$ for $K = 10$, is less than $2$ for every $K \ge 2$, and tends to $2$.** For $K \ge 2$ Gaussian
arms of unit variance with equal gaps $\Delta > 0$, $\rho(K)$ is the ratio of the best rate to the
rate with one half on the best arm and the rest shared equally. For natural numbers $K$:

1. $\rho(2) = 1$, so with two such arms one half on the best arm is optimal;
2. $\rho(5) = 10/9$ and $\rho(10) = 5/4$;
3. $\rho(K) < 2$ for every $K \ge 2$;
4. $\rho(K) \to 2$ as $K \to \infty$, so the factor $2$ cannot be improved as a bound valid for
   every number of arms.

Source: derived here. -/
theorem equal_gaps_ratio :
    let ρ : ℕ → ℝ := fun K ↦ 2 * K / (1 + Real.sqrt (K - 1)) ^ 2
    ρ 2 = 1 ∧ ρ 5 = 10 / 9 ∧ ρ 10 = 5 / 4 ∧ (∀ K, 2 ≤ K → ρ K < 2) ∧ Tendsto ρ atTop (𝓝 2) := by
  intro ρ
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  -- For `K ≥ 1`, `(1 + √(K - 1))² = K + 2√(K - 1)`.
  have hsq : ∀ K : ℕ, 1 ≤ K → (1 + Real.sqrt ((K : ℝ) - 1)) ^ 2 =
      K + 2 * Real.sqrt ((K : ℝ) - 1) := fun K hK ↦ by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ K - 1 by linarith)
    nlinarith [hs]
  refine ⟨?_, ?_, ?_, fun K hK ↦ ?_, ?_⟩
  · simp only [ρ]; norm_num
  · simp only [ρ]; norm_num [h4]
  · simp only [ρ]; norm_num [h9]
  · simp only [ρ]
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hs : 0 < Real.sqrt ((K : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
    rw [hsq K (by omega), div_lt_iff₀ (by positivity)]
    linarith
  · -- `ρ K = 2 / (1 + 2 √(K - 1) / K)` and `√(K - 1) / K` tends to `0`.
    have hf : Tendsto (fun K : ℕ ↦ Real.sqrt ((K : ℝ) - 1) / K) atTop (𝓝 0) := by
      have hup : Tendsto (fun K : ℕ ↦ (Real.sqrt (K : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · exact Eventually.of_forall fun K ↦ by positivity
      · filter_upwards [eventually_ge_atTop 1] with K hK
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
        have hsK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 (by linarith)
        have hle : Real.sqrt ((K : ℝ) - 1) ≤ Real.sqrt K := Real.sqrt_le_sqrt (by linarith)
        have hKK : Real.sqrt (K : ℝ) * Real.sqrt K = K := Real.mul_self_sqrt (by linarith)
        calc Real.sqrt ((K : ℝ) - 1) / K ≤ Real.sqrt K / K :=
              div_le_div_of_nonneg_right hle (by linarith)
          _ = (Real.sqrt K)⁻¹ := by
              nth_rw 2 [← hKK]
              rw [← div_div, div_self hsK.ne', one_div]
    have hlim : Tendsto (fun K : ℕ ↦ 2 / (1 + 2 * (Real.sqrt ((K : ℝ) - 1) / K))) atTop
        (𝓝 (2 / (1 + 2 * 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hf)) (by norm_num)
    rw [show (2 : ℝ) / (1 + 2 * 0) = 2 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hs : 0 ≤ Real.sqrt ((K : ℝ) - 1) := Real.sqrt_nonneg _
    simp only [ρ]
    rw [hsq K hK]
    field_simp

end Cslib.MachineLearning.Bandit.HalfOnTheBestArm
