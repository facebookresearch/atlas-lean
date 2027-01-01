/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.MonotonePowerSumInequalities
import Mathlib.Algebra.BigOperators.Field

/-!
# The share of the largest weights does not decrease with the power

Raising positive weights to a power $\beta$ and normalizing,
$p_\beta(y) = p(y)^\beta / \sum_z p(z)^\beta$, is for $\beta > 0$ how a temperature $T = 1/\beta$
acts on a probability law. How does the probability of a set of largest weights change with $\beta$?

Setting: a finite set, positive weights $p$ and a real number $\beta$; a set $S$ holds largest
weights when $p(z) \le p(y)$ for every $y \in S$ and every $z \notin S$.

* `powerLaw`: the numbers $p_\beta$, a probability law when the weights are positive.
* `IsTopSet`: the sets of largest weights.
* `top_set_share_mono`: for $\beta \le \beta'$, the probability of a set of largest weights of $p$
  under $p_\beta$ is at most its probability under $p_{\beta'}$, strictly less when
  $\beta < \beta'$, the set is neither empty nor everything and the weights are not all equal.

**Reading.** The probability of every set of largest weights of $p$ does not decrease when the power
grows. For $0 \le \beta \le \beta'$ this means that, for every $k$, the $k$ largest probabilities of
$p_{\beta'}$ have a total at least that of the $k$ largest probabilities of $p_\beta$ (not
formalized). For a set that does not hold largest weights the probability can decrease: with the
weights $2, 1, 1$, the second point has probability $1/3$ for $\beta = 0$ and $1/4$ for $\beta = 1$.

## References

* P. R. Milgrom, *Good news and bad news: representation theorems and applications*, Bell J. Econ.
  12 (1981) 380–391, Proposition 2 (not read; unverified).
-/

@[expose] public section

open Finset

namespace MathlibExt

/-- **Weights raised to a power and normalized.** For a finite set $Y$, real weights $p$ on $Y$ and
a real number $\beta$, the point $y$ gets the number
$$p_\beta(y) = \frac{p(y)^\beta}{\sum_{z \in Y} p(z)^\beta},$$
with the real power, $0^\beta = 0$ for $\beta \ne 0$ and $0^0 = 1$, and the value $0$ when the sum
is $0$. For nonnegative weights with a positive sum of powers these numbers are a probability law;
for positive weights and $\beta = 1/T$ it is the law of the weights at the temperature $T > 0$.

Source: introduced here. -/
noncomputable def powerLaw {Y : Type*} [Fintype Y] (p : Y → ℝ) (β : ℝ) (y : Y) : ℝ :=
  p y ^ β / ∑ z, p z ^ β

/-- **Sets of largest weights.** For real weights $p$ on a set $Y$, a finite set $S$ of points of
$Y$ holds largest weights when $p(z) \le p(y)$ for every $y \in S$ and every $z \notin S$. The empty
set is such a set; with equal weights at the boundary there can be several such sets of the same
size.

Source: introduced here. -/
def IsTopSet {Y : Type*} (p : Y → ℝ) (S : Finset Y) : Prop :=
  ∀ y ∈ S, ∀ z ∉ S, p z ≤ p y

-- The share of a set under the powered weights, as a quotient of sums.
private theorem sum_powerLaw {Y : Type*} [Fintype Y] (p : Y → ℝ) (β : ℝ) (S : Finset Y) :
    ∑ y ∈ S, powerLaw p β y = (∑ y ∈ S, p y ^ β) / ∑ z, p z ^ β := by
  simp only [powerLaw, ← sum_div]

-- The sum over a set splits into the set and its complement.
private theorem sum_split_compl {Y : Type*} [Fintype Y] [DecidableEq Y] (f : Y → ℝ)
    (S : Finset Y) : ∑ y, f y = ∑ y ∈ S, f y + ∑ y ∈ Sᶜ, f y :=
  (Finset.sum_add_sum_compl S f).symm

/-- **For positive weights $p$ on a finite set and real numbers $\beta \le \beta'$, the probability
of a set $S$ of largest weights under $p_\beta = p^\beta / \sum p^\beta$ is at most its probability
under $p_{\beta'}$, and strictly less when $\beta < \beta'$, $S$ is neither empty nor the whole set
and the weights are not all equal.** Let $Y$ be a finite set, $p(y) > 0$ for every $y \in Y$,
$S \subseteq Y$ with $p(z) \le p(y)$ for every $y \in S$ and $z \notin S$, and $\beta \le \beta'$
real numbers. With $p_\beta(y) = p(y)^\beta / \sum_{z} p(z)^\beta$:

1. $\sum_{y \in S} p_\beta(y) \le \sum_{y \in S} p_{\beta'}(y)$;
2. if $\beta < \beta'$, $S \ne \emptyset$, $S \ne Y$ and $p(y) \ne p(z)$ for some $y, z \in Y$, then
   $\sum_{y \in S} p_\beta(y) < \sum_{y \in S} p_{\beta'}(y)$.

Source: derived here, except that for natural numbers $\beta \le \beta'$ and the sets
$\{y : p(y) > t\}$ item 1 is the ordering of the posterior laws of a family with a monotone
likelihood ratio, P. R. Milgrom, *Good news and bad news: representation theorems and applications*,
Bell J. Econ. 12 (1981) 380–391, Proposition 2 (not read; unverified); there the parameter is
$\log p(y)$, the prior counts the points, and the observation is the power. -/
theorem top_set_share_mono {Y : Type*} [Fintype Y] {p : Y → ℝ} (hp : ∀ y, 0 < p y)
    {S : Finset Y} (hS : IsTopSet p S) {β β' : ℝ} (hββ' : β ≤ β') :
    ∑ y ∈ S, powerLaw p β y ≤ ∑ y ∈ S, powerLaw p β' y ∧
    (β < β' → S.Nonempty → S ≠ Finset.univ → (∃ y z, p y ≠ p z) →
      ∑ y ∈ S, powerLaw p β y < ∑ y ∈ S, powerLaw p β' y) := by
  classical
  set d := β' - β with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hpow : ∀ y, p y ^ β' = p y ^ β * p y ^ d := fun y ↦ by
    rw [← Real.rpow_add (hp y)]
    congr 1
    ring
  rw [sum_powerLaw, sum_powerLaw]
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS0
    simp
  have hZ : ∀ γ : ℝ, 0 < ∑ z, p z ^ γ := fun γ ↦
    Finset.sum_pos (fun z _ ↦ Real.rpow_pos_of_pos (hp z) γ) Finset.univ_nonempty
  -- the comparison of the two quotients, with sums over the set and its complement
  set A := ∑ y ∈ S, p y ^ β with hA
  set A' := ∑ y ∈ S, p y ^ β' with hA'
  set B := ∑ y ∈ Sᶜ, p y ^ β with hB
  set B' := ∑ y ∈ Sᶜ, p y ^ β' with hB'
  have hZβ : ∑ z, p z ^ β = A + B := sum_split_compl _ S
  have hZβ' : ∑ z, p z ^ β' = A' + B' := sum_split_compl _ S
  have key : A' * B - A * B' =
      ∑ y ∈ S, ∑ z ∈ Sᶜ, p y ^ β * p z ^ β * (p y ^ d - p z ^ d) := by
    rw [hA, hA', hB, hB', sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [hpow y, hpow z]
    ring
  have hterm : ∀ y ∈ S, ∀ z ∈ Sᶜ, 0 ≤ p y ^ β * p z ^ β * (p y ^ d - p z ^ d) := by
    intro y hy z hz
    have hzy : p z ≤ p y := hS y hy z (Finset.mem_compl.1 hz)
    have := Real.rpow_le_rpow (hp z).le hzy hd0
    have := Real.rpow_pos_of_pos (hp y) β
    have := Real.rpow_pos_of_pos (hp z) β
    have : 0 ≤ p y ^ d - p z ^ d := by linarith
    positivity
  have hA0 : 0 ≤ A := sum_nonneg fun y _ ↦ (Real.rpow_pos_of_pos (hp y) β).le
  have hA'0 : 0 ≤ A' := sum_nonneg fun y _ ↦ (Real.rpow_pos_of_pos (hp y) β').le
  refine ⟨?_, fun hlt hne huniv hnc ↦ ?_⟩
  · -- the weighted Chebyshev sum inequality
    have hmono : MonovaryOn (fun y ↦ if y ∈ S then (1 : ℝ) else 0) (fun y ↦ p y ^ d)
        (Finset.univ : Finset Y) := by
      intro u _ v _ hij
      have hpij : p u < p v := by
        by_contra h
        push Not at h
        exact absurd (Real.rpow_le_rpow (hp v).le h hd0) (not_le.2 hij)
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · simp [hu, hv]
        · exact absurd (hS u hu v hv) (not_le.2 hpij)
      · by_cases hv : v ∈ S <;> simp [hu, hv]
    have hcheb := MetaMathlibExt.MonovaryOn.sum_mul_mul_sum_mul_le_sum_mul_sum_mul_mul hmono
      (w := fun y ↦ p y ^ β) (fun y _ ↦ (Real.rpow_pos_of_pos (hp y) β).le)
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_mem,
      Finset.univ_inter] at hcheb
    rw [div_le_div_iff₀ (hZ β) (hZ β')]
    have e1 : ∑ y, p y ^ β * p y ^ d = ∑ y, p y ^ β' := sum_congr rfl fun y _ ↦ (hpow y).symm
    have e2 : ∑ y ∈ S, p y ^ β * p y ^ d = A' := sum_congr rfl fun y _ ↦ (hpow y).symm
    rw [e1, e2] at hcheb
    linarith
  · -- a pair of a larger weight in the set and a smaller one outside gives the strict form
    obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨z₀, hz₀⟩ : ∃ z, z ∉ S := by
      by_contra h
      push Not at h
      exact huniv (Finset.eq_univ_iff_forall.2 h)
    have hpair : ∃ y ∈ S, ∃ z ∈ Sᶜ, p z < p y := by
      by_contra h
      push Not at h
      obtain ⟨a, b, hab⟩ := hnc
      have hall : ∀ x, p x = p z₀ := by
        intro x
        by_cases hx : x ∈ S
        · exact le_antisymm (h x hx z₀ (Finset.mem_compl.2 hz₀)) (hS x hx z₀ hz₀)
        · exact le_antisymm ((hS y₀ hy₀ x hx).trans (h y₀ hy₀ z₀ (Finset.mem_compl.2 hz₀)))
            ((hS y₀ hy₀ z₀ hz₀).trans (h y₀ hy₀ x (Finset.mem_compl.2 hx)))
      exact hab (by rw [hall a, hall b])
    obtain ⟨y, hy, z, hz, hzy⟩ := hpair
    have hdpos : 0 < d := by rw [hd]; linarith
    have hpos : 0 < A' * B - A * B' := by
      rw [key]
      refine Finset.sum_pos' (fun a ha ↦ sum_nonneg fun b hb ↦ hterm a ha b hb) ⟨y, hy, ?_⟩
      refine Finset.sum_pos' (fun b hb ↦ hterm y hy b hb) ⟨z, hz, ?_⟩
      have := Real.rpow_lt_rpow (hp z).le hzy hdpos
      have := Real.rpow_pos_of_pos (hp y) β
      have := Real.rpow_pos_of_pos (hp z) β
      have : 0 < p y ^ d - p z ^ d := by linarith
      positivity
    rw [div_lt_div_iff₀ (hZ β) (hZ β'), hZβ, hZβ']
    nlinarith

end MathlibExt
