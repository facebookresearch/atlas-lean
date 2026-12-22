/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MetricFacilityLocation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Random dictatorship for facility location

For finitely many agents reporting locations in a pseudometric space, random dictatorship places
the facility at the report of an agent drawn uniformly at random. It is strategyproof, its expected
social cost is at most `2 - 2 / n` times the optimal social cost, where `n` is the number of agents,
no smaller factor bounds it once two locations are at positive distance, and with three agents on
the star with three arms of length one it is not group strategyproof even in the weak sense that
some member of every deviating coalition is not strictly better off.

## Main definitions

* `MetricFacilityLocation.randomDictatorship`: the mechanism.
* `MetricFacilityLocation.IsWeaklyGroupStrategyproof`: no nonempty coalition can change its reports
  so that every member is strictly better off. Strong group strategyproofness
  (`MetricFacilityLocation.IsGroupStrategyproof`) implies it
  (`MetricFacilityLocation.IsGroupStrategyproof.isWeaklyGroupStrategyproof`).

## Main results

* `MetricFacilityLocation.isStrategyproof_and_isApproximation_randomDictatorship`: random
  dictatorship is strategyproof and a factor-`(2 - 2 / n)` approximation for the social cost, the
  factor is the least one when two locations are at positive distance, and with three agents it is
  not weakly group strategyproof on a space containing the center and the leaves of a star with
  three arms of length one.

## References

* N. Alon, M. Feldman, A. D. Procaccia and M. Tennenholtz, *Strategyproof Approximation
  Mechanisms for Location on Networks*, arXiv:0907.2049v1 (2009) (the version read): §2,
  Mechanism 1, Theorem 3.1 and the remarks after it (pp. 4–7). The published version,
  *Strategyproof Approximation of the Minimax on Networks*, Mathematics of Operations Research
  35(3) (2010), 513–526 (not read), is about the maximum cost.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MetricFacilityLocation

variable {ι X : Type*}

/-- **Random dictatorship.** For finitely many agents reporting locations in a set $X$, the random
dictatorship mechanism draws an agent uniformly at random and places the facility at that agent's
reported location: at the reports $x$ of $n$ agents, it puts probability $k/n$ on a location
reported by $k$ of them.

Source: introduced here, for Mechanism 1 of N. Alon, M. Feldman, A. D. Procaccia and
M. Tennenholtz, *Strategyproof Approximation Mechanisms for Location on Networks*,
arXiv:0907.2049v1 (2009) (the version read), §3.2 (p. 6), which is stated there for agents located
on a graph. -/
noncomputable def randomDictatorship [Fintype ι] [Nonempty ι] : Mechanism ι X :=
  fun x => (PMF.uniformFintype ι).map x

variable [PseudoMetricSpace X]

/-- **Weak group strategyproofness.** A facility-location mechanism for finitely many agents with
locations in a pseudometric space is weakly group strategyproof if, whenever a nonempty finite
coalition of agents changes its reports while the other reports stay the same, some member of
the coalition is not strictly better off: its expected distance to the facility does not
decrease.

Source: introduced here, for the group strategyproofness of N. Alon, M. Feldman,
A. D. Procaccia and M. Tennenholtz, *Strategyproof Approximation Mechanisms for Location on
Networks*, arXiv:0907.2049v1 (2009) (the version read), §2 (p. 5), which is stated there for
coalitions of agents located on a graph. -/
def IsWeaklyGroupStrategyproof (f : Mechanism ι X) : Prop :=
  ∀ (x x' : ι → X) (S : Finset ι), S.Nonempty → (∀ i, i ∉ S → x' i = x i) →
    ∃ i ∈ S, agentCost x i (f x) ≤ agentCost x i (f x')

-- Strong group strategyproofness implies weak group strategyproofness.
theorem IsGroupStrategyproof.isWeaklyGroupStrategyproof {f : Mechanism ι X}
    (h : IsGroupStrategyproof f) : IsWeaklyGroupStrategyproof f := by
  intro x x' S hS hx
  by_contra hne
  simp only [not_exists, not_and, not_le] at hne
  obtain ⟨i, hi⟩ := hS
  exact h x x' S hx ⟨fun j hj => (hne j hj).le, i, hi, hne i hi⟩

variable [Fintype ι] [Nonempty ι]

-- The cost of agent `i` under random dictatorship at the reports `y`: the average of the distances
-- from its true location to the reports.
theorem agentCost_randomDictatorship (x y : ι → X) (i : ι) :
    agentCost x i (randomDictatorship y) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ j, edist (x i) (y j) := by
  rw [agentCost, randomDictatorship, PMF.expectENN_map, PMF.expectENN_uniformOfFintype]
  rfl

-- The expected social cost of random dictatorship: the average social cost of the reports.
theorem expectENN_socialCost_randomDictatorship (x : ι → X) :
    (randomDictatorship x).expectENN (socialCost x) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ j, socialCost x (x j) := by
  rw [randomDictatorship, PMF.expectENN_map, PMF.expectENN_uniformOfFintype]
  rfl

omit [Nonempty ι] in
-- The social cost as the extended real of the sum of the distances.
private theorem socialCost_eq_ofReal (x : ι → X) (y : X) :
    socialCost x y = ENNReal.ofReal (∑ i, dist (x i) y) := by
  rw [socialCost, ENNReal.ofReal_sum_of_nonneg fun i _ => dist_nonneg]
  simp [edist_dist]

-- The inverse of the number of agents as an extended real.
private theorem inv_card_eq_ofReal :
    (Fintype.card ι : ℝ≥0∞)⁻¹ = ENNReal.ofReal (Fintype.card ι : ℝ)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]

-- The expected social cost of random dictatorship as an extended real.
private theorem expectENN_socialCost_randomDictatorship_eq_ofReal (x : ι → X) :
    (randomDictatorship x).expectENN (socialCost x) =
      ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ j, ∑ i, dist (x i) (x j)) := by
  rw [expectENN_socialCost_randomDictatorship, inv_card_eq_ofReal,
    ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp_rw [socialCost_eq_ofReal]
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun i _ => dist_nonneg]

omit [Nonempty ι] in
-- The sum of all pairwise distances is at most `2 n - 2` times the social cost of any location.
private theorem sum_sum_dist_le (x : ι → X) (y : X) :
    ∑ j, ∑ i, dist (x i) (x j) ≤ (2 * Fintype.card ι - 2) * ∑ i, dist (x i) y := by
  classical
  have key : ∀ i j, dist (x i) (x j) + (if i = j then dist (x i) y + dist (x j) y else 0) ≤
      dist (x i) y + dist (x j) y := by
    intro i j
    split_ifs with h
    · subst h
      simp
    · simpa [dist_comm y (x j)] using dist_triangle (x i) y (x j)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [← Finset.mul_sum] at hsum
  nlinarith [hsum]

-- The factor `2 - 2 / n` in the reals.
private theorem coe_two_sub_two_div_card :
    ((2 - 2 / (Fintype.card ι : ℝ≥0) : ℝ≥0) : ℝ) = 2 - 2 / (Fintype.card ι : ℝ) := by
  have hn : (1 : ℝ≥0) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [NNReal.coe_sub (div_le_self zero_le_two hn)]
  simp

-- At every profile and every location `y`, the expected social cost of random dictatorship is at
-- most `2 - 2 / n` times the social cost of `y`.
private theorem expectENN_socialCost_randomDictatorship_le (x : ι → X) (y : X) :
    (randomDictatorship x).expectENN (socialCost x) ≤
      ((2 - 2 / (Fintype.card ι : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * socialCost x y := by
  rw [expectENN_socialCost_randomDictatorship_eq_ofReal, socialCost_eq_ofReal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    coe_two_sub_two_div_card]
  apply ENNReal.ofReal_le_ofReal
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := sum_sum_dist_le x y
  have hS : 0 ≤ ∑ i, dist (x i) y := Finset.sum_nonneg fun i _ => dist_nonneg
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ j, ∑ i, dist (x i) (x j)
      ≤ (Fintype.card ι : ℝ)⁻¹ * ((2 * Fintype.card ι - 2) * ∑ i, dist (x i) y) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hn.le)
    _ = (2 - 2 / Fintype.card ι) * ∑ i, dist (x i) y := by
        field_simp

/-- **Random dictatorship is strategyproof and $(2 - 2/n)$-approximate.** Let $X$ be a
pseudometric space with distance $d$, and let $n \ge 1$ agents report locations in $X$. An agent's
cost for a lottery over facility locations is its expected distance to the facility, and the social
cost of a location is the sum of the agents' distances to it.
1. Random dictatorship is strategyproof: no agent lowers its cost by changing its own report while
   the other reports stay the same.
2. At every profile, its expected social cost is at most $2 - 2/n$ times the infimum of the social
   cost over the locations of $X$.
3. At every profile, its expected social cost is at most $2$ times that infimum.
4. If two points of $X$ are at positive distance, then for every $\beta \ge 0$ with
   $\beta < 2 - 2/n$ there is a profile at which its expected social cost exceeds $\beta$ times
   that infimum.
5. With three agents, random dictatorship is not weakly group strategyproof on $X$ whenever $X$
   contains points $c, u_1, u_2, u_3$ with $d(c, u_i) = 1$ for every $i$ and $d(u_i, u_j) = 2$ for
   $i \ne j$, as the center and the leaves of a star with three arms of length $1$ do.

Source: derived here, for Theorem 3.1 of N. Alon, M. Feldman, A. D. Procaccia and
M. Tennenholtz, *Strategyproof Approximation Mechanisms for Location on Networks*,
arXiv:0907.2049v1 (2009) (the version read) (p. 6), with the tightness of its bound and the star
with three arms that the remarks after it give (p. 7), which are stated there for agents on a
graph, with a remark extending the bound to every metric space. -/
theorem isStrategyproof_and_isApproximation_randomDictatorship [DecidableEq ι] :
    IsStrategyproof (randomDictatorship : Mechanism ι X) ∧
      IsApproximation (randomDictatorship : Mechanism ι X) socialCost
        (2 - 2 / (Fintype.card ι : ℝ≥0)) ∧
      IsApproximation (randomDictatorship : Mechanism ι X) socialCost 2 ∧
      (∀ y z : X, 0 < dist y z → ∀ β : ℝ≥0, β < 2 - 2 / (Fintype.card ι : ℝ≥0) →
        ¬ IsApproximation (randomDictatorship : Mechanism ι X) socialCost β) ∧
      ∀ (c : X) (u : Fin 3 → X), (∀ i, dist c (u i) = 1) →
        (∀ i j, i ≠ j → dist (u i) (u j) = 2) →
        ¬ IsWeaklyGroupStrategyproof (randomDictatorship : Mechanism (Fin 3) X) := by
  classical
  -- The approximation by the factor `2 - 2 / n`.
  have happrox : IsApproximation (randomDictatorship : Mechanism ι X) socialCost
      (2 - 2 / (Fintype.card ι : ℝ≥0)) := by
    intro x
    by_cases hβ : (2 - 2 / (Fintype.card ι : ℝ≥0) : ℝ≥0) = 0
    · obtain ⟨i⟩ := ‹Nonempty ι›
      have h := expectENN_socialCost_randomDictatorship_le x (x i)
      rw [hβ, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at h
      rw [h]
      exact zero_le
    · rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast hβ) ENNReal.coe_ne_top]
      exact le_iInf fun y => expectENN_socialCost_randomDictatorship_le x y
  refine ⟨?_, happrox, ?_, ?_, ?_⟩
  · -- Strategyproofness.
    intro x i r
    rw [agentCost_randomDictatorship, agentCost_randomDictatorship]
    gcongr with j
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
  · -- The factor `2`.
    intro x
    refine (happrox x).trans ?_
    gcongr
    exact_mod_cast tsub_le_self
  · -- No smaller factor.
    intro y z hyz β hβ happ
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    set x : ι → X := fun i => if i = i₀ then y else z with hx
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    -- The social cost of `z` is `d(y, z)`.
    have hz : ∑ i, dist (x i) z = dist y z := by
      rw [Fintype.sum_eq_add_sum_compl i₀]
      have : ∀ i ∈ ({i₀}ᶜ : Finset ι), dist (x i) z = 0 := by
        intro i hi
        rw [Finset.mem_compl, Finset.mem_singleton] at hi
        simp [hx, hi]
      rw [Finset.sum_congr rfl this]
      simp [hx]
    -- The sum of all pairwise distances is `2 (n - 1) d(y, z)`.
    have hpair : ∑ j, ∑ i, dist (x i) (x j) = 2 * ((Fintype.card ι : ℝ) - 1) * dist y z := by
      have hc : ((Finset.univ \ {i₀} : Finset ι).card : ℝ) = Fintype.card ι - 1 := by
        rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Finset.card_singleton,
          Nat.cast_sub Fintype.card_pos]
        simp
      have hinner : ∀ j, ∑ i, dist (x i) (x j) =
          if j = i₀ then ((Fintype.card ι : ℝ) - 1) * dist y z else dist y z := by
        intro j
        rw [Fintype.sum_eq_add_sum_compl i₀]
        by_cases hj : j = i₀
        · subst hj
          have : ∀ i ∈ ({j}ᶜ : Finset ι), dist (x i) (x j) = dist y z := by
            intro i hi
            rw [Finset.mem_compl, Finset.mem_singleton] at hi
            simp [hx, hi, dist_comm]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
            Finset.compl_eq_univ_sdiff, hc]
          simp [hx]
        · have : ∀ i ∈ ({i₀}ᶜ : Finset ι), dist (x i) (x j) = 0 := by
            intro i hi
            rw [Finset.mem_compl, Finset.mem_singleton] at hi
            simp [hx, hi, hj]
          rw [Finset.sum_congr rfl this]
          simp [hx, hj]
      simp_rw [hinner]
      rw [Fintype.sum_eq_add_sum_compl i₀]
      simp only [↓reduceIte]
      have : ∀ j ∈ ({i₀}ᶜ : Finset ι),
          (if j = i₀ then ((Fintype.card ι : ℝ) - 1) * dist y z else dist y z) = dist y z := by
        intro j hj
        rw [Finset.mem_compl, Finset.mem_singleton] at hj
        simp [hj]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, Finset.compl_eq_univ_sdiff, hc]
      ring
    have h := happ x
    rw [expectENN_socialCost_randomDictatorship_eq_ofReal, hpair] at h
    have hle : ((β : ℝ≥0∞) * ⨅ w, socialCost x w) ≤ ENNReal.ofReal ((β : ℝ) * dist y z) := by
      calc ((β : ℝ≥0∞) * ⨅ w, socialCost x w) ≤ (β : ℝ≥0∞) * socialCost x z := by
            gcongr
            exact iInf_le _ z
        _ = ENNReal.ofReal ((β : ℝ) * dist y z) := by
            rw [socialCost_eq_ofReal, hz, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
              ENNReal.ofReal_coe_nnreal]
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h.trans hle)
    have hβ' : (β : ℝ) < 2 - 2 / (Fintype.card ι : ℝ) := by
      rw [← coe_two_sub_two_div_card]
      exact_mod_cast hβ
    have : (Fintype.card ι : ℝ)⁻¹ * (2 * ((Fintype.card ι : ℝ) - 1) * dist y z) =
        (2 - 2 / (Fintype.card ι : ℝ)) * dist y z := by
      field_simp
    rw [this] at h2
    exact absurd (le_of_mul_le_mul_right h2 hyz) (not_le.2 hβ')
  · -- Weak group strategyproofness fails at the star.
    intro c u hc hu h
    obtain ⟨i, -, hle⟩ := h u (fun _ => c) Finset.univ Finset.univ_nonempty (by simp)
    rw [agentCost_randomDictatorship, agentCost_randomDictatorship] at hle
    have h4 : ∑ j, edist (u i) (u j) = 4 := by
      have h01 := hu 0 1 (by decide)
      have h02 := hu 0 2 (by decide)
      have h12 := hu 1 2 (by decide)
      simp only [edist_dist, Fin.sum_univ_three]
      fin_cases i <;>
        simp [dist_comm (u 1) (u 0), dist_comm (u 2) (u 0), dist_comm (u 2) (u 1), h01, h02,
          h12] <;> norm_num
    have h3 : ∑ j : Fin 3, edist (u i) c = 3 := by
      simp only [edist_dist, dist_comm (u i) c, hc, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [h4, h3, ENNReal.mul_le_mul_iff_right (by simp) (by simp)] at hle
    norm_num at hle

end MathlibExt.GameTheory.MetricFacilityLocation
