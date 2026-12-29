/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Concentration.McDiarmidOnGoodSet
import MathlibExt.Probability.Concentration.McDiarmidPi

/-!
# Tests for bounded differences on a good set

* `one_coordinate`: for one coordinate the bound reads
  `P(h ≥ m + ε) ≤ p + exp (-2 (ε - p c)² / c²)` when `h` varies by at most `c` on `S`.
* `whole_space`: for `G` the whole space, the upper tail of the bounded-differences inequality
  around the mean, on countable factors.
* `full_measure`: when `G` has probability `1`, the upper and lower tails around the conditional
  mean are at most `B = exp (-2 ε² / ∑ c_i²)` and the two-sided tail at most `2 B`.
* `constant_on_good_set`: with all weights `0` (`f` constant on `G`) the tail above the
  conditional mean by `ε > 0` is at most the probability outside `G`.
* `huge_outside`: one fair coin, `f = 0` on `G = {heads}` and `f = 10^6` outside: the conditional
  mean is `0` and the mean is `500000`.
* `fair_coins_example`: in the example of `single_changes_not_enough` with two fair coins, every
  single change inside `G` is bounded by `1`, yet the condition on pairs fails for the weights
  `(1, 1)`, since `tail_bounds` would give `3/4 ≤ 1/2 + exp (-2401)`.
* `rare_values_example`: `rare_large_values` with `p > 0`: two fair coins, `X₀ ∈ {1, 5}`, `X₁ = 0`,
  `b = 1`, `ε = 2`: `p = m = 1/2`, the tail is `1/2` and the bound `1/2 + exp (-1)`.

Every hypothesis of the statements is proved.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ProbabilityTheory
open MathlibExt.Probability.Concentration.McDiarmidOnGoodSet

namespace MathlibExtTest.Probability.Concentration.McDiarmidOnGoodSet

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)]
  [∀ i, MeasurableSingletonClass (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- **For independent coordinates with countably many values and a function $f$ whose change is at
most $c_i \ge 0$ when only the coordinate $i$ changes, $P(f - \mathbb E f \ge \varepsilon) \le
\exp(-2\varepsilon^2/\sum_i c_i^2)$ for every $\varepsilon \ge 0$, with $x/0 = 0$.** -/
theorem whole_space {f : (∀ i, Ω i) → ℝ} {c : Fin n → ℝ≥0}
    (hfc : ∀ x i y, |f (Function.update x i y) - f x| ≤ c i) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      exp (-2 * ε ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  have hpairs := pairs_of_single_changes (f := f) (G := Set.univ) (c := c)
    (fun x _ y _ hxy => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
      exact ⟨i, hi, Set.mem_univ _⟩)
    (fun x _ i a _ => hfc x i a)
  have hG : 0 < (Measure.pi μ).real Set.univ := by simp
  have hε' : (Measure.pi μ).real Set.univᶜ * ∑ i, (c i : ℝ) ≤ ε := by simp [hε]
  obtain ⟨h, -, -⟩ := tail_bounds (μ := μ) hG hpairs hε'
  simp only [Set.compl_univ, measureReal_empty, zero_add, zero_mul, sub_zero, cond_univ] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro hx <;> linarith

/-- **For independent coordinates with countably many values, a set $G$ of probability $1$ and a
function $f$ with $|f(x) - f(y)| \le \sum_{i : x_i \ne y_i} c_i$ for all $x, y \in G$, where
$c_i \ge 0$, and the conditional mean $m = \mathbb E[f \mid G]$, every $\varepsilon \ge 0$ gives
$P(f \ge m + \varepsilon) \le B$, $P(f \le m - \varepsilon) \le B$ and
$P(|f - m| \ge \varepsilon) \le 2B$ with $B = \exp(-2\varepsilon^2/\sum_i c_i^2)$ and
$x/0 = 0$.** -/
theorem full_measure {f : (∀ i, Ω i) → ℝ} {G : Set (∀ i, Ω i)} {c : Fin n → ℝ≥0}
    (hG : (Measure.pi μ).real G = 1)
    (hf : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ weightedHamming c x y) {ε : ℝ} (hε : 0 ≤ ε) :
    let m := ∫ y, f y ∂(Measure.pi μ)[|G]
    let B := exp (-2 * ε ^ 2 / ∑ i, (c i : ℝ) ^ 2)
    (Measure.pi μ).real {x | m + ε ≤ f x} ≤ B ∧ (Measure.pi μ).real {x | f x ≤ m - ε} ≤ B ∧
      (Measure.pi μ).real {x | ε ≤ |f x - m|} ≤ 2 * B := by
  intro m B
  have hGc : (Measure.pi μ).real Gᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (Set.to_countable G).measurableSet, hG, sub_self]
  have hε' : (Measure.pi μ).real Gᶜ * ∑ i, (c i : ℝ) ≤ ε := by rw [hGc, zero_mul]; exact hε
  obtain ⟨h1, h2, h3⟩ := tail_bounds (μ := μ) (by rw [hG]; exact one_pos) hf hε'
  simp only [hGc, zero_add, zero_mul, sub_zero] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **For one coordinate with countably many values and law $\nu$, a set $S$ of positive
probability and a function $h$ with $|h(a) - h(a')| \le c$ for $a, a' \in S$, where $c \ge 0$, the
value $h$ of the coordinate satisfies $P(h \ge m + \varepsilon) \le p + \exp(-2(\varepsilon -
pc)^2/c^2)$ for every $\varepsilon \ge pc$, where $p$ is the probability of leaving $S$ and $m$
the conditional mean of $h$ given $S$, with $x/0 = 0$.** -/
theorem one_coordinate {Ω₀ : Type*} [MeasurableSpace Ω₀] [Countable Ω₀]
    [MeasurableSingletonClass Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν] (h : Ω₀ → ℝ)
    (S : Set Ω₀) {c : ℝ≥0}
    (hS : 0 < (Measure.pi fun _ : Fin 1 => ν).real {x | x 0 ∈ S})
    (hh : ∀ a ∈ S, ∀ a' ∈ S, |h a - h a'| ≤ c) {ε : ℝ}
    (hε : (Measure.pi fun _ : Fin 1 => ν).real {x | x 0 ∈ S}ᶜ * c ≤ ε) :
    let P := Measure.pi fun _ : Fin 1 => ν
    let G := {x : Fin 1 → Ω₀ | x 0 ∈ S}
    P.real {x | ∫ y, h (y 0) ∂P[|G] + ε ≤ h (x 0)} ≤
      P.real Gᶜ + exp (-2 * (ε - P.real Gᶜ * c) ^ 2 / c ^ 2) := by
  intro P G
  have hf : ∀ x ∈ G, ∀ y ∈ G, |h (x 0) - h (y 0)| ≤ weightedHamming (fun _ => c) x y :=
    fun x hx y hy => by
      simp only [weightedHamming, Fin.sum_univ_one]
      by_cases hxy : x 0 ≠ y 0
      · rw [Set.indicator_of_mem (show (0 : Fin 1) ∈ {j | x j ≠ y j} from hxy)]
        exact hh _ hx _ hy
      · rw [Set.indicator_of_notMem (show (0 : Fin 1) ∉ {j | x j ≠ y j} from hxy)]
        push Not at hxy
        rw [hxy, sub_self, abs_zero]
  have hε' : P.real Gᶜ * ∑ i : Fin 1, ((fun _ => c) i : ℝ) ≤ ε := by
    simpa only [Fin.sum_univ_one] using hε
  obtain ⟨ht, -, -⟩ := tail_bounds (μ := fun _ : Fin 1 => ν) (f := fun x => h (x 0)) hS hf hε'
  simpa only [Fin.sum_univ_one] using ht

-- Under the conditional law given `G`, almost every point is in `G`.
private theorem ae_cond_mem {α : Type*} [MeasurableSpace α] {P : Measure α} {G : Set α}
    (hG : MeasurableSet G) : ∀ᵐ x ∂P[|G], x ∈ G := by
  rw [ae_iff]
  have e : {x | ¬x ∈ G} = Gᶜ := rfl
  rw [e, cond_apply hG, Set.inter_compl_self, measure_empty, mul_zero]

/-- **For independent coordinates with countably many values, a set $G$ of positive probability and
a function $f$ that is constant on $G$, the probability that $f$ exceeds its conditional mean
given $G$ by $\varepsilon > 0$ is at most the probability of the complement of $G$.** -/
theorem constant_on_good_set {f : (∀ i, Ω i) → ℝ} {G : Set (∀ i, Ω i)}
    (hG : 0 < (Measure.pi μ).real G)
    (hf : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ weightedHamming (fun _ => 0) x y) {ε : ℝ}
    (hε : 0 < ε) :
    (Measure.pi μ).real {x | ∫ y, f y ∂(Measure.pi μ)[|G] + ε ≤ f x} ≤
      (Measure.pi μ).real Gᶜ := by
  have hGm : MeasurableSet G := (Set.to_countable G).measurableSet
  have hG0 : Measure.pi μ G ≠ 0 := fun h => by simp [Measure.real, h] at hG
  have : IsProbabilityMeasure (Measure.pi μ)[|G] := cond_isProbabilityMeasure hG0
  obtain ⟨y₀, hy₀⟩ : G.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hG0 (by rw [h,
    measure_empty])
  have hconst : ∀ x ∈ G, f x = f y₀ := fun x hx => by
    have h := hf x hx y₀ hy₀
    simp only [weightedHamming, NNReal.coe_zero] at h
    simp only [Set.indicator_zero, sum_const_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have hm : ∫ y, f y ∂(Measure.pi μ)[|G] = f y₀ := by
    rw [integral_congr_ae ((ae_cond_mem hGm).mono fun x hx => hconst x hx), integral_const,
      probReal_univ, one_smul]
  rw [hm]
  refine measureReal_mono fun x hx => ?_
  intro hxG
  simp only [Set.mem_ofPred_eq, hconst x hxG] at hx
  linarith

/-- **For one fair coin, the good set $G = \{\text{heads}\}$ and $f = 0$ on $G$ and $10^6$
outside, $f$ is constant on $G$, its conditional mean given $G$ is $0$ and its mean is
$500000$.** -/
theorem huge_outside (ν : Measure Bool) [IsProbabilityMeasure ν] (hν : ν {true} = ν {false}) :
    let G : Set (Fin 1 → Bool) := {x | x 0 = false}
    let f : (Fin 1 → Bool) → ℝ := fun x => if x 0 then 1000000 else 0
    let P := Measure.pi fun _ : Fin 1 => ν
    (∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ weightedHamming (fun _ => 0) x y) ∧
      ∫ y, f y ∂P[|G] = 0 ∧ ∫ y, f y ∂P = 500000 := by
  intro G f P
  have hsum : ν {true} + ν {false} = 1 := by
    rw [← measure_union (by simp) (measurableSet_singleton false)]
    have e : ({true} ∪ {false} : Set Bool) = Set.univ := by
      ext b
      cases b <;> simp
    rw [e, measure_univ]
  have hhalf : ∀ b : Bool, ν {b} = 2⁻¹ := by
    have h : ν {true} = 2⁻¹ := by
      rw [← hν, ← two_mul] at hsum
      exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)
    intro b
    cases b
    · rw [← hν, h]
    · exact h
  have hpt : ∀ x : Fin 1 → Bool, P.real {x} = 1 / 2 := fun x => by
    rw [measureReal_def, Measure.pi_singleton, Fin.prod_univ_one, hhalf, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  have hsum2 : ∀ F : (Fin 1 → Bool) → ℝ, ∑ x, F x = F (fun _ => true) + F (fun _ => false) :=
    fun F => by
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
      rfl
  have hG : P.real G = 1 / 2 := by
    rw [← integral_indicator_one (Set.to_countable G).measurableSet,
      integral_fintype Integrable.of_finite, hsum2]
    simp [G, hpt, Set.indicator]
  refine ⟨fun x hx y hy => ?_, ?_, ?_⟩
  · simp only [G, Set.mem_ofPred_eq] at hx hy
    simp [f, hx, hy, weightedHamming]
  · rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, hG, (integral_indicator (Set.to_countable G).measurableSet).symm,
      integral_fintype Integrable.of_finite, hsum2]
    simp [G, f, hpt, Set.indicator]
  · rw [integral_fintype Integrable.of_finite, hsum2]
    simp [f, hpt]
    norm_num

/-- **The fair coin is the measure on the Booleans with mass $1/2$ at each value.** -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

-- The fair coin gives mass `1/2` to each side.
private theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin]

/-- **The fair coin is a probability measure.** -/
instance isProbabilityMeasure_coin : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

-- Each point of `{0, 1}²` has probability `1/4` under two fair coins.
private theorem coins_point (x : Fin 2 → Bool) :
    (Measure.pi fun _ : Fin 2 => coin).real {x} = 1 / 4 := by
  rw [measureReal_def, Measure.pi_singleton, Fin.prod_univ_two, coin_singleton, coin_singleton,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

-- A sum over `{0, 1}²` has four terms.
private theorem sum_four (F : (Fin 2 → Bool) → ℝ) :
    ∑ x, F x = F ![true, true] + F ![true, false] + (F ![false, true] + F ![false, false]) := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  rfl

-- The probability of a set of `{0, 1}²` under two fair coins counts its points.
private theorem coins_real (S : Set (Fin 2 → Bool)) :
    (Measure.pi fun _ : Fin 2 => coin).real S = ∑ x, S.indicator (fun _ => (1 : ℝ) / 4) x := by
  rw [← integral_indicator_one S.to_countable.measurableSet, integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun x _ => ?_
  rw [coins_point, smul_eq_mul]
  by_cases hx : x ∈ S <;> simp [hx]

/-- **For two independent fair coins, the set $G = \{(0, 0), (1, 1)\}$ and $f = 0$ at $(0, 0)$ and
$f = 100$ at the other three points, every change of one coordinate inside $G$ moves $f$ by at most
$1$, $P(G^c) = 1/2$, $m = \mathbb E[f \mid G] = 50$ and $P(f \ge m + 50) = 3/4$, and
$|f(x) - f(y)| \le \sum_{i : x_i \ne y_i} 1$ fails for some $x, y \in G$.** -/
theorem fair_coins_example :
    let G : Set (Fin 2 → Bool) := {x | x 0 = x 1}
    let f : (Fin 2 → Bool) → ℝ := fun x => if x 0 = false ∧ x 1 = false then 0 else 100
    let c : Fin 2 → ℝ≥0 := fun _ => 1
    let P := Measure.pi fun _ : Fin 2 => coin
    (∀ x ∈ G, ∀ k a, Function.update x k a ∈ G → |f (Function.update x k a) - f x| ≤ c k) ∧
      P.real Gᶜ = 1 / 2 ∧ ∫ y, f y ∂P[|G] = 50 ∧
      P.real {x | ∫ y, f y ∂P[|G] + 50 ≤ f x} = 3 / 4 ∧
      ¬ ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ weightedHamming c x y := by
  intro G f c P
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    single_changes_not_enough coin (by rw [coin_singleton, coin_singleton])
  refine ⟨fun x hx k a ha => ?_, h2, h3, h4, fun hpair => ?_⟩
  · rw [h1 x hx k a ha, sub_self, abs_zero]
    exact (c k).2
  · have hGc : P.real Gᶜ = 1 / 2 := h2
    have hG : 0 < P.real G := by
      have := probReal_compl_eq_one_sub (μ := P) (Set.to_countable G).measurableSet
      linarith
    have hε : P.real Gᶜ * ∑ k, (c k : ℝ) ≤ 50 := by
      rw [hGc]
      simp [c]
    obtain ⟨ht, -, -⟩ := tail_bounds (μ := fun _ : Fin 2 => coin) hG hpair hε
    exact absurd (h4.symm.le.trans ht) (not_le.2 h5)

/-- **For two independent fair coins, $X_0$ equal to $5$ or $1$ according to the first coin,
$X_1 = 0$, $b = 1$ and $\varepsilon = 2$, the set $G = \{|X_0| \le 1, |X_1| \le 1\}$ has
$p = P(G^c) = 1/2$, the conditional mean of $\bar X = (X_0 + X_1)/2$ given $G$ is $m = 1/2$,
$P(\bar X \ge m + 2) = 1/2$, and this is at most $p + e^{-1}$.** -/
theorem rare_values_example :
    let X : ∀ _ : Fin 2, Bool → ℝ := fun k a => if k = 0 then (if a then 5 else 1) else 0
    let P := Measure.pi fun _ : Fin 2 => coin
    let G := {x : Fin 2 → Bool | ∀ k, |X k (x k)| ≤ 1}
    let m := ∫ x, (∑ k, X k (x k)) / 2 ∂P[|G]
    P.real Gᶜ = 1 / 2 ∧ m = 1 / 2 ∧ P.real {x | m + 2 ≤ (∑ k, X k (x k)) / 2} = 1 / 2 ∧
      P.real {x | m + 2 ≤ (∑ k, X k (x k)) / 2} ≤ P.real Gᶜ + exp (-1) := by
  intro X P G m
  have hGeq : G = {x | x 0 = false} := by
    ext x
    simp only [G, X, Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.isValue, ite_true]
    cases x 0 <;> norm_num
  have hGc : P.real Gᶜ = 1 / 2 := by
    rw [coins_real, sum_four, hGeq]
    simp [Set.indicator]
    norm_num
  have hG : P.real G = 1 / 2 := by
    rw [coins_real, sum_four, hGeq]
    simp [Set.indicator]
    norm_num
  have hm : m = 1 / 2 := by
    change ∫ x, (∑ k, X k (x k)) / 2 ∂P[|G] = _
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, hG, (integral_indicator (Set.to_countable G).measurableSet).symm,
      integral_fintype Integrable.of_finite, sum_four, hGeq]
    simp [P, X, coins_point, Set.indicator]
    norm_num
  have htail : P.real {x | m + 2 ≤ (∑ k, X k (x k)) / 2} = 1 / 2 := by
    rw [hm, coins_real, sum_four]
    simp [X, Set.indicator]
    norm_num
  refine ⟨hGc, hm, htail, ?_⟩
  obtain ⟨h1, -, -⟩ := rare_large_values (μ := fun _ : Fin 2 => coin) (n := 2) (by norm_num) X
    one_pos (by rw [hG]; norm_num) (ε := 2) (by rw [hGc]; norm_num)
  have e : (-((2 : ℕ) * (2 - 2 * 1 * P.real Gᶜ) ^ 2) / (2 * 1 ^ 2) : ℝ) = -1 := by
    rw [hGc]
    norm_num
  simp only [Nat.cast_ofNat] at h1 e
  rw [e] at h1
  exact h1

end MathlibExtTest.Probability.Concentration.McDiarmidOnGoodSet
