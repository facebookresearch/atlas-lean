/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.BinaryRewardTilt
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.Probability.Distributions.BinomialEventCount
import MathlibExt.Probability.HoeffdingBounded
import MathlibExt.Probability.FiniteProbability

/-!
# Green-list watermark of a language model

At one position, fix a next-token law on a finite vocabulary of $n$ tokens and draw a green set $G$
uniformly among the sets of $m$ tokens, $0 \le m \le n$. The watermark multiplies the probabilities
on $G$ by $e^\delta$ and normalizes. For a fixed unmarked text the detector counts green tokens
using fresh independent such sets, one per position. How often is a watermarked token green, and how
often is a token of a text written without the watermark green?

Let $V$ be a finite vocabulary of $n$ tokens, $p$ the next-token law of the model, $\delta$ a real
number, $0 \le m \le n$ and $\gamma = m/n$. For a set $G$ of tokens, $p(G)$ is its mass and the
watermarked law $q_G$ is proportional to $p(y)\, e^{\delta [y \in G]}$, where $[y \in G]$ is $1$
for a green token and $0$ otherwise.

* `watermark`, `watermark_apply`: for every real $\delta$, $q_G$ is the exponential tilt of $p$ by
  the reward $[y \in G]$, and a token is green with probability
  $p(G) e^\delta / (p(G) e^\delta + 1 - p(G))$; for $\delta = 0$, $q_G = p$.
* `mean_green_bounds`: for $\delta \ge 0$, $0 \le m \le n$ and a green set drawn uniformly among
  the sets of $m$ tokens, the mean green probability $g$ of the watermarked token satisfies
  $\gamma \le g \le \gamma e^\delta / (1 - \gamma + \gamma e^\delta)$.
* `mean_green_eq_iff`: for $\delta > 0$ and $0 < m < n$, $g = \gamma$ exactly when the next token
  is certain, and $g = \gamma e^\delta / (1 - \gamma + \gamma e^\delta)$ exactly when $p$ is
  uniform.
* `mean_green_of_unmarked`: for $0 \le m \le n$ and one green set drawn uniformly among the sets of
  $m$ tokens, a token of any law that does not depend on the green set is green with probability
  $\gamma$.
* `green_count_of_unmarked`: for $0 \le m \le n$, a fixed text of $T$ tokens and a green set for
  each of its tokens, drawn independently and uniformly among the sets of $m$ tokens, the number $N$
  of green tokens has the binomial law with parameters $T$ and $\gamma$, and $N \ge \gamma T + c$
  has probability at most $e^{-2c^2/T}$ for every $c \ge 0$ when $T > 0$, with bound $1$ at $T = 0$.

**Reading.** For $\delta > 0$ and $0 < m < n$, a watermarked token is green on average more often
than a token of an unmarked text, whose share is $\gamma$, unless the model is certain of its next
token. For these $\delta$ and $m$ the mean share is at most
$\gamma e^\delta / (1 - \gamma + \gamma e^\delta)$, reached exactly when the next-token law is
uniform: for $\gamma = 1/4$ and $\delta = \ln 3$ it is $1/2$. A fixed text of $T$ tokens, with a
green set for each token drawn independently and uniformly among the sets of $m$ tokens, has at
least $\gamma T + c$ green tokens with probability at most $e^{-2c^2/T}$, for every $c \ge 0$.
The statements concern one next-token law, or a fixed text; green sets that depend on the earlier
tokens are outside them.

## References

* J. Kirchenbauer, J. Geiping, Y. Wen, J. Katz, I. Miers and T. Goldstein, *A Watermark for Large
  Language Models*, ICML 2023.
* W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of the
  American Statistical Association 58 (1963).
* F. Bach, *Learning Theory from First Principles*, MIT Press (2024).
-/

@[expose] public section

namespace Cslib.MachineLearning.GreenListWatermark

open Finset MeasureTheory ProbabilityTheory InformationTheory KLRegularizedReward
open scoped BigOperators ENNReal

variable {V : Type*} [Fintype V]

/-- **Watermarked next-token law of a green-list watermark.** Let $V$ be a finite set of tokens, $p$
a probability law on $V$, the next-token law of a model, $\delta$ a real number and $G \subseteq V$
a set of green tokens. The watermarked law $q_G$ is the law on $V$ proportional to
$p(y)\, e^{\delta [y \in G]}$, where $[y \in G]$ is $1$ for $y \in G$ and $0$ otherwise. Zero
probabilities stay zero; on the positive-probability tokens this raises logarithmic scores on $G$ by
$\delta$. It is the exponential tilt of $p$ by the reward $[y \in G]$ with exponent multiplier
$\delta$. For $\delta > 0$ it is the KL-regularized optimum with penalty coefficient $1/\delta$; at
$\delta = 0$ it is $p$.

Source: the soft watermark of J. Kirchenbauer, J. Geiping, Y. Wen, J. Katz, I. Miers and
T. Goldstein, *A Watermark for Large Language Models*, ICML 2023; written here as an exponential
tilt. -/
noncomputable def watermark (p : PMF V) (δ : ℝ) (G : Finset V) : PMF V :=
  optimalPolicy (fun z : Finset V × V => (z.1 : Set V).indicator 1 z.2) (fun _ => p) δ⁻¹ G

omit [Fintype V] in
-- The reward of a green token takes the values `0` and `1`.
private theorem indicator_cases (z : Finset V × V) :
    (z.1 : Set V).indicator 1 z.2 = (0 : ℝ) ∨ (z.1 : Set V).indicator 1 z.2 = (1 : ℝ) := by
  by_cases h : z.2 ∈ (z.1 : Set V)
  · exact Or.inr (by simp [Set.indicator_of_mem h])
  · exact Or.inl (Set.indicator_of_notMem h _)

omit [Fintype V] in
-- The tokens of reward `1` are the green tokens.
private theorem setOf_indicator_eq_one (G : Finset V) :
    {y | ((G, y).1 : Set V).indicator (1 : V → ℝ) (G, y).2 = 1} = (G : Set V) := by
  ext y
  by_cases h : y ∈ (G : Set V)
  · simp [h]
  · simp [h]

/-- **Token and green-set probabilities after applying a green-list watermark of any real bias to a
fixed next-token law.** Let $V$ be a finite set of tokens, $p$ a probability law on $V$, $\delta$ a
real number, $G \subseteq V$ a set of green tokens of mass $p(G)$, and $q_G$ the law on $V$
proportional to $p(y)\, e^{\delta [y \in G]}$, where $[y \in G]$ is $1$ for $y \in G$ and $0$
otherwise. Then

1. $q_G(y) = p(y)\, e^{\delta [y \in G]} / (1 - p(G) + p(G)\, e^{\delta})$ for every token $y$;
2. $q_G(G) = p(G)\, e^{\delta} / (p(G)\, e^{\delta} + 1 - p(G))$.

Source: the watermark of J. Kirchenbauer, J. Geiping, Y. Wen, J. Katz, I. Miers and T. Goldstein,
*A Watermark for Large Language Models*, ICML 2023; the formulas are written here from the
exponential tilt. -/
theorem watermark_apply (p : PMF V) (δ : ℝ) (G : Finset V) :
    (∀ y, (watermark p δ G y).toReal = (p y).toReal * Real.exp (δ * (G : Set V).indicator 1 y) /
      (1 - (p.toOuterMeasure G).toReal + (p.toOuterMeasure G).toReal * Real.exp δ)) ∧
    ((watermark p δ G).toOuterMeasure G).toReal =
      (p.toOuterMeasure G).toReal * Real.exp δ /
        ((p.toOuterMeasure G).toReal * Real.exp δ + 1 - (p.toOuterMeasure G).toReal) := by
  refine ⟨fun y => ?_, ?_⟩
  · have h := VerifiableRewards.optimalPolicy_toReal_of_binary indicator_cases (fun _ => p) δ⁻¹
      G y
    rw [setOf_indicator_eq_one] at h
    rw [watermark, h, one_div, inv_inv, div_inv_eq_mul, mul_comm _ δ]
  · have h := VerifiableRewards.success_optimalPolicy indicator_cases (fun _ => p) δ⁻¹ G
    rw [setOf_indicator_eq_one] at h
    rw [watermark, h, one_div, inv_inv]

/-! ### The tilt of a mass -/

-- The denominator `x a + 1 - x` is at least `1` for `a ≥ 1` and `x ≥ 0`.
private theorem one_le_denom {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) : 1 ≤ x * a + 1 - x := by
  nlinarith

-- The gap of the lower bound: `x a / (x a + 1 - x) - x = x (1 - x) (a - 1) / (x a + 1 - x)`.
private theorem tilt_sub {a x : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) :
    x * a / (x * a + 1 - x) - x = x * (1 - x) * (a - 1) / (x * a + 1 - x) := by
  have hD : x * a + 1 - x ≠ 0 := by linarith [one_le_denom ha hx]
  field_simp
  ring

-- The gap of the tangent line at `c` of the concave map `x ↦ x a / (x a + 1 - x)`.
private theorem tangent_gap {a x c : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    c * a / (c * a + 1 - c) + a * (x - c) / (c * a + 1 - c) ^ 2 - x * a / (x * a + 1 - x) =
      a * (a - 1) * (x - c) ^ 2 / ((c * a + 1 - c) ^ 2 * (x * a + 1 - x)) := by
  have hDx : x * a + 1 - x ≠ 0 := by linarith [one_le_denom ha hx]
  have hDc : c * a + 1 - c ≠ 0 := by linarith [one_le_denom ha hc]
  rw [div_add_div _ _ hDc (pow_ne_zero 2 hDc),
    div_sub_div _ _ (mul_ne_zero hDc (pow_ne_zero 2 hDc)) hDx,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hDc (pow_ne_zero 2 hDc)) hDx)
      (mul_ne_zero (pow_ne_zero 2 hDc) hDx)]
  ring

-- Both gaps are nonnegative on `[0, 1]`.
private theorem gaps_nonneg {a x c : ℝ} (ha : 1 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hc : 0 ≤ c) :
    x ≤ x * a / (x * a + 1 - x) ∧
      x * a / (x * a + 1 - x) ≤ c * a / (c * a + 1 - c) + a * (x - c) / (c * a + 1 - c) ^ 2 := by
  have hDx := one_le_denom ha hx0
  have hDc := one_le_denom ha hc
  constructor
  · have h := tilt_sub ha hx0
    have : 0 ≤ x * (1 - x) * (a - 1) / (x * a + 1 - x) :=
      div_nonneg (mul_nonneg (mul_nonneg hx0 (by linarith)) (by linarith)) (by linarith)
    linarith
  · have h := tangent_gap ha hx0 hc (x := x)
    have : 0 ≤ a * (a - 1) * (x - c) ^ 2 / ((c * a + 1 - c) ^ 2 * (x * a + 1 - x)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (by linarith))
    linarith

/-! ### Counting the green sets -/

omit [Fintype V] in
-- The mass of a set of tokens is the sum of the masses of its tokens.
private theorem mass_eq_sum (q : PMF V) (G : Finset V) :
    (q.toOuterMeasure G).toReal = ∑ y ∈ G, (q y).toReal := by
  rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum fun y _ => q.apply_ne_top y]

omit [Fintype V] in
-- The mass of a set of tokens lies in `[0, 1]`.
private theorem mass_mem_Icc [Finite V] (q : PMF V) (G : Finset V) :
    0 ≤ (q.toOuterMeasure G).toReal ∧ (q.toOuterMeasure G).toReal ≤ 1 := by
  have := Fintype.ofFinite V
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [mass_eq_sum, ← MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one q]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ENNReal.toReal_nonneg

-- The number of the `m`-subsets that contain a given token, for `m ≥ 1`.
private theorem card_filter_mem [DecidableEq V] (y : V) {m : ℕ} (hm : 0 < m) :
    #{G ∈ powersetCard m (univ : Finset V) | y ∈ G} = (Fintype.card V - 1).choose (m - 1) := by
  have h := card_filter_powersetCard_subset {y} (univ : Finset V) m (subset_univ _)
    (by simp only [card_singleton]; omega)
  simpa [singleton_subset_iff] using h

-- The share of the `m`-subsets that contain a given token is `m / n`.
private theorem share_mem [DecidableEq V] (y : V) {m : ℕ} (hm : m ≤ Fintype.card V) :
    (#{G ∈ powersetCard m (univ : Finset V) | y ∈ G} : ℝ) /
        #(powersetCard m (univ : Finset V)) = m / Fintype.card V := by
  rw [card_powersetCard, card_univ]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h : ({G ∈ powersetCard 0 (univ : Finset V) | y ∈ G} : Finset (Finset V)) = ∅ := by
      ext G
      simp only [mem_filter, mem_powersetCard, card_eq_zero, notMem_empty, iff_false, not_and]
      rintro ⟨-, rfl⟩
      simp
    rw [h]
    simp
  · rw [card_filter_mem y hm0]
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨Fintype.card V - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, Nat.add_sub_cancel]
    have h := Nat.add_one_mul_choose_eq n k
    have hc : ((n + 1).choose (k + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [div_eq_div_iff hc (by positivity)]
    exact_mod_cast (by rw [mul_comm, h]; ring :
      n.choose k * (n + 1) = (k + 1) * (n + 1).choose (k + 1))

-- The mean mass of a green set drawn uniformly among the `m`-subsets is `m / n`.
private theorem mean_mass (q : PMF V) {m : ℕ} (hm : m ≤ Fintype.card V) :
    𝔼 G ∈ powersetCard m (univ : Finset V), (q.toOuterMeasure G).toReal =
      m / Fintype.card V := by
  classical
  rw [expect_eq_sum_div_card]
  simp_rw [mass_eq_sum]
  have h : ∑ G ∈ powersetCard m (univ : Finset V), ∑ y ∈ G, (q y).toReal =
      ∑ y, (q y).toReal * #{G ∈ powersetCard m (univ : Finset V) | y ∈ G} := by
    calc ∑ G ∈ powersetCard m (univ : Finset V), ∑ y ∈ G, (q y).toReal
        = ∑ G ∈ powersetCard m (univ : Finset V), ∑ y, if y ∈ G then (q y).toReal else 0 := by
          refine sum_congr rfl fun G _ => ?_
          rw [sum_ite_mem, univ_inter]
      _ = ∑ y, ∑ G ∈ powersetCard m (univ : Finset V), if y ∈ G then (q y).toReal else 0 :=
          sum_comm
      _ = ∑ y, (q y).toReal * #{G ∈ powersetCard m (univ : Finset V) | y ∈ G} := by
          refine sum_congr rfl fun y _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h, sum_div]
  calc ∑ y, (q y).toReal * (#{G ∈ powersetCard m (univ : Finset V) | y ∈ G} : ℝ) /
        #(powersetCard m (univ : Finset V))
      = ∑ y, (q y).toReal * (m / Fintype.card V) :=
        sum_congr rfl fun y _ => by rw [mul_div_assoc, share_mem y hm]
    _ = m / Fintype.card V := by
        rw [← sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]

-- Two tokens are separated by some `m`-subset when `0 < m < n`.
private theorem exists_mem_notMem {i j : V} (hij : i ≠ j) {m : ℕ} (hm0 : 0 < m)
    (hmn : m < Fintype.card V) : ∃ G ∈ powersetCard m (univ : Finset V), i ∈ G ∧ j ∉ G := by
  classical
  have hj : j ∈ (univ : Finset V).erase i := mem_erase.2 ⟨hij.symm, mem_univ _⟩
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (s := ((univ : Finset V).erase i).erase j)
    (n := m - 1) (by rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ _), card_univ]; omega)
  have hit : i ∉ t := fun h => by simpa using hts h
  have hjt : j ∉ t := fun h => by simpa using hts h
  refine ⟨insert i t, ?_, mem_insert_self _ _, ?_⟩
  · rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_insert_of_notMem hit, htc]; omega⟩
  · simp [hij.symm, hjt]

-- When `0 < m < n`, every `m`-subset has mass `0` or `1` exactly for a point mass.
private theorem mass_zero_or_one_iff (p : PMF V) {m : ℕ} (hm0 : 0 < m)
    (hmn : m < Fintype.card V) :
    (∀ G ∈ powersetCard m (univ : Finset V),
      (p.toOuterMeasure G).toReal = 0 ∨ (p.toOuterMeasure G).toReal = 1) ↔ ∃ y, p y = 1 := by
  classical
  have hsum := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p
  constructor
  · intro h
    obtain ⟨y₀, hy₀⟩ := p.support_nonempty
    have hpos : 0 < (p y₀).toReal :=
      ENNReal.toReal_pos ((p.mem_support_iff y₀).1 hy₀) (p.apply_ne_top y₀)
    have hzero : ∀ y, y ≠ y₀ → (p y).toReal = 0 := by
      intro y hy
      by_contra hne
      have hy0 : 0 < (p y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      obtain ⟨G, hG, hy₀G, hyG⟩ := exists_mem_notMem (Ne.symm hy) hm0 hmn
      have h1 : (p y₀).toReal ≤ (p.toOuterMeasure G).toReal := by
        rw [mass_eq_sum]
        exact single_le_sum (fun z _ => ENNReal.toReal_nonneg) hy₀G
      have h2 : (p.toOuterMeasure G).toReal + (p y).toReal ≤ 1 := by
        rw [mass_eq_sum, add_comm, ← sum_insert (f := fun z => (p z).toReal) hyG, ← hsum]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ENNReal.toReal_nonneg
      rcases h G hG with h0 | h0 <;> linarith
    refine ⟨y₀, ?_⟩
    rw [sum_eq_single y₀ (fun y _ hy => hzero y hy) (by simp)] at hsum
    exact (ENNReal.toReal_eq_one_iff _).1 hsum
  · rintro ⟨y₀, hy₀⟩ G _
    have hrest := add_sum_erase univ (fun y => (p y).toReal) (mem_univ y₀)
    rw [hsum, hy₀, ENNReal.toReal_one] at hrest
    have hzero : ∀ y, y ≠ y₀ → (p y).toReal = 0 := fun y hy =>
      (sum_eq_zero_iff_of_nonneg fun z _ => ENNReal.toReal_nonneg).1 (by linarith) y
        (mem_erase.2 ⟨hy, mem_univ _⟩)
    rw [mass_eq_sum]
    by_cases hG : y₀ ∈ G
    · right
      rw [sum_eq_single y₀ (fun y _ hy => hzero y hy) (fun h => absurd hG h), hy₀,
        ENNReal.toReal_one]
    · left
      exact sum_eq_zero fun y hy => hzero y fun h => hG (h ▸ hy)

-- When `0 < m < n`, every `m`-subset has mass `m / n` exactly for the uniform law.
private theorem mass_eq_share_iff (p : PMF V) {m : ℕ} (hm0 : 0 < m)
    (hmn : m < Fintype.card V) :
    (∀ G ∈ powersetCard m (univ : Finset V),
      (p.toOuterMeasure G).toReal = m / Fintype.card V) ↔
        ∀ y, p y = (Fintype.card V : ℝ≥0∞)⁻¹ := by
  classical
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  constructor
  · intro h
    have heq : ∀ i j, (p i).toReal = (p j).toReal := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      obtain ⟨G, hG, hiG, hjG⟩ := exists_mem_notMem hij hm0 hmn
      have hjG' : j ∉ G.erase i := fun h => hjG (mem_of_mem_erase h)
      have hG' : insert j (G.erase i) ∈ powersetCard m (univ : Finset V) := by
        rw [mem_powersetCard] at hG ⊢
        refine ⟨subset_univ _, ?_⟩
        rw [card_insert_of_notMem hjG', card_erase_of_mem hiG, hG.2]
        omega
      have h1 := h G hG
      have h2 := h _ hG'
      rw [mass_eq_sum, ← add_sum_erase _ _ hiG] at h1
      rw [mass_eq_sum, sum_insert hjG'] at h2
      linarith
    intro y
    have hsum := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p
    rw [sum_congr rfl fun z _ => heq z y, sum_const, card_univ, nsmul_eq_mul] at hsum
    have hy : (p y).toReal = (Fintype.card V : ℝ)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top y), hy, ENNReal.ofReal_inv_of_pos hn,
      ENNReal.ofReal_natCast]
  · intro h G hG
    rw [mass_eq_sum, sum_congr rfl fun y _ => by rw [h y], sum_const,
      (mem_powersetCard.1 hG).2, nsmul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv]

-- The mean green probability as a ratio of sums.
private theorem mean_green_eq_div (p : PMF V) (δ : ℝ) (m : ℕ) :
    𝔼 G ∈ powersetCard m (univ : Finset V), ((watermark p δ G).toOuterMeasure G).toReal =
      (∑ G ∈ powersetCard m (univ : Finset V),
        (p.toOuterMeasure G).toReal * Real.exp δ /
          ((p.toOuterMeasure G).toReal * Real.exp δ + 1 - (p.toOuterMeasure G).toReal)) /
            (#(powersetCard m (univ : Finset V)) : ℝ) := by
  rw [expect_eq_sum_div_card]
  exact congrArg (· / _) (sum_congr rfl fun G _ => (watermark_apply p δ G).2)

-- The mean of the tangent lines at `γ = m / n` is the tilt of `γ`.
private theorem mean_tangent (p : PMF V) (a : ℝ) {m : ℕ} (hm : m ≤ Fintype.card V) :
    (∑ G ∈ powersetCard m (univ : Finset V),
      ((m / Fintype.card V : ℝ) * a / ((m / Fintype.card V : ℝ) * a + 1 - m / Fintype.card V) +
        a * ((p.toOuterMeasure G).toReal - m / Fintype.card V) /
          ((m / Fintype.card V : ℝ) * a + 1 - m / Fintype.card V) ^ 2)) /
            (#(powersetCard m (univ : Finset V)) : ℝ) =
      (m / Fintype.card V : ℝ) * a / (1 - m / Fintype.card V + (m / Fintype.card V : ℝ) * a) := by
  have hN : (0 : ℝ) < #(powersetCard m (univ : Finset V)) := by
    rw [card_powersetCard, card_univ]
    exact_mod_cast Nat.choose_pos hm
  have hmean := mean_mass p hm
  rw [expect_eq_sum_div_card, div_eq_iff hN.ne'] at hmean
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← mul_sum, sum_sub_distrib, sum_const,
    nsmul_eq_mul, hmean]
  generalize (m : ℝ) / Fintype.card V = γ
  generalize ((#(powersetCard m (univ : Finset V)) : ℕ) : ℝ) = N at hN ⊢
  rw [show γ * N - N * γ = 0 by ring, mul_zero, zero_div, add_zero, mul_div_cancel_left₀ _ hN.ne']
  ring

/-- **For a fixed next-token law, bias $\delta \ge 0$ and a green set drawn uniformly among the sets
of $m$ of the $n$ tokens, $0 \le m \le n$, the mean green probability lies between $\gamma = m/n$
and $\gamma e^\delta / (1 - \gamma + \gamma e^\delta)$.** Let $V$ be a finite set of $n$ tokens, $p$
a probability law on $V$, $\delta \ge 0$, $m \le n$ a natural number and $\gamma = m/n$. For a set
$G \subseteq V$ let $q_G$ be the law on $V$ proportional to $p(y)\, e^{\delta [y \in G]}$, where
$[y \in G]$ is $1$ for $y \in G$ and $0$ otherwise, and let $g$ be the mean of $q_G(G)$ over the
$\binom{n}{m}$ sets $G$ of $m$ tokens. Then

$$\gamma \le g \le \frac{\gamma\, e^{\delta}}{1 - \gamma + \gamma\, e^{\delta}}.$$

Source: in substance, the lower bound follows from the bound of J. Kirchenbauer, J. Geiping, Y. Wen,
J. Katz, I. Miers and T. Goldstein, *A Watermark for Large Language Models*, ICML 2023, on the
expected number of green tokens in terms of a spike entropy of the next-token law. Derived here: the
upper bound, and the proofs. -/
theorem mean_green_bounds (p : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ}
    (hm : m ≤ Fintype.card V) :
    let γ : ℝ := m / Fintype.card V
    let g : ℝ := 𝔼 G ∈ powersetCard m univ, ((watermark p δ G).toOuterMeasure G).toReal
    γ ≤ g ∧ g ≤ γ * Real.exp δ / (1 - γ + γ * Real.exp δ) := by
  intro γ g
  have ha : 1 ≤ Real.exp δ := Real.one_le_exp hδ
  have hmean : (∑ G ∈ powersetCard m (univ : Finset V), (p.toOuterMeasure G).toReal) /
      (#(powersetCard m (univ : Finset V)) : ℝ) = γ := by
    rw [← expect_eq_sum_div_card]
    exact mean_mass p hm
  have hγ0 : 0 ≤ γ := by positivity
  have hg : g = _ := mean_green_eq_div p δ m
  rw [hg]
  constructor
  · rw [← hmean]
    gcongr with G
    exact (gaps_nonneg ha (mass_mem_Icc p G).1 (mass_mem_Icc p G).2 hγ0).1
  · rw [← mean_tangent p (Real.exp δ) hm]
    gcongr with G
    exact (gaps_nonneg ha (mass_mem_Icc p G).1 (mass_mem_Icc p G).2 hγ0).2

/-- **For a fixed next-token law, bias $\delta > 0$ and a uniform green set of $m$ of the $n$
tokens, $0 < m < n$, the mean green probability equals $\gamma = m/n$ exactly for a point mass and
equals $\gamma e^\delta / (1 - \gamma + \gamma e^\delta)$ exactly for the uniform law.** Let $V$ be
a finite set of $n$ tokens, $p$ a probability law on $V$, $\delta > 0$, $m$ a natural number with
$0 < m < n$ and $\gamma = m/n$. For a set $G \subseteq V$ let $q_G$ be the law on $V$ proportional
to $p(y)\, e^{\delta [y \in G]}$, where $[y \in G]$ is $1$ for $y \in G$ and $0$ otherwise, and let
$g$ be the mean of $q_G(G)$ over the $\binom{n}{m}$ sets $G$ of $m$ tokens. Then

1. $g = \gamma$ if and only if $p(y) = 1$ for some token $y$;
2. $g = \gamma e^\delta / (1 - \gamma + \gamma e^\delta)$ if and only if $p(y) = 1/n$ for every
   token $y$.

Source: derived here. -/
theorem mean_green_eq_iff (p : PMF V) {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm0 : 0 < m)
    (hmn : m < Fintype.card V) :
    let γ : ℝ := m / Fintype.card V
    let g : ℝ := 𝔼 G ∈ powersetCard m univ, ((watermark p δ G).toOuterMeasure G).toReal
    (g = γ ↔ ∃ y, p y = 1) ∧
      (g = γ * Real.exp δ / (1 - γ + γ * Real.exp δ) ↔ ∀ y, p y = (Fintype.card V : ℝ≥0∞)⁻¹) := by
  intro γ g
  have hγ : γ = m / Fintype.card V := rfl
  have ha : 1 < Real.exp δ := Real.one_lt_exp_iff.2 hδ
  have hN : (0 : ℝ) < #(powersetCard m (univ : Finset V)) := by
    rw [card_powersetCard, card_univ]
    exact_mod_cast Nat.choose_pos hmn.le
  have hmean : (∑ G ∈ powersetCard m (univ : Finset V), (p.toOuterMeasure G).toReal) /
      (#(powersetCard m (univ : Finset V)) : ℝ) = γ := by
    rw [← expect_eq_sum_div_card]
    exact mean_mass p hmn.le
  have hγ0 : (0 : ℝ) ≤ m / Fintype.card V := by positivity
  have hg : g = _ := mean_green_eq_div p δ m
  constructor
  · rw [hg, ← hmean, div_left_inj₀ hN.ne', eq_comm,
      sum_eq_sum_iff_of_le fun G _ =>
        (gaps_nonneg ha.le (mass_mem_Icc p G).1 (mass_mem_Icc p G).2 hγ0).1,
      ← mass_zero_or_one_iff p hm0 hmn]
    refine forall₂_congr fun G _ => ?_
    obtain ⟨hx0, -⟩ := mass_mem_Icc p G
    have h := tilt_sub ha.le hx0
    have hD := one_le_denom ha.le hx0
    have hexp : Real.exp δ ≠ 0 := (Real.exp_pos δ).ne'
    generalize (p.toOuterMeasure G).toReal = x at h hD hx0 ⊢
    constructor
    · intro hx
      have h0 : x * (1 - x) * (Real.exp δ - 1) / (x * Real.exp δ + 1 - x) = 0 := by linarith
      rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h0).resolve_right (by linarith)) with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (by linarith)
      · linarith
    · rintro (rfl | rfl)
      · simp
      · rw [one_mul, add_sub_cancel_right, div_self hexp]
  · rw [hg, hγ, ← mean_tangent p (Real.exp δ) hmn.le, div_left_inj₀ hN.ne',
      sum_eq_sum_iff_of_le fun G _ =>
        (gaps_nonneg ha.le (mass_mem_Icc p G).1 (mass_mem_Icc p G).2 hγ0).2,
      ← mass_eq_share_iff p hm0 hmn]
    refine forall₂_congr fun G _ => ?_
    obtain ⟨hx0, -⟩ := mass_mem_Icc p G
    have h := tangent_gap ha.le hx0 hγ0
    have hDx := one_le_denom ha.le hx0
    have hDc := one_le_denom ha.le hγ0
    generalize (m : ℝ) / Fintype.card V = c at h hDc hγ0 ⊢
    generalize (p.toOuterMeasure G).toReal = x at h hDx hx0 ⊢
    constructor
    · intro hx
      have h0 : Real.exp δ * (Real.exp δ - 1) * (x - c) ^ 2 /
          ((c * Real.exp δ + 1 - c) ^ 2 * (x * Real.exp δ + 1 - x)) = 0 := by linarith
      have hpos : 0 < Real.exp δ * (Real.exp δ - 1) := mul_pos (by linarith) (by linarith)
      rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h0).resolve_right (by positivity)) with h1 | h1
      · exact absurd h1 hpos.ne'
      · nlinarith [pow_eq_zero_iff (n := 2) (a := x - c) two_ne_zero |>.1 h1]
    · rintro rfl
      ring

/-- **For $0 \le m \le n$ and one green set drawn uniformly among the sets of $m$ of the $n$
tokens, a token of any law that does not depend on the green set is green with probability
$m/n$.** Let $V$ be a finite set of $n$ tokens, $q$ a probability law on $V$ and $m \le n$ a
natural number. The mean of the mass $q(G)$ over the $\binom{n}{m}$ sets $G$ of $m$ tokens is
$m/n$.

Source: the green rate of an unmarked text is the one used by J. Kirchenbauer, J. Geiping, Y. Wen,
J. Katz, I. Miers and T. Goldstein, *A Watermark for Large Language Models*, ICML 2023. Derived
here: this average over the green sets, with its proof. -/
theorem mean_green_of_unmarked (q : PMF V) {m : ℕ} (hm : m ≤ Fintype.card V) :
    𝔼 G ∈ powersetCard m (univ : Finset V), (q.toOuterMeasure G).toReal = m / Fintype.card V :=
  mean_mass q hm

/-- **For a fixed text of $T$ tokens with independent uniform green sets of $m$ of the $n$ tokens,
$0 \le m \le n$, the green count $N$ is binomial with parameters $T$ and $\gamma = m/n$ and
satisfies $P(N \ge \gamma T + c) \le e^{-2c^2/T}$ for $c \ge 0$ and $T > 0$. At $T = 0$ the bound is
$1$; division by zero is read as zero.** Let $V$ be a finite set of $n$ tokens, $m \le n$ a natural
number, $\gamma = m/n$ (read as $0$ if $n = 0$), $T$ a natural number and $y_0, \dots, y_{T-1}$
tokens. Let $G_0, \dots, G_{T-1}$ be independent, each uniform on the sets of $m$ tokens, and let
$N$ be the number of indices $t$ with $y_t \in G_t$. Then

1. $P(N = k) = \binom{T}{k} \gamma^k (1 - \gamma)^{T - k}$ for every natural number $k$, which is
   $0$ for $k > T$;
2. $P(N \ge \gamma T + c) \le e^{-2c^2/T}$ for every real $c \ge 0$, where the right side is $1$
   for $T = 0$, with $x/0 = 0$.

Source: item 1 is the binomial law of the number of independent events of equal probability, written
here for a fixed text and independent uniform green sets. Item 2 is a case of Hoeffding's inequality
for averages of independent variables with values in $[0, 1]$: W. Hoeffding, *Probability
Inequalities for Sums of Bounded Random Variables*, Journal of the American Statistical Association
58 (1963), Theorem 2; F. Bach, *Learning Theory from First Principles*, MIT Press (2024),
Proposition 1.2. Derived here: the probability $\gamma$ of each event, with its proof. -/
theorem green_count_of_unmarked [DecidableEq V] {m : ℕ} (hm : m ≤ Fintype.card V) {T : ℕ}
    (y : Fin T → V) :
    let μ := Measure.pi fun _ : Fin T => Measure.uniformOfFinset (powersetCard m (univ : Finset V))
    let γ : ℝ := m / Fintype.card V
    (∀ k, μ.real {ω | #{t | y t ∈ ω t} = k} = T.choose k * γ ^ k * (1 - γ) ^ (T - k)) ∧
      ∀ c : ℝ, 0 ≤ c → μ.real {ω | γ * T + c ≤ #{t | y t ∈ ω t}} ≤ Real.exp (-2 * c ^ 2 / T) := by
  intro μ γ
  set ν := Measure.uniformOfFinset (powersetCard m (univ : Finset V)) with hν
  have hne : (powersetCard m (univ : Finset V)).Nonempty :=
    powersetCard_nonempty.2 (by simpa using hm)
  have : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ]
    rw [filter_true_of_mem fun _ _ => trivial]
    exact ENNReal.div_self (by exact_mod_cast hne.card_pos.ne') (ENNReal.natCast_ne_top _)⟩
  have hA : ∀ z : V, ν.real {G | z ∈ G} = γ := by
    intro z
    rw [measureReal_def, hν, Measure.uniformOfFinset_apply, ENNReal.toReal_div]
    simp only [ENNReal.toReal_natCast, Set.mem_ofPred_eq]
    convert share_mem z hm using 3
  constructor
  · intro k
    -- The events that the token at each position is green are independent, each of
    -- probability `γ`.
    set E : Fin T → Set (Fin T → Finset V) := fun t => {ω | y t ∈ ω t} with hE
    have hind : iIndepSet E μ := by
      have hpi := iIndepFun_pi (μ := fun _ : Fin T => ν) (X := fun _ (G : Finset V) => G)
        fun _ => aemeasurable_id
      rw [iIndepFun_iff_iIndep] at hpi
      rw [iIndepSet_iff_iIndep]
      refine iIndep_of_iIndep_of_le hpi fun t => MeasurableSpace.generateFrom_le ?_
      rintro _ rfl
      exact MeasurableSpace.measurableSet_comap.2 ⟨{G | y t ∈ G}, MeasurableSet.of_discrete, rfl⟩
    have hprob : ∀ t, μ.real (E t) = γ := fun t => by
      rw [measureReal_def, ← hA (y t), measureReal_def]
      congr 1
      exact (measurePreserving_eval (fun _ : Fin T => ν) t).measure_preimage
        (s := {G : Finset V | y t ∈ G}) MeasurableSet.of_discrete.nullMeasurableSet
    rw [← hind.measureReal_ncard_eq (fun _ => MeasurableSet.of_discrete) hprob k]
    congr 1
    ext ω
    simp [hE, Set.ncard_eq_toFinset_card']
  · intro c hc
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp only [CharP.cast_eq_zero, div_zero, Real.exp_zero]
      exact measureReal_le_one
    · let Z : Fin T → (Fin T → Finset V) → ℝ := fun t ω => if y t ∈ ω t then 1 else 0
      have hind : iIndepFun Z μ :=
        iIndepFun_pi (X := fun t (G : Finset V) => if y t ∈ G then (1 : ℝ) else 0)
          fun t => Measurable.of_discrete.aemeasurable
      have hE : ∀ t, μ[Z t] = γ := by
        intro t
        have hi := integral_comp_eval (μ := fun _ : Fin T => ν) (i := t)
          (f := fun G : Finset V => if y t ∈ G then (1 : ℝ) else 0)
          Measurable.of_discrete.aestronglyMeasurable
        have hfun : (fun G : Finset V => if y t ∈ G then (1 : ℝ) else 0) =
            Set.indicator {G | y t ∈ G} 1 := by
          ext G
          by_cases h : y t ∈ G <;> simp [h]
        rw [hi, hfun, integral_indicator_one MeasurableSet.of_discrete, hA]
      have key := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le hind
        (fun t => Measurable.of_discrete.aemeasurable) (a := 0) (b := 1)
        (fun t => ae_of_all _ fun ω => by
          by_cases h : y t ∈ ω t <;> simp [Z, h]) (t := c / T) (by positivity)
      have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
      calc μ.real {ω | γ * T + c ≤ #({t | y t ∈ ω t} : Finset (Fin T))}
          ≤ μ.real {ω | c / T ≤ (1 / T : ℝ) * ∑ t, Z t ω - (1 / T : ℝ) * ∑ t, μ[Z t]} := by
            refine measureReal_mono (fun ω hω => ?_)
            simp only [Set.mem_ofPred_eq] at hω ⊢
            have hcount : ∑ t, Z t ω = #({t | y t ∈ ω t} : Finset (Fin T)) := by
              rw [natCast_card_filter]
            rw [hcount, sum_congr rfl fun t _ => hE t, sum_const, card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← mul_sub, one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right (by linarith) hTpos.le
        _ ≤ Real.exp (-2 * T * (c / T) ^ 2 / (1 - 0) ^ 2) := key
        _ = Real.exp (-2 * c ^ 2 / T) := by
            congr 1
            field_simp
            ring

end Cslib.MachineLearning.GreenListWatermark
