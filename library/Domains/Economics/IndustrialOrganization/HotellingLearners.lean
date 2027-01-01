/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IndustrialOrganization.HotellingLocation
import Mathlib.MeasureTheory.Measure.Module

/-!
# Vendors on a line who learn without regret

Vendors sell the same good at the same fixed price. Customers are uniform on $[0, 1]$, buy from the
nearest vendor and split a tie equally (`sales`). Each vendor compares its sales with those it would
have had by moving to one fixed site $z \in [0, 1]$ while the others keep their locations. A law of
the locations is a coarse correlated $\varepsilon$-equilibrium when no vendor gains more than
$\varepsilon$ on average by any such move; a history of $T \ge 0$ rounds has regrets at most
$\varepsilon T$ when no vendor would have gained more than $\varepsilon T$ in total by moving to one
fixed site in every round. No learning rule is assumed.

* `two_vendors_le`, `two_vendors_history_le`: with two such vendors in $[0, 1]$, every coarse
  correlated $\varepsilon$-equilibrium has
  $\mathbb{E}|x - 1/2| + \mathbb{E}|y - 1/2| \le 4\varepsilon$, and every history of $T$ rounds with
  regrets at most $\varepsilon T$ has $\sum_t (|x_t - 1/2| + |y_t - 1/2|) \le 4 \varepsilon T$; at
  $\varepsilon = 0$ both bounds are $0$.
* `two_vendors_attained`: for $0 \le \varepsilon \le 1/4$, two such vendors at independent uniform
  points of $\{1/2 - 2\varepsilon, 1/2 + 2\varepsilon\}$ form a coarse correlated
  $\varepsilon$-equilibrium with $\mathbb{E}|x - 1/2| + \mathbb{E}|y - 1/2| = 4\varepsilon$.
* `sales_quarter_add_sales_three_quarters`: with customers uniform on $[0, 1]$ who buy from the
  nearest vendor and split ties equally, against any two rivals in $[0, 1]$ the two sites $1/4$ and
  $3/4$ together get at least half of the customers.
* `three_vendors_le`, `three_vendors_history_le`: with three such vendors in $[0, 1]$, a vendor
  that gains at most $\varepsilon$ on average by moving to one fixed site has mean sales at least
  $1/4 - \varepsilon$, and a vendor whose regret over $T$ rounds is at most $\varepsilon T$ has
  total sales at least $(1/4 - \varepsilon) T$.
* `three_vendors_attained`: for three such vendors, the location profiles $(1/4, 3/4, 1/4)$,
  $(1/2, 1/4, 3/4)$, $(1/2, 3/4, 1/4)$ and $(3/4, 3/4, 1/4)$, each with probability $1/4$, form a
  coarse correlated equilibrium in which the first vendor has mean sales exactly $1/4$.

**Reading.** Two vendors that gain at most $\varepsilon = 1/100$ by any fixed move are, in total,
at mean distance at most $1/25$ from the middle, and this bound is reached. Three vendors have no
pure equilibrium (`HotellingLocation.not_three_best`), yet each of three vendors that gain at most
$\varepsilon$ by any fixed move keeps mean sales of at least $1/4 - \varepsilon$, a quarter of the
market at $\varepsilon = 0$, and exactly a quarter is possible: whatever the rivals do, the two
sites $1/4$ and $3/4$ together secure half of the customers.

## References

* H. Hotelling, *Stability in competition*, The Economic Journal 39 (1929), 41–57.
* S. Hayashi and N. Tsuge, *Necessary and sufficient condition for equilibrium of the Hotelling
  model*, arXiv:1907.06200v1 (2019).
* J. Hannan, *Approximation to Bayes risk in repeated play*, Contributions to the Theory of Games
  III, Annals of Mathematics Studies 39 (1957), 97–139.
-/

@[expose] public section

namespace Economics.HotellingLearners

open MeasureTheory Set Economics.HotellingLocation
open scoped ENNReal

/-! ### Sales against two rivals -/

-- The sales do not depend on the order of the rivals.
private theorem sales_swap (x b c : ℝ) : sales x [b, c] = sales x [c, b] := by
  have hp : [b, c].Perm [c, b] := List.Perm.swap c b []
  unfold sales
  congr 1
  funext y
  simp only [hp.countP_eq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  congr 1
  apply propext
  tauto

-- The sales against two rivals `b ≤ c`, case by case.
private noncomputable def pair (x b c : ℝ) : ℝ :=
  if x < b then (x + b) / 2 else if x = b then (if b < c then (x + c) / 4 else 1 / 3)
  else if x < c then (c - b) / 2 else if x = c then (1 - (x + b) / 2) / 2 else 1 - (x + c) / 2

-- The sales against two rivals `b ≤ c` are given by `pair`.
private theorem sales_pair {x b c : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hbc : b ≤ c) : sales x [b, c] = pair x b c := by
  rw [calc_sales]
  obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hb0, hb1⟩ := hb; obtain ⟨hc0, hc1⟩ := hc
  unfold pair
  rcases lt_trichotomy x b with h1 | rfl | h1
  · have h2 : x < c := h1.trans_le hbc
    simp [lo, hi, h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le, h1.ne', h2.ne', min_def,
      max_def]
    split_ifs <;> linarith
  · rcases hbc.lt_or_eq with h2 | rfl
    · simp [lo, hi, h2, not_lt.mpr h2.le, h2.ne', min_def, max_def]
      split_ifs <;> linarith
    · norm_num [lo, hi]
  · rcases lt_trichotomy x c with h2 | rfl | h2
    · simp [lo, hi, h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le, h1.ne, h2.ne', min_def,
        max_def]
      split_ifs <;> linarith
    · simp [lo, hi, h1, not_lt.mpr h1.le, h1.ne, max_def]
      split_ifs <;> linarith
    · have h3 : b < x := lt_of_le_of_lt hbc h2
      simp [lo, hi, h2, h3, not_lt.mpr h2.le, not_lt.mpr h3.le, h2.ne, h3.ne, max_def]
      split_ifs <;> linarith

-- The left end of the customers is at least `0`.
private theorem lo_nonneg (x : ℝ) (r : List ℝ) : 0 ≤ lo x r := by
  induction r with
  | nil => simp [lo]
  | cons b r ih => simp only [lo]; split_ifs <;> simp [ih]

-- The right end of the customers is at most `1`.
private theorem hi_le_one (x : ℝ) (r : List ℝ) : hi x r ≤ 1 := by
  induction r with
  | nil => simp [hi]
  | cons b r ih => simp only [hi]; split_ifs <;> simp [ih]

-- The sales are nonnegative.
private theorem sales_nonneg (x : ℝ) (r : List ℝ) : 0 ≤ sales x r := by
  rw [calc_sales]; positivity

-- The sales are at most `1`.
private theorem sales_le_one (x : ℝ) (r : List ℝ) : sales x r ≤ 1 := by
  rw [calc_sales]
  have h1 : max (hi x r - lo x r) 0 ≤ 1 :=
    max_le (by linarith [lo_nonneg x r, hi_le_one x r]) zero_le_one
  have h2 : (1 : ℝ) ≤ (r.count x : ℝ) + 1 := by linarith [(r.count x).cast_nonneg (α := ℝ)]
  rw [div_le_one (by linarith)]
  linarith

-- The sales against one rival, case by case.
private noncomputable def one (x b : ℝ) : ℝ :=
  if x < b then (x + b) / 2 else if b < x then 1 - (x + b) / 2 else 1 / 2

-- The sales against one rival, in closed form, are measurable.
private theorem measurable_one {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ one (f a) (g a) := by
  unfold one
  exact Measurable.ite (measurableSet_lt hf hg) (by fun_prop)
    (Measurable.ite (measurableSet_lt hg hf) (by fun_prop) measurable_const)

-- The sales against two rivals, in closed form, are measurable.
private theorem measurable_pair {α : Type*} [MeasurableSpace α] (z : ℝ) {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ pair z (f a) (g a) := by
  unfold pair
  refine Measurable.ite (measurableSet_lt measurable_const hf) (by fun_prop) ?_
  refine Measurable.ite (measurableSet_eq_fun measurable_const hf)
    (Measurable.ite (measurableSet_lt hf hg) (by fun_prop) measurable_const) ?_
  refine Measurable.ite (measurableSet_lt measurable_const hg) (by fun_prop) ?_
  exact Measurable.ite (measurableSet_eq_fun measurable_const hg) (by fun_prop) (by fun_prop)

-- The sales against two rivals in `[0, 1]`, in either order.
private theorem sales_eq_pair {x b c : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) : sales x [b, c] = pair x (min b c) (max b c) := by
  rcases le_total b c with h | h
  · rw [min_eq_left h, max_eq_right h, sales_pair hx hb hc h]
  · rw [min_eq_right h, max_eq_left h, sales_swap, sales_pair hx hc hb h]

-- Integrability of the sales against one rival and against two rivals.
private theorem integrable_sales_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ a ∂μ, f a ∈ Icc (0 : ℝ) 1 ∧ g a ∈ Icc (0 : ℝ) 1) :
    Integrable (fun a ↦ sales (f a) [g a]) μ := by
  have hm : AEStronglyMeasurable (fun a ↦ sales (f a) [g a]) μ := by
    refine (measurable_one hf hg).aestronglyMeasurable.congr ?_
    filter_upwards [h] with a ha
    rw [sales_one _ _ ha.1 ha.2]
    rfl
  refine (integrable_const (1 : ℝ)).mono' hm (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_of_nonneg (sales_nonneg _ _)]
  exact sales_le_one _ _

-- The sales of a fixed site against two rivals are integrable.
private theorem integrable_sales_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (h : ∀ᵐ a ∂μ, f a ∈ Icc (0 : ℝ) 1 ∧ g a ∈ Icc (0 : ℝ) 1) :
    Integrable (fun a ↦ sales z [f a, g a]) μ := by
  have hm : AEStronglyMeasurable (fun a ↦ sales z [f a, g a]) μ := by
    refine (measurable_pair z (hf.min hg) (hf.max hg)).aestronglyMeasurable.congr ?_
    filter_upwards [h] with a ha
    rw [sales_eq_pair hz ha.1 ha.2]
  refine (integrable_const (1 : ℝ)).mono' hm (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_of_nonneg (sales_nonneg _ _)]
  exact sales_le_one _ _

-- A vendor at the middle earns `1/2` plus half the distance of the rival from the middle.
private theorem sales_half {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    sales (1 / 2) [y] = 1 / 2 + |y - 1 / 2| / 2 := by
  rw [sales_one _ _ ⟨by norm_num, by norm_num⟩ hy]
  rcases lt_trichotomy (1 / 2 : ℝ) y with h | h | h
  · simp only [h, ↓reduceIte, abs_of_pos (show (0 : ℝ) < y - 1 / 2 by linarith)]; ring
  · subst h; norm_num
  · simp only [not_lt.mpr h.le, h, ↓reduceIte,
      abs_of_neg (show y - 1 / 2 < (0 : ℝ) by linarith)]
    ring

-- Two vendors share the whole market.
private theorem sales_add_sales {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    sales x [y] + sales y [x] = 1 := by
  rw [sales_one _ _ hx hy, sales_one _ _ hy hx]
  rcases lt_trichotomy x y with h | rfl | h
  · simp [h, not_lt.mpr h.le]; ring
  · norm_num
  · simp [h, not_lt.mpr h.le]; ring

/-- **With two vendors at a fixed price in $[0, 1]$, if no vendor gains more than $\varepsilon$ on
average by moving to one fixed site while the other keeps its location, then
$\mathbb{E}|x - 1/2| + \mathbb{E}|y - 1/2| \le 4\varepsilon$.** Vendors sell at the same fixed
price. Customers are uniform on $[0, 1]$, buy from the nearer vendor and split a tie equally; a
vendor at $x$ facing a rival at $y$ sells $s(x, y)$. Let $\mu$ be a probability law of the locations
$(x, y)$ with $x, y \in [0, 1]$ almost surely, and $\varepsilon$ real. Assume that no vendor gains
more than $\varepsilon$ on average by moving to one fixed site $z \in [0, 1]$ while the other keeps
its location (a coarse correlated $\varepsilon$-equilibrium):
$\mathbb{E}\, s(z, y) \le \mathbb{E}\, s(x, y) + \varepsilon$ and
$\mathbb{E}\, s(z, x) \le \mathbb{E}\, s(y, x) + \varepsilon$. Then
$\mathbb{E}|x - 1/2| + \mathbb{E}|y - 1/2| \le 4\varepsilon$; at $\varepsilon = 0$ the bound is
$0$.

Source: derived here; the sales are those of H. Hotelling, *Stability in competition*, The Economic
Journal 39 (1929), 41–57, as written by S. Hayashi and N. Tsuge, arXiv:1907.06200v1 (2019),
(1.1). -/
theorem two_vendors_le (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1) (ε : ℝ)
    (h₁ : ∀ z ∈ Icc (0 : ℝ) 1, ∫ q, sales z [q.2] ∂μ ≤ ∫ q, sales q.1 [q.2] ∂μ + ε)
    (h₂ : ∀ z ∈ Icc (0 : ℝ) 1, ∫ q, sales z [q.1] ∂μ ≤ ∫ q, sales q.2 [q.1] ∂μ + ε) :
    ∫ q, |q.1 - 1 / 2| ∂μ + ∫ q, |q.2 - 1 / 2| ∂μ ≤ 4 * ε := by
  have hμ' : ∀ᵐ q ∂μ, q.2 ∈ Icc (0 : ℝ) 1 ∧ q.1 ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hμ] with q hq using ⟨hq.2, hq.1⟩
  have hf := integrable_sales_one measurable_fst measurable_snd hμ
  have hg := integrable_sales_one measurable_snd measurable_fst hμ'
  have habs (f : ℝ × ℝ → ℝ) (hf : Measurable f) (h : ∀ᵐ q ∂μ, f q ∈ Icc (0 : ℝ) 1) :
      Integrable (fun q ↦ |f q - 1 / 2|) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [h] with q hq
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
    constructor <;> linarith [hq.1, hq.2]
  have ha1 := habs Prod.fst measurable_fst (by filter_upwards [hμ] with q hq using hq.1)
  have ha2 := habs Prod.snd measurable_snd (by filter_upwards [hμ] with q hq using hq.2)
  have e1 : ∫ q, sales (1 / 2) [q.2] ∂μ = 1 / 2 + (∫ q, |q.2 - 1 / 2| ∂μ) / 2 := by
    rw [integral_congr_ae (g := fun q ↦ 1 / 2 + |q.2 - 1 / 2| / 2)
      (by filter_upwards [hμ] with q hq using sales_half hq.2),
      integral_add (integrable_const _) (ha2.div_const 2), integral_const, integral_div]
    simp
  have e2 : ∫ q, sales (1 / 2) [q.1] ∂μ = 1 / 2 + (∫ q, |q.1 - 1 / 2| ∂μ) / 2 := by
    rw [integral_congr_ae (g := fun q ↦ 1 / 2 + |q.1 - 1 / 2| / 2)
      (by filter_upwards [hμ] with q hq using sales_half hq.1),
      integral_add (integrable_const _) (ha1.div_const 2), integral_const, integral_div]
    simp
  have e3 : ∫ q, sales q.1 [q.2] ∂μ + ∫ q, sales q.2 [q.1] ∂μ = 1 := by
    rw [← integral_add hf hg, integral_congr_ae (g := fun _ ↦ (1 : ℝ))
      (by filter_upwards [hμ] with q hq using sales_add_sales hq.1 hq.2)]
    simp
  have k1 := h₁ (1 / 2) ⟨by norm_num, by norm_num⟩
  have k2 := h₂ (1 / 2) ⟨by norm_num, by norm_num⟩
  linarith

/-- **With two vendors at a fixed price in $[0, 1]$, every history of $T \ge 0$ rounds in which
each vendor's regret against every fixed site is at most $\varepsilon T$ has
$\sum_t (|x_t - 1/2| + |y_t - 1/2|) \le 4\varepsilon T$.** Vendors sell at the same fixed price.
Customers are uniform on $[0, 1]$, buy from the nearer vendor and split a tie equally; a vendor at
$x$ facing a rival at $y$ sells $s(x, y)$. Let $x_t, y_t \in [0, 1]$ be the locations of the two
vendors in rounds $t < T$, and $\varepsilon$ real; no learning rule is assumed. Assume that each
vendor's regret against every fixed site $z \in [0, 1]$, its total sales at $z$ in every round with
the other's locations unchanged minus its total sales, is at most $\varepsilon T$:
$\sum_t s(z, y_t) \le \sum_t s(x_t, y_t) + \varepsilon T$ and
$\sum_t s(z, x_t) \le \sum_t s(y_t, x_t) + \varepsilon T$. Then
$\sum_t (|x_t - 1/2| + |y_t - 1/2|) \le 4 \varepsilon T$; at $\varepsilon = 0$ the bound is $0$.

Source: derived here; the sales are those of H. Hotelling, *Stability in competition*, The Economic
Journal 39 (1929), 41–57, as written by S. Hayashi and N. Tsuge, arXiv:1907.06200v1 (2019),
(1.1). -/
theorem two_vendors_history_le {T : ℕ} (x y : Fin T → ℝ) (hx : ∀ t, x t ∈ Icc (0 : ℝ) 1)
    (hy : ∀ t, y t ∈ Icc (0 : ℝ) 1) (ε : ℝ)
    (h₁ : ∀ z ∈ Icc (0 : ℝ) 1, ∑ t, sales z [y t] ≤ ∑ t, sales (x t) [y t] + ε * T)
    (h₂ : ∀ z ∈ Icc (0 : ℝ) 1, ∑ t, sales z [x t] ≤ ∑ t, sales (y t) [x t] + ε * T) :
    ∑ t, (|x t - 1 / 2| + |y t - 1 / 2|) ≤ 4 * ε * T := by
  have k1 := h₁ (1 / 2) ⟨by norm_num, by norm_num⟩
  have k2 := h₂ (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [Finset.sum_congr rfl fun t _ ↦ sales_half (hy t)] at k1
  rw [Finset.sum_congr rfl fun t _ ↦ sales_half (hx t)] at k2
  have e3 : ∑ t, sales (x t) [y t] + ∑ t, sales (y t) [x t] = T := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ ↦ sales_add_sales (hx t) (hy t)]
    simp
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div] at k1 k2 ⊢
  linarith

-- An integral under the product of two laws with mass `1/2` at each of two points.
private theorem integral_two_points (a b : ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ q, f q ∂(((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b).prod
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b)) =
      (f (a, a) + f (a, b) + f (b, a) + f (b, b)) / 4 := by
  have hi (c : ℝ≥0∞) (hc : c ≠ ∞) (p : ℝ × ℝ) : Integrable f (c • Measure.dirac p) :=
    (integrable_dirac eNorm_lt_top).smul_measure hc
  have h2 : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  simp only [Measure.prod_add, Measure.add_prod, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.dirac_prod_dirac]
  rw [integral_add_measure (((hi _ h2 _).add_measure (hi _ h2 _)).smul_measure h2)
      (((hi _ h2 _).add_measure (hi _ h2 _)).smul_measure h2),
    integral_smul_measure, integral_smul_measure,
    integral_add_measure (hi _ h2 _) (hi _ h2 _), integral_add_measure (hi _ h2 _) (hi _ h2 _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  norm_num
  ring

/-- **For $0 \le \varepsilon \le 1/4$, two vendors at a fixed price at independent uniform points
of $\{1/2 - 2\varepsilon, 1/2 + 2\varepsilon\}$ gain at most $\varepsilon$ on average by moving to
one fixed site, and $\mathbb{E}|x - 1/2| + \mathbb{E}|y - 1/2| = 4\varepsilon$.** Vendors sell at
the same fixed price. Customers are uniform on $[0, 1]$, buy from the nearer vendor and split a tie
equally; a vendor at $x$ facing a rival at $y$ sells $s(x, y)$. Let $\nu$ give mass $1/2$ to each of
$1/2 - 2\varepsilon$ and $1/2 + 2\varepsilon$, mass $1$ to $1/2$ at $\varepsilon = 0$, and
$\mu = \nu \otimes \nu$. Then $\mu$ is a probability law, both locations lie in $[0, 1]$ almost
surely, no vendor gains more than $\varepsilon$ on average by moving to one fixed site
$z \in [0, 1]$ while the other keeps its location,
$\mathbb{E}\, s(z, y) \le \mathbb{E}\, s(x, y) + \varepsilon$ and
$\mathbb{E}\, s(z, x) \le \mathbb{E}\, s(y, x) + \varepsilon$, and
$\mathbb{E}|x - 1/2| + \mathbb{E}|y - 1/2| = 4\varepsilon$.

Source: derived here; the sales are those of H. Hotelling, *Stability in competition*, The Economic
Journal 39 (1929), 41–57, as written by S. Hayashi and N. Tsuge, arXiv:1907.06200v1 (2019),
(1.1). -/
theorem two_vendors_attained {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 4) :
    let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 - 2 * ε) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 + 2 * ε)
    IsProbabilityMeasure (ν.prod ν) ∧
      (∀ᵐ q ∂ν.prod ν, q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Icc (0 : ℝ) 1,
        ∫ q, sales z [q.2] ∂ν.prod ν ≤ ∫ q, sales q.1 [q.2] ∂ν.prod ν + ε) ∧
      (∀ z ∈ Icc (0 : ℝ) 1,
        ∫ q, sales z [q.1] ∂ν.prod ν ≤ ∫ q, sales q.2 [q.1] ∂ν.prod ν + ε) ∧
      ∫ q, |q.1 - 1 / 2| ∂ν.prod ν + ∫ q, |q.2 - 1 / 2| ∂ν.prod ν = 4 * ε := by
  intro ν
  set a := 1 / 2 - 2 * ε with ha
  set b := 1 / 2 + 2 * ε with hb
  have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hab : a ≤ b := by linarith
  have hprob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 ha1) _,
      Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 hb1) _⟩
  have hpay : ∫ q, sales q.1 [q.2] ∂ν.prod ν = 1 / 2 := by
    simp only [ν, integral_two_points]
    rw [sales_one _ _ ha1 ha1, sales_one _ _ ha1 hb1, sales_one _ _ hb1 ha1,
      sales_one _ _ hb1 hb1]
    rcases hab.lt_or_eq with h | h
    · simp [h, not_lt.mpr h.le]; ring
    · rw [h]; norm_num
  have hpay' : ∫ q, sales q.2 [q.1] ∂ν.prod ν = 1 / 2 := by
    simp only [ν, integral_two_points]
    rw [sales_one _ _ ha1 ha1, sales_one _ _ ha1 hb1, sales_one _ _ hb1 ha1,
      sales_one _ _ hb1 hb1]
    rcases hab.lt_or_eq with h | h
    · simp [h, not_lt.mpr h.le]; ring
    · rw [h]; norm_num
  have hdev (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      (sales z [a] + sales z [a] + sales z [b] + sales z [b]) / 4 ≤ 1 / 2 + ε := by
    rw [sales_one _ _ hz ha1, sales_one _ _ hz hb1]
    obtain ⟨hz0, hz1⟩ := hz
    split_ifs <;> linarith
  refine ⟨Measure.prod.instIsProbabilityMeasure ν ν,
    (Measure.quasiMeasurePreserving_fst.ae hν).and (Measure.quasiMeasurePreserving_snd.ae hν),
    fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · rw [hpay]
    simp only [ν, integral_two_points]
    have := hdev z hz
    linarith
  · rw [hpay']
    simp only [ν, integral_two_points]
    have := hdev z hz
    linarith
  · simp only [ν, integral_two_points]
    rw [abs_of_nonpos (show a - 1 / 2 ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ b - 1 / 2 by linarith)]
    linarith

/-- **Against any two rivals in $[0, 1]$, the two sites $1/4$ and $3/4$ together get at least half
of the customers.** Vendors sell at the same fixed price. Customers are uniform on $[0, 1]$, buy
from the nearest vendor and split a tie equally among the nearest vendors; a vendor at $z$ facing
rivals at $b$ and $c$ sells $s(z; b, c)$. For rivals at $b, c \in [0, 1]$,
$s(1/4; b, c) + s(3/4; b, c) \ge 1/2$.

Source: derived here; the sales are those of H. Hotelling, *Stability in competition*, The Economic
Journal 39 (1929), 41–57, as written by S. Hayashi and N. Tsuge, arXiv:1907.06200v1 (2019),
(1.1). -/
theorem sales_quarter_add_sales_three_quarters {b c : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) : 1 / 2 ≤ sales (1 / 4) [b, c] + sales (3 / 4) [b, c] := by
  have key {b c : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hbc : b ≤ c) :
      1 / 2 ≤ sales (1 / 4) [b, c] + sales (3 / 4) [b, c] := by
    rw [sales_pair ⟨by norm_num, by norm_num⟩ hb hc hbc,
      sales_pair ⟨by norm_num, by norm_num⟩ hb hc hbc]
    obtain ⟨hb0, hb1⟩ := hb; obtain ⟨hc0, hc1⟩ := hc
    unfold pair
    split_ifs <;> linarith
  rcases le_total b c with h | h
  · exact key hb hc h
  · rw [sales_swap (1 / 4), sales_swap (3 / 4)]
    exact key hc hb h

/-- **With three vendors at a fixed price in $[0, 1]$, a vendor that gains at most $\varepsilon$ on
average by moving to one fixed site while the others keep their locations has mean sales at least
$1/4 - \varepsilon$.** Vendors sell at the same fixed price. Customers are uniform on $[0, 1]$, buy
from the nearest vendor and split a tie equally among the nearest vendors; a vendor at $z$ facing
rivals at $b$ and $c$ sells $s(z; b, c)$. Let $\mu$ be a probability law of the locations
$q_0, q_1, q_2$ of three vendors with $q_j \in [0, 1]$ almost surely, let $i$ be one of them, with
rivals $i + 1$ and $i + 2$ (indices modulo $3$), and $\varepsilon$ real. Assume that vendor $i$
gains at most $\varepsilon$ on average by moving to one fixed site $z \in [0, 1]$ while the others
keep their locations,
$\mathbb{E}\, s(z; q_{i+1}, q_{i+2}) \le \mathbb{E}\, s(q_i; q_{i+1}, q_{i+2}) + \varepsilon$. Then
$\mathbb{E}\, s(q_i; q_{i+1}, q_{i+2}) \ge 1/4 - \varepsilon$.

Source: derived here; the sales are those of H. Hotelling, *Stability in competition*, The Economic
Journal 39 (1929), 41–57, as written by S. Hayashi and N. Tsuge, arXiv:1907.06200v1 (2019),
(1.1). -/
theorem three_vendors_le (μ : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ q ∂μ, ∀ j, q j ∈ Icc (0 : ℝ) 1) (i : Fin 3) (ε : ℝ)
    (h : ∀ z ∈ Icc (0 : ℝ) 1, ∫ q, sales z [q (i + 1), q (i + 2)] ∂μ ≤
      ∫ q, sales (q i) [q (i + 1), q (i + 2)] ∂μ + ε) :
    1 / 4 - ε ≤ ∫ q, sales (q i) [q (i + 1), q (i + 2)] ∂μ := by
  have hμ' : ∀ᵐ q ∂μ, q (i + 1) ∈ Icc (0 : ℝ) 1 ∧ q (i + 2) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hμ] with q hq using ⟨hq _, hq _⟩
  have i1 := integrable_sales_two (z := 1 / 4) ⟨by norm_num, by norm_num⟩
    (measurable_pi_apply (i + 1)) (measurable_pi_apply (i + 2)) hμ'
  have i3 := integrable_sales_two (z := 3 / 4) ⟨by norm_num, by norm_num⟩
    (measurable_pi_apply (i + 1)) (measurable_pi_apply (i + 2)) hμ'
  have hsum : 1 / 2 ≤ ∫ q, sales (1 / 4) [q (i + 1), q (i + 2)] ∂μ +
      ∫ q, sales (3 / 4) [q (i + 1), q (i + 2)] ∂μ := by
    rw [← integral_add i1 i3]
    have := integral_mono_ae (integrable_const (1 / 2 : ℝ)) (i1.add i3)
      (by filter_upwards [hμ'] with q hq using
        sales_quarter_add_sales_three_quarters hq.1 hq.2)
    simpa using this
  have k1 := h (1 / 4) ⟨by norm_num, by norm_num⟩
  have k3 := h (3 / 4) ⟨by norm_num, by norm_num⟩
  linarith

/-- **With three vendors at a fixed price in $[0, 1]$, a vendor whose regret over $T \ge 0$ rounds
against every fixed site is at most $\varepsilon T$ has total sales at least
$(1/4 - \varepsilon) T$.** Vendors sell at the same fixed price. Customers are uniform on $[0, 1]$,
buy from the nearest vendor and split a tie equally among the nearest vendors; a vendor at $z$
facing rivals at $b$ and $c$ sells $s(z; b, c)$. Let $q_t(j) \in [0, 1]$ be the location of vendor
$j$ in round $t < T$, let $i$ be one of the vendors, with rivals $i + 1$ and $i + 2$ (indices modulo
$3$), and $\varepsilon$ real; no learning rule is assumed. Assume that the regret of vendor $i$
against every fixed site $z \in [0, 1]$, its total sales at $z$ in every round with the others'
locations unchanged minus its total sales, is at most $\varepsilon T$:
$\sum_t s(z; q_t(i + 1), q_t(i + 2)) \le \sum_t s(q_t(i); q_t(i + 1), q_t(i + 2)) + \varepsilon T$.
Then $\sum_t s(q_t(i); q_t(i + 1), q_t(i + 2)) \ge (1/4 - \varepsilon) T$.

Source: derived here; the sales are those of H. Hotelling, *Stability in competition*, The Economic
Journal 39 (1929), 41–57, as written by S. Hayashi and N. Tsuge, arXiv:1907.06200v1 (2019),
(1.1). -/
theorem three_vendors_history_le {T : ℕ} (q : Fin T → Fin 3 → ℝ)
    (hq : ∀ t j, q t j ∈ Icc (0 : ℝ) 1) (i : Fin 3) (ε : ℝ)
    (h : ∀ z ∈ Icc (0 : ℝ) 1, ∑ t, sales z [q t (i + 1), q t (i + 2)] ≤
      ∑ t, sales (q t i) [q t (i + 1), q t (i + 2)] + ε * T) :
    (1 / 4 - ε) * T ≤ ∑ t, sales (q t i) [q t (i + 1), q t (i + 2)] := by
  have k1 := h (1 / 4) ⟨by norm_num, by norm_num⟩
  have k3 := h (3 / 4) ⟨by norm_num, by norm_num⟩
  have hsum : ∑ _t : Fin T, (1 / 2 : ℝ) ≤ ∑ t, sales (1 / 4) [q t (i + 1), q t (i + 2)] +
      ∑ t, sales (3 / 4) [q t (i + 1), q t (i + 2)] := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦ sales_quarter_add_sales_three_quarters (hq t _) (hq t _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

-- An integral under the law with mass `1/4` at each of the profiles `p₁, p₂, p₃, p₄`.
private theorem integral_profiles (p₁ p₂ p₃ p₄ : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    ∫ q, f q ∂((1 / 4 : ℝ≥0∞) • (Measure.dirac p₁ + Measure.dirac p₂ + Measure.dirac p₃ +
      Measure.dirac p₄)) = (f p₁ + f p₂ + f p₃ + f p₄) / 4 := by
  have hi (p : Fin 3 → ℝ) : Integrable f (Measure.dirac p) := integrable_dirac eNorm_lt_top
  rw [integral_smul_measure, integral_add_measure (((hi _).add_measure (hi _)).add_measure
      (hi _)) (hi _), integral_add_measure ((hi _).add_measure (hi _)) (hi _),
    integral_add_measure (hi _) (hi _)]
  simp only [integral_dirac, smul_eq_mul]
  norm_num
  ring

/-- **Three vendors at a fixed price at the profiles $(1/4, 3/4, 1/4)$, $(1/2, 1/4, 3/4)$,
$(1/2, 3/4, 1/4)$ and $(3/4, 3/4, 1/4)$, each with probability $1/4$, gain nothing on average by
moving to one fixed site, and the first vendor has mean sales exactly $1/4$.** Vendors sell at the
same fixed price. Customers are uniform on $[0, 1]$, buy from the nearest vendor and split a tie
equally among the nearest vendors; a vendor at $z$ facing rivals at $b$ and $c$ sells $s(z; b, c)$.
Let $\mu$ give mass $1/4$ to each of the location profiles $(q_0, q_1, q_2)$ above. Then $\mu$
is a probability law, all locations lie in $[0, 1]$ almost surely, no vendor $i$ gains on average by
moving to one fixed site $z \in [0, 1]$ while the others keep their locations,
$\mathbb{E}\, s(z; q_{i+1}, q_{i+2}) \le \mathbb{E}\, s(q_i; q_{i+1}, q_{i+2})$ with indices modulo
$3$, and the first vendor has mean sales $\mathbb{E}\, s(q_0; q_1, q_2) = 1/4$, the bound
$1/4 - \varepsilon$ at $\varepsilon = 0$.

Source: derived here; the sales are those of H. Hotelling, *Stability in competition*, The Economic
Journal 39 (1929), 41–57, as written by S. Hayashi and N. Tsuge, arXiv:1907.06200v1 (2019),
(1.1). -/
theorem three_vendors_attained :
    let μ : Measure (Fin 3 → ℝ) := (1 / 4 : ℝ≥0∞) • (Measure.dirac ![1 / 4, 3 / 4, 1 / 4] +
      Measure.dirac ![1 / 2, 1 / 4, 3 / 4] + Measure.dirac ![1 / 2, 3 / 4, 1 / 4] +
      Measure.dirac ![3 / 4, 3 / 4, 1 / 4])
    IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ, ∀ j, q j ∈ Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 3, ∀ z ∈ Icc (0 : ℝ) 1, ∫ q, sales z [q (i + 1), q (i + 2)] ∂μ ≤
        ∫ q, sales (q i) [q (i + 1), q (i + 2)] ∂μ) ∧
      ∫ q, sales (q 0) [q 1, q 2] ∂μ = 1 / 4 := by
  intro μ
  have hs (z b c : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c)
      (hc1 : c ≤ 1) : sales z [b, c] = pair z (min b c) (max b c) :=
    sales_eq_pair ⟨hz0, hz1⟩ ⟨hb0, hb1⟩ ⟨hc0, hc1⟩
  have hdirac (p : Fin 3 → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ q ∂Measure.dirac p, ∀ j, q j ∈ Icc (0 : ℝ) 1 := by
    rw [ae_dirac_eq]; exact hp
  refine ⟨⟨?_⟩, ?_, fun i z hz ↦ ?_, ?_⟩
  · have h : μ Set.univ = 4⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ := by simp [μ]
    rw [h, show (4⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ : ℝ≥0∞) = 4 * 4⁻¹ by ring]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · simp only [μ, Measure.ae_ennreal_smul_measure_iff (by norm_num : (1 / 4 : ℝ≥0∞) ≠ 0),
      ae_add_measure_iff]
    refine ⟨⟨⟨hdirac _ ?_, hdirac _ ?_⟩, hdirac _ ?_⟩, hdirac _ ?_⟩ <;> intro j <;>
      fin_cases j <;> norm_num
  · simp only [μ, integral_profiles]
    obtain ⟨hz0, hz1⟩ := hz
    fin_cases i <;> simp <;> simp (disch := first | assumption | norm_num) only [hs] <;>
      norm_num [pair] <;> split_ifs <;> linarith
  · simp only [μ, integral_profiles]
    simp
    simp (disch := norm_num) only [hs]
    norm_num [pair]

end Economics.HotellingLearners
