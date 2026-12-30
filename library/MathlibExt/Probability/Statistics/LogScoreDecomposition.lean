/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteConditioning
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Jensen

/-!
# The log score of a forecast is a calibration term plus a refinement term

For an outcome $Y$ in a finite set, on a finite set of cases with nonnegative weights, and a
forecast $p$ that gives a law on the outcomes at every case, with every case of positive weight
giving its own outcome a positive probability, the weighted log loss
$\sum_\omega P(\omega) (-\log p(\omega)(Y(\omega)))$, in nats, is the sum of two terms. Let $c_q(y)$
be the share of the outcome $y$ in the weight of the level set $\{p = q\}$: the law of $Y$ given
$p = q$ when this weight is positive. The calibration term is the sum over the levels $q$ of the
weight of the level times the relative entropy of $c_q$ from $q$, and the refinement term is the sum
of the weight of the level times the entropy of $c_q$; for weights of total $1$ these sums are
means. Replacing $p$ by the recalibrated forecast $c_p$ removes the calibration term exactly, and it
is $0$ exactly when the forecast is calibrated: for every law $q$, the weighted sum of
$\mathbf{1}[Y = y] - q(y)$ over $\{p = q\}$ is $0$ for every outcome $y$. When the weights have
total $1$ and the forecast is a function of an input $X$, the refinement term lies between the
conditional entropy of $Y$ given $X$ and the entropy of $Y$.

* `levelLaw`: the shares $c_q$ of the outcomes in the weight of the level set $\{p = q\}$.
* `calibrationTerm`, `refinementTerm`: the two terms, as sums over the levels of the forecast.
* `logLoss_eq`: the weighted log loss is the calibration term plus the refinement term.
* `recalibration`: the recalibrated forecast has the refinement term as its weighted log loss; the
  calibration term is nonnegative, and $0$ exactly when the forecast is calibrated.
* `refinement_bounds`: for weights of total $1$ and a forecast that is a function of $X$, the
  refinement term lies between the conditional entropy of $Y$ given $X$ and the entropy of $Y$.

## References

* M. H. DeGroot and S. E. Fienberg, *The comparison and evaluation of forecasters*, Journal of the
  Royal Statistical Society, Series D (The Statistician) 32 (1983).
* J. Bröcker, *Reliability, sufficiency, and the decomposition of proper scores*, Quarterly Journal
  of the Royal Meteorological Society 135 (2009).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.LogScoreDecomposition

open Finset Real MathlibExt.Probability.FiniteConditioning MathlibExt.Probability.FiniteProbability

variable {Ω A : Type*} [Fintype Ω] [DecidableEq A]

-- The weight of a cell and an outcome is that of the cases of the cell with that outcome.
private theorem pairMass {C : Type*} [DecidableEq C] (P : Ω → ℝ) (G : Ω → C) (Y : Ω → A) (c : C)
    (y : A) : cellMass P (fun ω => (G ω, Y ω)) (c, y) =
      ∑ ω ∈ univ.filter (fun ω => G ω = c) with Y ω = y, P ω := by
  rw [cellMass, filter_filter]
  simp only [Prod.mk.injEq]

-- With nonnegative weights, the weight of a cell and an outcome lies between zero and the weight of
-- the cell.
private theorem pairMass_le {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {C : Type*} [DecidableEq C]
    (G : Ω → C) (Y : Ω → A) (c : C) (y : A) :
    0 ≤ cellMass P (fun ω => (G ω, Y ω)) (c, y) ∧
      cellMass P (fun ω => (G ω, Y ω)) (c, y) ≤ cellMass P G c := by
  rw [pairMass]
  exact ⟨sum_nonneg fun ω _ => hP ω,
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hP ω⟩

-- The weight of a cell times the share of an outcome in it is the weight of the pair: the share is
-- the mean of the indicator of the outcome over the cell.
private theorem mass_mul_div {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {C : Type*} [DecidableEq C]
    (G : Ω → C) (Y : Ω → A) (c : C) (y : A) :
    cellMass P G c * (cellMass P (fun ω => (G ω, Y ω)) (c, y) / cellMass P G c) =
      cellMass P (fun ω => (G ω, Y ω)) (c, y) := by
  have h : cellMass P (fun ω => (G ω, Y ω)) (c, y) =
      ∑ ω ∈ univ.filter (fun ω => G ω = c), P ω * if Y ω = y then 1 else 0 := by
    rw [pairMass, sum_filter (s := univ.filter (fun ω => G ω = c))]
    exact sum_congr rfl fun ω _ => by split_ifs <;> simp
  rw [h]
  exact cellMass_mul_cellMean hP G (fun ω => if Y ω = y then 1 else 0) c

-- A cell of nonzero weight contains a case of positive weight.
private theorem exists_pos {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {C : Type*} [DecidableEq C]
    (G : Ω → C) (c : C) (h : cellMass P G c ≠ 0) : ∃ ω, G ω = c ∧ 0 < P ω := by
  obtain ⟨ω, hω, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨ω, (mem_filter.1 hω).2, lt_of_le_of_ne (hP ω) (Ne.symm hne)⟩

-- A sum over a merged cell is the sum over the cells merged into it.
private theorem sum_merge {C C' : Type*} [DecidableEq C] [DecidableEq C'] (G : Ω → C)
    (ψ : C → C') (c' : C') (f : Ω → ℝ) :
    ∑ ω ∈ univ.filter (fun ω => ψ (G ω) = c'), f ω =
      ∑ c ∈ (univ.image G).filter (fun c => ψ c = c'),
        ∑ ω ∈ univ.filter (fun ω => G ω = c), f ω := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun ω => ψ (G ω) = c'))
    (t := (univ.image G).filter (fun c => ψ c = c')) (g := G)
    (fun ω hω => mem_filter.2 ⟨mem_image_of_mem G (mem_univ ω), (mem_filter.1 hω).2⟩)]
  refine sum_congr rfl fun c hc => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨by rw [h]; exact (mem_filter.1 hc).2, h⟩

variable [Fintype A]

/-- **The shares of the outcomes in the weight of a level set of the forecast.** Let $\Omega$ be a
finite set of cases with real weights $P(\omega)$, $Y(\omega)$ an outcome in a finite set and
$p(\omega)$ a real function on the outcomes, the forecast. For a function $q$ on the outcomes and
an outcome $y$,

$$c_q(y) = \frac{P(p = q,\ Y = y)}{P(p = q)},$$

where $P(p = q)$ is the weight of the cases with forecast $q$ and $P(p = q, Y = y)$ that of those
among them with outcome $y$; it is $0$ when $P(p = q) = 0$. For nonnegative weights and
$P(p = q) > 0$ it is the law of $Y$ given $p = q$: the recalibrated forecast at these cases.

Source: the recalibrated forecast, in substance in M. H. DeGroot and S. E. Fienberg, *The
comparison and evaluation of forecasters*, The Statistician 32 (1983); introduced here as
notation. -/
noncomputable def levelLaw (P : Ω → ℝ) (Y : Ω → A) (p : Ω → A → ℝ) (q : A → ℝ) (y : A) : ℝ :=
  cellMass P (fun ω => (p ω, Y ω)) (q, y) / cellMass P p q

/-- **The calibration term: the sum over the levels $q$ of the forecast of the weight of the level
times $\sum_y c_q(y) \log (c_q(y)/q(y))$, with $c_q$ the shares of the outcomes in the level.** For
weights $P$, outcomes $Y$ and a forecast $p$, it is the sum over the finitely many values $q$ of $p$
of

$$P(p = q) \sum_y c_q(y) \log \frac{c_q(y)}{q(y)}.$$

For nonnegative weights of total $1$ and a forecast whose values are laws, with a positive
probability of the outcome at every case of positive weight, it is the mean over the levels of the
relative entropy of the law $c_q$ from $q$.

Source: the reliability term of the log score, in substance in J. Bröcker, *Reliability,
sufficiency, and the decomposition of proper scores*, Quarterly Journal of the Royal Meteorological
Society 135 (2009); introduced here as notation. -/
noncomputable def calibrationTerm (P : Ω → ℝ) (Y : Ω → A) (p : Ω → A → ℝ) : ℝ :=
  ∑ q ∈ univ.image p, cellMass P p q * ∑ y, levelLaw P Y p q y * log (levelLaw P Y p q y / q y)

/-- **The refinement term: the sum over the levels $q$ of the forecast of the weight of the level
times $-\sum_y c_q(y) \log c_q(y)$, with $c_q$ the shares of the outcomes in the level.** For
weights $P$, outcomes $Y$ and a forecast $p$, it is the sum over the finitely many values $q$ of $p$
of

$$P(p = q) \sum_y \bigl(-c_q(y) \log c_q(y)\bigr).$$

For nonnegative weights of total $1$ it is the mean over the levels of the entropy of the law $c_q$.

Source: the resolution and uncertainty terms of the log score, in substance in J. Bröcker,
*Reliability, sufficiency, and the decomposition of proper scores*, Quarterly Journal of the Royal
Meteorological Society 135 (2009); introduced here as notation. -/
noncomputable def refinementTerm (P : Ω → ℝ) (Y : Ω → A) (p : Ω → A → ℝ) : ℝ :=
  ∑ q ∈ univ.image p, cellMass P p q * ∑ y, negMulLog (levelLaw P Y p q y)

-- The weights of a cell and its outcomes add up to the weight of the cell.
private theorem sum_pairMass {C : Type*} [DecidableEq C] (P : Ω → ℝ) (G : Ω → C) (Y : Ω → A)
    (c : C) : ∑ y, cellMass P (fun ω => (G ω, Y ω)) (c, y) = cellMass P G c := by
  simp only [pairMass]
  exact sum_fiberwise _ _ _

-- A weighted sum over the cases is a sum over the cells and the outcomes.
private theorem sum_cells (P : Ω → ℝ) (Y : Ω → A) {C : Type*} [DecidableEq C] (G : Ω → C)
    (F : C → A → ℝ) : ∑ ω, P ω * F (G ω) (Y ω) =
      ∑ c ∈ univ.image G, ∑ y, cellMass P (fun ω => (G ω, Y ω)) (c, y) * F c y := by
  have h := sum_mul_comp_eq_sum_cellMass_mul P
    (fun ω => ((⟨G ω, mem_image_of_mem G (mem_univ ω)⟩ : univ.image G), Y ω))
    (fun x => F x.1 x.2)
  rw [h, Fintype.sum_prod_type,
    ← sum_coe_sort (univ.image G)
      (fun c => ∑ y, cellMass P (fun ω => (G ω, Y ω)) (c, y) * F c y)]
  refine sum_congr rfl fun c _ => sum_congr rfl fun y _ => ?_
  simp only [cellMass, Prod.mk.injEq, Subtype.ext_iff]

-- The weighted entropy of the outcome given the cells of `G`.
private noncomputable def condEnt (P : Ω → ℝ) (Y : Ω → A) {C : Type*} [DecidableEq C]
    (G : Ω → C) : ℝ :=
  ∑ c ∈ univ.image G, cellMass P G c *
    ∑ y, negMulLog (cellMass P (fun ω => (G ω, Y ω)) (c, y) / cellMass P G c)

-- Merging cells never lowers the weighted entropy of the outcome.
private theorem condEnt_le_comp {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (Y : Ω → A) {C C' : Type*}
    [DecidableEq C] [DecidableEq C'] (G : Ω → C) (ψ : C → C') :
    condEnt P Y G ≤ condEnt P Y (fun ω => ψ (G ω)) := by
  have hmaps : ∀ c ∈ univ.image G, ψ c ∈ univ.image (fun ω => ψ (G ω)) := by
    intro c hc
    obtain ⟨ω, -, rfl⟩ := mem_image.1 hc
    exact mem_image_of_mem _ (mem_univ ω)
  unfold condEnt
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun c' _ => ?_
  set S := (univ.image G).filter (fun c => ψ c = c') with hS
  have hm0 : ∀ c, 0 ≤ cellMass P G c := fun c => sum_nonneg fun ω _ => hP ω
  have hm : cellMass P (fun ω => ψ (G ω)) c' = ∑ c ∈ S, cellMass P G c := sum_merge G ψ c' P
  have hmy : ∀ y, cellMass P (fun ω => (ψ (G ω), Y ω)) (c', y) =
      ∑ c ∈ S, cellMass P (fun ω => (G ω, Y ω)) (c, y) := by
    intro y
    rw [pairMass, sum_filter, sum_merge G ψ c' (fun ω => if Y ω = y then P ω else 0)]
    refine sum_congr rfl fun c _ => ?_
    rw [pairMass]
    exact (sum_filter _ _).symm
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have hm0' : 0 ≤ cellMass P (fun ω => ψ (G ω)) c' := sum_nonneg fun ω _ => hP ω
  rcases hm0'.lt_or_eq with hpos | hzero
  · -- Jensen's inequality for the concave function `negMulLog`
    have hw0 : ∀ c ∈ S, 0 ≤ cellMass P G c / cellMass P (fun ω => ψ (G ω)) c' :=
      fun c _ => div_nonneg (hm0 c) hpos.le
    have hw1 : ∑ c ∈ S, cellMass P G c / cellMass P (fun ω => ψ (G ω)) c' = 1 := by
      rw [← sum_div, ← hm, div_self hpos.ne']
    have hmem : ∀ c ∈ S, cellMass P (fun ω => (G ω, Y ω)) (c, y) / cellMass P G c ∈ Set.Ici 0 :=
      fun c _ => div_nonneg (pairMass_le hP G Y c y).1 (hm0 c)
    have hj := concaveOn_negMulLog.le_map_sum hw0 hw1 hmem
    have hmean : ∑ c ∈ S, (cellMass P G c / cellMass P (fun ω => ψ (G ω)) c') •
        (cellMass P (fun ω => (G ω, Y ω)) (c, y) / cellMass P G c) =
          cellMass P (fun ω => (ψ (G ω), Y ω)) (c', y) / cellMass P (fun ω => ψ (G ω)) c' := by
      rw [hmy, sum_div]
      refine sum_congr rfl fun c _ => ?_
      rw [smul_eq_mul, div_mul_eq_mul_div, mass_mul_div hP G Y c y]
    rw [hmean] at hj
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] at hj
    rwa [div_le_iff₀ hpos, mul_comm] at hj
  · have hzero' : ∀ c ∈ S, cellMass P G c = 0 :=
      (sum_eq_zero_iff_of_nonneg fun c _ => hm0 c).1 (hm ▸ hzero.symm)
    rw [← hzero, zero_mul]
    exact (sum_eq_zero fun c hc => by rw [hzero' c hc, zero_mul]).le

-- The calibration formula at a law `q` is the weight of the pair minus `q y` times that of the
-- level.
private theorem calib_formula (P : Ω → ℝ) (Y : Ω → A) (p : Ω → A → ℝ) (q : A → ℝ) (y : A) :
    ∑ ω ∈ univ.filter (fun ω => p ω = q), P ω * ((if Y ω = y then 1 else 0) - q y) =
      cellMass P (fun ω => (p ω, Y ω)) (q, y) - q y * cellMass P p q := by
  rw [pairMass, cellMass, sum_filter (s := univ.filter (fun ω => p ω = q)), mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> ring

/-- **For nonnegative weights and a forecast that gives the outcome a positive probability at every
case of positive weight, the weighted log loss is the calibration term plus the refinement term.**
Let $\Omega$ be a finite set of cases with nonnegative weights $P(\omega)$, $Y(\omega)$ an outcome
in a finite set and $p(\omega)$ a real function on the outcomes such that
$p(\omega)(Y(\omega)) > 0$ whenever $P(\omega) > 0$. With $c_q$ the shares of the outcomes in the
weight of the level set $\{p = q\}$, and sums over the finitely many values $q$ of $p$, the weighted
log loss $\sum_\omega P(\omega) (-\log p(\omega)(Y(\omega)))$ is

$$\sum_q P(p = q) \Bigl(\sum_y c_q(y) \log \frac{c_q(y)}{q(y)} - \sum_y c_q(y) \log c_q(y)\Bigr).$$

For weights of total $1$ the weighted log loss is the mean log loss.

Source: in substance, M. H. DeGroot and S. E. Fienberg, *The comparison and evaluation of
forecasters*, The Statistician 32 (1983), and J. Bröcker, *Reliability, sufficiency, and the
decomposition of proper scores*, Quarterly Journal of the Royal Meteorological Society 135 (2009);
derived here: this weighted finite form. -/
theorem logLoss_eq {P : Ω → ℝ} {Y : Ω → A} {p : Ω → A → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (hpos : ∀ ω, 0 < P ω → 0 < p ω (Y ω)) :
    expectation P (fun ω => -log (p ω (Y ω))) = calibrationTerm P Y p + refinementTerm P Y p := by
  have h := sum_cells P Y p (fun q y => -log (q y))
  simp only [expectation]
  rw [h, calibrationTerm, refinementTerm, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_add, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hmn := mass_mul_div hP p Y q y
  simp only [levelLaw]
  by_cases hc : cellMass P (fun ω => (p ω, Y ω)) (q, y) / cellMass P p q = 0
  · have hn : cellMass P (fun ω => (p ω, Y ω)) (q, y) = 0 := by rw [← hmn, hc, mul_zero]
    rw [hc, hn]
    simp
  · have hn : cellMass P (fun ω => (p ω, Y ω)) (q, y) ≠ 0 := fun h => hc (by rw [h, zero_div])
    obtain ⟨ω, hω, hPω⟩ := exists_pos hP _ _ hn
    simp only [Prod.mk.injEq] at hω
    have hq : 0 < q y := by rw [← hω.1, ← hω.2]; exact hpos ω hPω
    rw [log_div hc hq.ne', negMulLog]
    calc cellMass P (fun ω => (p ω, Y ω)) (q, y) * -log (q y)
        = cellMass P p q * (cellMass P (fun ω => (p ω, Y ω)) (q, y) / cellMass P p q) *
            -log (q y) := by rw [hmn]
      _ = _ := by ring

/-- **For nonnegative weights and a forecast whose values are laws, with a positive probability of
the outcome at every case of positive weight, the recalibrated forecast has the refinement term as
its weighted log loss, so recalibrating lowers the weighted log loss by the calibration term, which
is nonnegative and $0$ exactly when the forecast is calibrated.** Let $\Omega$ be a finite set of
cases with nonnegative weights $P(\omega)$, $Y(\omega)$ an outcome in a finite set and $p(\omega)$ a
law on the outcomes (nonnegative values of sum $1$), such that every case of positive weight gives
its own outcome a positive probability. With $c_q$ the shares of the outcomes in the weight of the
level set $\{p = q\}$:

1. the recalibrated forecast $\omega \mapsto c_{p(\omega)}$ has the weighted log loss
   $\sum_\omega P(\omega) (-\log c_{p(\omega)}(Y(\omega)))$ equal to the refinement term;
2. the weighted log loss of $p$ minus that of the recalibrated forecast is the calibration term;
3. the calibration term is nonnegative;
4. it is $0$ exactly when the forecast is calibrated: for every law $q$ and every outcome $y$,

$$\sum_{\omega : p(\omega) = q} P(\omega) \bigl(\mathbf{1}[Y(\omega) = y] - q(y)\bigr) = 0.$$

At a law $q$ of weight $P(p = q) = 0$, in particular at a law that $p$ never takes, this formula
holds trivially. For weights of total $1$ the weighted log losses are mean log losses.

Source: in substance, M. H. DeGroot and S. E. Fienberg, *The comparison and evaluation of
forecasters*, The Statistician 32 (1983), and J. Bröcker, *Reliability, sufficiency, and the
decomposition of proper scores*, Quarterly Journal of the Royal Meteorological Society 135 (2009);
derived here: this weighted finite form. -/
theorem recalibration {P : Ω → ℝ} {Y : Ω → A} {p : Ω → A → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (hpos : ∀ ω, 0 < P ω → 0 < p ω (Y ω)) (hp0 : ∀ ω y, 0 ≤ p ω y)
    (hp1 : ∀ ω, ∑ y, p ω y = 1) :
    expectation P (fun ω => -log (levelLaw P Y p (p ω) (Y ω))) = refinementTerm P Y p ∧
      expectation P (fun ω => -log (p ω (Y ω))) -
          expectation P (fun ω => -log (levelLaw P Y p (p ω) (Y ω))) = calibrationTerm P Y p ∧
      0 ≤ calibrationTerm P Y p ∧
      (calibrationTerm P Y p = 0 ↔ ∀ (q : A → ℝ) (y : A),
        ∑ ω ∈ univ.filter (fun ω => p ω = q), P ω * ((if Y ω = y then 1 else 0) - q y) = 0) := by
  have hrec : expectation P (fun ω => -log (levelLaw P Y p (p ω) (Y ω))) =
      refinementTerm P Y p := by
    have h := sum_cells P Y p (fun q y => -log (levelLaw P Y p q y))
    simp only [expectation]
    rw [h, refinementTerm]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hmn := mass_mul_div hP p Y q y
    simp only [levelLaw, negMulLog]
    calc cellMass P (fun ω => (p ω, Y ω)) (q, y) *
          -log (cellMass P (fun ω => (p ω, Y ω)) (q, y) / cellMass P p q)
        = cellMass P p q * (cellMass P (fun ω => (p ω, Y ω)) (q, y) / cellMass P p q) *
            -log (cellMass P (fun ω => (p ω, Y ω)) (q, y) / cellMass P p q) := by rw [hmn]
      _ = _ := by ring
  have hterm : ∀ q ∈ univ.image p,
      0 ≤ cellMass P p q * ∑ y, levelLaw P Y p q y * log (levelLaw P Y p q y / q y) ∧
        (cellMass P p q * ∑ y, levelLaw P Y p q y * log (levelLaw P Y p q y / q y) = 0 ↔
          ∀ y, cellMass P (fun ω => (p ω, Y ω)) (q, y) = q y * cellMass P p q) := by
    intro q hq
    obtain ⟨ω₀, -, rfl⟩ := mem_image.1 hq
    have hm0 : 0 ≤ cellMass P p (p ω₀) := sum_nonneg fun ω _ => hP ω
    rcases hm0.lt_or_eq with hm | hm
    · have hc0 : ∀ y, 0 ≤ levelLaw P Y p (p ω₀) y :=
        fun y => div_nonneg (pairMass_le hP p Y _ y).1 hm.le
      have hs : ∀ y, p ω₀ y = 0 → levelLaw P Y p (p ω₀) y = 0 := by
        intro y hy
        by_contra hne
        have hn : cellMass P (fun ω => (p ω, Y ω)) (p ω₀, y) ≠ 0 :=
          fun h => hne (by rw [levelLaw, h, zero_div])
        obtain ⟨ω, hω, hPω⟩ := exists_pos hP _ _ hn
        simp only [Prod.mk.injEq] at hω
        have := hpos ω hPω
        rw [hω.1, hω.2, hy] at this
        exact lt_irrefl _ this
      have hsum : ∑ y, levelLaw P Y p (p ω₀) y = ∑ y, p ω₀ y := by
        rw [hp1]
        simp only [levelLaw]
        rw [← sum_div, sum_pairMass, div_self hm.ne']
      have g := Real.sum_mul_log_div_nonneg_eq_zero_iff (levelLaw P Y p (p ω₀)) (p ω₀) hc0
        (hp0 ω₀) hs hsum
      refine ⟨mul_nonneg hm.le g.1, ?_⟩
      rw [mul_eq_zero, or_iff_right hm.ne', g.2]
      refine forall_congr' fun y => ?_
      rw [levelLaw, div_eq_iff hm.ne']
    · rw [← hm, zero_mul]
      refine ⟨le_rfl, iff_of_true rfl fun y => ?_⟩
      have h2 := pairMass_le hP p Y (p ω₀) y
      rw [← hm] at h2
      rw [le_antisymm h2.2 h2.1, mul_zero]
  have hcal := logLoss_eq hP hpos
  refine ⟨hrec, by rw [hcal, hrec]; ring, sum_nonneg fun q hq => (hterm q hq).1, ?_⟩
  rw [calibrationTerm, sum_eq_zero_iff_of_nonneg fun q hq => (hterm q hq).1]
  constructor
  · intro h q y
    rw [calib_formula]
    by_cases hq : q ∈ univ.image p
    · rw [((hterm q hq).2.1 (h q hq)) y, sub_self]
    · have hnone : ∀ ω, p ω ≠ q := fun ω hω => hq (mem_image.2 ⟨ω, mem_univ ω, hω⟩)
      have h1 : cellMass P p q = 0 := sum_eq_zero fun ω hω => absurd (mem_filter.1 hω).2 (hnone ω)
      have h2 := pairMass_le hP p Y q y
      rw [h1] at h2 ⊢
      rw [le_antisymm h2.2 h2.1, mul_zero, sub_zero]
  · intro h q hq
    refine (hterm q hq).2.2 fun y => ?_
    have := h q y
    rw [calib_formula, sub_eq_zero] at this
    exact this

/-- **For nonnegative weights of total $1$ and a map $p$ that is a function of an input $X$, for
instance such a forecast, the refinement term lies between the conditional entropy of the outcome
given $X$ and the entropy of the outcome.** Let $\Omega$ be a finite set of cases with nonnegative
weights $P(\omega)$ of total $1$, $Y(\omega)$ an outcome in a finite set, $X(\omega)$ an input in a
finite set and $p = \varphi(X)$ a real function on the outcomes that depends on the case only
through $X$. Then, in nats, with $P(X = x, Y = y)$ the weight of the cases with input $x$ and
outcome $y$ and $r(x, y) = P(X = x, Y = y) / P(X = x)$, the conditional entropy of $Y$ given $X$,

$$-\sum_x P(X = x) \sum_y r(x, y) \log r(x, y),$$

is at most the refinement term, which is at most $-\sum_y P(Y = y) \log P(Y = y)$.

Source: in substance, M. H. DeGroot and S. E. Fienberg, *The comparison and evaluation of
forecasters*, The Statistician 32 (1983), and J. Bröcker, *Reliability, sufficiency, and the
decomposition of proper scores*, Quarterly Journal of the Royal Meteorological Society 135 (2009);
derived here: this weighted finite form. -/
theorem refinement_bounds {P : Ω → ℝ} {Y : Ω → A} {p : Ω → A → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    (hP1 : ∑ ω, P ω = 1) {I : Type*} [Fintype I] [DecidableEq I] (X : Ω → I) (φ : I → A → ℝ)
    (hX : ∀ ω, p ω = φ (X ω)) :
    ∑ x, cellMass P X x *
          ∑ y, negMulLog (cellMass P (fun ω => (X ω, Y ω)) (x, y) / cellMass P X x) ≤
        refinementTerm P Y p ∧
      refinementTerm P Y p ≤ ∑ y, negMulLog (cellMass P Y y) := by
  have href : refinementTerm P Y p = condEnt P Y p := rfl
  constructor
  · have h1 : ∑ x, cellMass P X x *
        ∑ y, negMulLog (cellMass P (fun ω => (X ω, Y ω)) (x, y) / cellMass P X x) =
          condEnt P Y X := by
      unfold condEnt
      symm
      refine sum_subset (subset_univ _) fun x _ hx => ?_
      have h0 : cellMass P X x = 0 := sum_eq_zero fun ω hω =>
        absurd (mem_image.2 ⟨ω, mem_univ ω, (mem_filter.1 hω).2⟩) hx
      rw [h0, zero_mul]
    rw [h1, href, show p = fun ω => φ (X ω) from funext hX]
    exact condEnt_le_comp hP Y X φ
  · have hne : (univ : Finset Ω).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at hP1
      exact zero_ne_one hP1
    have h2 : condEnt P Y (fun _ : Ω => ()) = ∑ y, negMulLog (cellMass P Y y) := by
      unfold condEnt
      rw [image_const hne, sum_singleton]
      have hm : cellMass P (fun _ : Ω => ()) () = 1 := by simp [cellMass, hP1]
      have hmy : ∀ y, cellMass P (fun ω => ((), Y ω)) ((), y) = cellMass P Y y := by
        intro y
        simp [cellMass]
      simp only [hm, hmy, div_one, one_mul]
    rw [href, ← h2]
    exact condEnt_le_comp hP Y p (fun _ => ())

end MathlibExt.Probability.Statistics.LogScoreDecomposition
