/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.HockeyStick
public import MathlibExt.InformationTheory.HockeyStickDivergence
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Events, data processing and composition for the hockey-stick divergence

For probability mass functions on a countable type whose singletons are measurable, this module
characterizes the hockey-stick divergence `hockeyStick p q c` by events and proves its data
processing and composition inequalities for Markov kernels `X → PMF Y`.

* `hockeyStick_events_dataProcessing_composition`: for factors at least `1`, the divergence is the
  largest value of `p(S) - c q(S)` over events `S`, attained at `{x | c q(x) < p(x)}`; a mechanism
  with countable outputs is `(ε, δ)`-differentially private exactly when the divergence at the
  factor `e^ε` between the output laws of neighbours is at most `δ`; output laws under one kernel
  have divergence no greater than that of the input laws; and under two kernels the factors
  multiply while the second-stage bound adds.

The event characterization rests on `measure_sub_mul_measure_le_tsum` and
`measure_sub_mul_measure_setOf_lt_eq_tsum` (`CSLibExt/Crypto/Privacy/HockeyStick.lean`), and the
differential-privacy form on `differentiallyPrivate_iff_tsum_sub_le`.

## References

* [G. Barthe and F. Olmedo, *Beyond Differential Privacy: Composition Theorems and Relational
  Logic for f-divergences between Probabilistic Programs* (§3.1, Proposition 2; §3.2,
  Proposition 3 and Theorem 1)][barthe2013beyond].
* [B. Balle, G. Barthe and M. Gaboardi, *Privacy Amplification by Subsampling: Tight Analyses via
  Couplings and Divergences* (§2, equation (2); §3, Theorem 1)][balle2018subsampling].
* [C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*
  (Definition 2.4)][dwork2014algorithmic].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Cslib.Crypto.Privacy

open MathlibExt.InformationTheory.HockeyStickDivergence

-- The difference of two sums in `ℝ≥0∞` is at most the sum of the truncated differences.
private theorem tsum_sub_tsum_le {ι : Type*} (f g : ι → ℝ≥0∞) :
    ∑' i, f i - ∑' i, g i ≤ ∑' i, (f i - g i) := by
  rw [tsub_le_iff_right, ← tsum_add]
  exact tsum_le_tsum fun _ ↦ le_tsub_add

-- The excess sum behind `hockeyStick` is finite.
private theorem excess_ne_top {X : Type*} (p q : PMF X) (c : ℝ≥0) :
    ∑' x, (p x - (c : ℝ≥0∞) * q x) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (p.tsum_coe ▸ tsum_le_tsum fun _ ↦ tsub_le_self)

-- Data processing for the excess sum.
private theorem excess_bind_le {X Y : Type*} (p q : PMF X) (K : X → PMF Y) (c : ℝ≥0) :
    ∑' y, (p.bind K y - (c : ℝ≥0∞) * q.bind K y) ≤ ∑' x, (p x - (c : ℝ≥0∞) * q x) := by
  calc ∑' y, (p.bind K y - (c : ℝ≥0∞) * q.bind K y)
      ≤ ∑' y, ∑' x, (p x - (c : ℝ≥0∞) * q x) * K x y := by
        refine tsum_le_tsum fun y ↦ ?_
        rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
        refine (tsum_sub_tsum_le _ _).trans (tsum_le_tsum fun x ↦ ?_)
        rw [ENNReal.sub_mul fun _ _ ↦ (K x).apply_ne_top y, mul_assoc]
    _ = ∑' x, (p x - (c : ℝ≥0∞) * q x) := by
        rw [tsum_comm]
        refine tsum_congr fun x ↦ ?_
        rw [ENNReal.tsum_mul_left, (K x).tsum_coe, mul_one]

-- The pointwise step of composition: with `a = p x` and `b = c₁ q x`.
private theorem mul_sub_mul_le (a b k l c₂ : ℝ≥0∞) (ha : a ≠ ∞) :
    a * k - c₂ * b * l ≤ (a - b) * k + a * (k - c₂ * l) := by
  rcases le_total a b with hab | hba
  · calc a * k - c₂ * b * l ≤ a * k - a * (c₂ * l) := by
          refine tsub_le_tsub_left ?_ _
          rw [mul_comm c₂ b, mul_assoc]
          gcongr
      _ = a * (k - c₂ * l) := (ENNReal.mul_sub fun _ _ ↦ ha).symm
      _ ≤ (a - b) * k + a * (k - c₂ * l) := le_add_self
  · rw [tsub_le_iff_right]
    calc a * k = (a - b) * k + b * k := by rw [← add_mul, tsub_add_cancel_of_le hba]
      _ ≤ (a - b) * k + (b * (k - c₂ * l) + c₂ * b * l) := by
          gcongr
          rw [mul_comm c₂ b, mul_assoc, ← mul_add]
          gcongr
          exact le_tsub_add
      _ ≤ (a - b) * k + a * (k - c₂ * l) + c₂ * b * l := by
          rw [← add_assoc]
          gcongr

-- Composition for the excess sum.
private theorem excess_bind_bind_le {X Y : Type*} (p q : PMF X) (K L : X → PMF Y)
    (c₁ c₂ : ℝ≥0) (δ₂ : ℝ≥0∞) (h : ∀ x, ∑' y, (K x y - (c₂ : ℝ≥0∞) * L x y) ≤ δ₂) :
    ∑' y, (p.bind K y - ((c₁ * c₂ : ℝ≥0) : ℝ≥0∞) * q.bind L y) ≤
      ∑' x, (p x - (c₁ : ℝ≥0∞) * q x) + δ₂ := by
  calc ∑' y, (p.bind K y - ((c₁ * c₂ : ℝ≥0) : ℝ≥0∞) * q.bind L y)
      ≤ ∑' y, ∑' x, ((p x - (c₁ : ℝ≥0∞) * q x) * K x y + p x * (K x y - c₂ * L x y)) := by
        refine tsum_le_tsum fun y ↦ ?_
        rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
        refine (tsum_sub_tsum_le _ _).trans (tsum_le_tsum fun x ↦ ?_)
        have := mul_sub_mul_le (p x) (c₁ * q x) (K x y) (L x y) c₂ (p.apply_ne_top x)
        rw [ENNReal.coe_mul]
        convert this using 2
        ring
    _ = ∑' x, ((p x - (c₁ : ℝ≥0∞) * q x) + p x * ∑' y, (K x y - c₂ * L x y)) := by
        rw [tsum_comm]
        refine tsum_congr fun x ↦ ?_
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, (K x).tsum_coe,
          mul_one]
    _ ≤ ∑' x, ((p x - (c₁ : ℝ≥0∞) * q x) + p x * δ₂) :=
        tsum_le_tsum fun x ↦ by gcongr; exact h x
    _ = ∑' x, (p x - (c₁ : ℝ≥0∞) * q x) + δ₂ := by
        rw [tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]

-- The singleton masses of the measure of a PMF are its atom masses.
omit [Countable X] in
private theorem excess_toMeasure (p q : PMF X) (c : ℝ≥0) :
    ∑' x, (p.toMeasure {x} - (c : ℝ≥0∞) * q.toMeasure {x}) =
      ∑' x, (p x - (c : ℝ≥0∞) * q x) := by
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- **Event characterization, data processing and composition of the hockey-stick divergence.**
Let $X$ be a countable type whose singletons are measurable, so that every subset of $X$ is an
event, and let $Y$ be any type. For PMFs $p, q$ on $X$, $p(S)$ is the probability of an event $S$
and $E_c(p \| q) = \sum_x \max(p(x) - c\,q(x), 0)$ is `hockeyStick p q c`. For a Markov kernel
$K : X \to \mathrm{PMF}(Y)$, $pK = \sum_x p(x) K(x)$ is the output law `p.bind K`.

1. (Events) For PMFs $p, q$ on $X$ and a real $c \ge 1$: $p(S) - c\,q(S) \le E_c(p \| q)$ for
   every $S \subseteq X$, with equality for $S = \{x : c\,q(x) < p(x)\}$, so $E_c(p \| q)$ is the
   maximum of $p(S) - c\,q(S)$ over all events $S$. For every real $\delta \ge 0$,
   $p(S) \le c\,q(S) + \delta$ holds for every $S \subseteq X$ if and only if
   $E_c(p \| q) \le \delta$.
2. (Differential privacy) Let $\mathrm{Adj}$ be a relation on a type $D$, $M : D \to
   \mathrm{PMF}(X)$ a mechanism, $\varepsilon$ real and $\delta \ge 0$ real. Then $M$ is
   $(\varepsilon, \delta)$-differentially private with respect to $\mathrm{Adj}$ (as
   `DifferentiallyPrivate` states for the measures of $M(d)$) if and only if
   $E_{e^\varepsilon}(M(d) \| M(d')) \le \delta$ for all $d, d'$ with $\mathrm{Adj}(d, d')$.
3. (Data processing) For PMFs $p, q$ on $X$, every Markov kernel $K$ and every real $c \ge 1$,
   $E_c(pK \| qK) \le E_c(p \| q)$.
4. (Composition) For PMFs $p, q$ on $X$, Markov kernels $K, L : X \to \mathrm{PMF}(Y)$, reals
   $c_1, c_2 \ge 1$ and a real $\delta_2$ with $E_{c_2}(K(x) \| L(x)) \le \delta_2$ for every
   $x \in X$, $E_{c_1 c_2}(pK \| qL) \le E_{c_1}(p \| q) + \delta_2$.

The bounds $c, c_1, c_2 \ge 1$ and, in item 1, $\delta \ge 0$ are the ranges in which the
sources state these results. Item 2 extends the definition of Balle, Barthe and Gaboardi (§2) in
three ways, all choices of this statement: they take a symmetric neighbouring relation, while
$\mathrm{Adj}$ here is any relation and the event bound is required for each ordered pair $(d, d')$
with $\mathrm{Adj}(d, d')$; they take $\varepsilon \ge 0$, while item 2 allows every real
$\varepsilon$; and they take $\delta \in [0, 1]$, while item 2 allows every real $\delta \ge 0$.
The attaining event in item 1 is derived here.

Sources:
- [G. Barthe and F. Olmedo, *Beyond Differential Privacy: Composition Theorems and Relational
  Logic for f-divergences between Probabilistic Programs* (ICALP 2013, LNCS 7966; §3.1, the
  α-distance and Proposition 2; §3.2, Proposition 3 and Theorem 1)][barthe2013beyond], for
  distributions on discrete sets and factors at least $1$: §3.1 defines the α-distance as the
  maximum over events of $\max(p(E) - \alpha\,q(E), 0)$ and restates
  $(\varepsilon, \delta)$-differential privacy as a bound on it at $\alpha = e^\varepsilon$
  (items 1 and 2); Proposition 2 identifies it with the f-divergence of $t \mapsto \max(t -
  \alpha, 0)$, which under the paper's conventions is the sum $E_\alpha(p \| q)$ (item 1);
  Proposition 3 is the data processing inequality for f-divergences (item 3, with
  Proposition 2); Theorem 1 is item 4 with the maximum over $x$ of the second-stage divergences.
- [B. Balle, G. Barthe and M. Gaboardi, *Privacy Amplification by Subsampling: Tight Analyses via
  Couplings and Divergences* (NeurIPS 31, 2018; arXiv:1807.01647v2, §2, equation (2); §3,
  Theorem 1)][balle2018subsampling], for factors at least $1$: equation (2) equates the supremum
  over events with the sum for discrete spaces (item 1), and Theorem 1, credited there to Barthe
  and Olmedo, is the differential-privacy characterization (item 2).
- [C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy* (Foundations and
  Trends in Theoretical Computer Science 9, 2014; Definition 2.4)][dwork2014algorithmic], the
  definition of $(\varepsilon, \delta)$-differential privacy by events (item 2).
- P. Kairouz, S. Oh and P. Viswanath, *The Composition Theorem for Differential Privacy*, IEEE
  Transactions on Information Theory 63(6), 2017 (not read; unverified); its arXiv version
  [arXiv:1311.0776v4 (Theorem 2.1)][kairouz2015composition] characterizes
  $(\varepsilon, \delta)$-differential privacy by the error probabilities of tests over all
  rejection regions, rather than by the divergence of item 2. -/
theorem hockeyStick_events_dataProcessing_composition :
    (∀ (p q : PMF X) (c : ℝ≥0) (_hc : 1 ≤ c),
      (∀ S : Set X, p.toMeasure.real S - c * q.toMeasure.real S ≤ hockeyStick p q c) ∧
      p.toMeasure.real {x | (c : ℝ≥0∞) * q x < p x} -
          c * q.toMeasure.real {x | (c : ℝ≥0∞) * q x < p x} = hockeyStick p q c ∧
      ∀ (δ : ℝ) (_hδ : 0 ≤ δ),
        ((∀ S : Set X, p.toMeasure.real S ≤ c * q.toMeasure.real S + δ) ↔
          hockeyStick p q c ≤ δ)) ∧
    (∀ {D : Type*} (Adj : D → D → Prop) (M : D → PMF X) (ε δ : ℝ), 0 ≤ δ →
      (DifferentiallyPrivate Adj (fun d ↦ (M d).toMeasure) ε (ENNReal.ofReal δ) ↔
        ∀ ⦃d d' : D⦄, Adj d d' → hockeyStick (M d) (M d') (Real.exp ε).toNNReal ≤ δ)) ∧
    (∀ (p q : PMF X) (K : X → PMF Y) (c : ℝ≥0) (_hc : 1 ≤ c),
      hockeyStick (p.bind K) (q.bind K) c ≤ hockeyStick p q c) ∧
    (∀ (p q : PMF X) (K L : X → PMF Y) (c₁ c₂ : ℝ≥0) (δ₂ : ℝ) (_hc₁ : 1 ≤ c₁)
      (_hc₂ : 1 ≤ c₂),
      (∀ x, hockeyStick (K x) (L x) c₂ ≤ δ₂) →
      hockeyStick (p.bind K) (q.bind L) (c₁ * c₂) ≤ hockeyStick p q c₁ + δ₂) := by
  -- Events: every event's excess is at most the divergence, with equality on the excess set.
  have hle (p q : PMF X) (c : ℝ≥0) (S : Set X) :
      p.toMeasure.real S - c * q.toMeasure.real S ≤ hockeyStick p q c := by
    have h := measure_sub_mul_measure_le_tsum p.toMeasure q.toMeasure c S
    rw [excess_toMeasure] at h
    calc p.toMeasure.real S - c * q.toMeasure.real S
        = (p.toMeasure S).toReal - ((c : ℝ≥0∞) * q.toMeasure S).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def, measureReal_def]
      _ ≤ (p.toMeasure S - (c : ℝ≥0∞) * q.toMeasure S).toReal :=
          ENNReal.le_toReal_sub (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      _ ≤ hockeyStick p q c := ENNReal.toReal_mono (excess_ne_top p q c) h
  have heq (p q : PMF X) (c : ℝ≥0) :
      p.toMeasure.real {x | (c : ℝ≥0∞) * q x < p x} -
          c * q.toMeasure.real {x | (c : ℝ≥0∞) * q x < p x} = hockeyStick p q c := by
    have hA : {x | (c : ℝ≥0∞) * q x < p x} =
        {x | (c : ℝ≥0∞) * q.toMeasure {x} < p.toMeasure {x}} := by
      simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have h := measure_sub_mul_measure_setOf_lt_eq_tsum p.toMeasure q.toMeasure
      (γ := (c : ℝ≥0∞)) ENNReal.coe_ne_top
    rw [← hA, excess_toMeasure] at h
    set A := {x | (c : ℝ≥0∞) * q x < p x}
    have hcA : (c : ℝ≥0∞) * q.toMeasure A ≤ p.toMeasure A := by
      rw [p.toMeasure_apply_eq_tsum, q.toMeasure_apply_eq_tsum, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun x ↦ ?_
      by_cases hx : x ∈ A
      · simpa only [Set.indicator_of_mem hx] using (show (c : ℝ≥0∞) * q x < p x from hx).le
      · simp only [Set.indicator_of_notMem hx, mul_zero, le_refl]
    rw [hockeyStick, ← h, ENNReal.toReal_sub_of_le hcA (measure_ne_top _ _),
      ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def, measureReal_def]
  refine ⟨fun p q c _ ↦ ⟨hle p q c, heq p q c, fun δ _ ↦ ⟨fun h ↦ ?_, fun h S ↦ ?_⟩⟩,
    fun Adj M ε δ hδ ↦ ?_, fun p q K c _ ↦ ?_, fun p q K L c₁ c₂ δ₂ _ _ h ↦ ?_⟩
  · have := h {x | (c : ℝ≥0∞) * q x < p x}
    rw [← heq p q c]
    linarith
  · linarith [hle p q c S]
  · -- Differential privacy: main's characterization through the excess sums.
    rw [differentiallyPrivate_iff_tsum_sub_le]
    refine forall₂_congr fun d d' ↦ imp_congr_right fun _ ↦ ?_
    have hexp : ENNReal.ofReal (Real.exp ε) = (((Real.exp ε).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hexp, excess_toMeasure, hockeyStick,
      ENNReal.le_ofReal_iff_toReal_le (excess_ne_top _ _ _) hδ]
  · exact ENNReal.toReal_mono (excess_ne_top p q c) (excess_bind_le p q K c)
  · -- Composition: `δ₂ ≥ 0` because the divergence of `K x` from `L x` is nonnegative.
    obtain ⟨x₀, -⟩ := p.support_nonempty
    have hδ₂ : 0 ≤ δ₂ := (hockeyStick_mem_Icc (K x₀) (L x₀) c₂).1.trans (h x₀)
    have h' (x : X) : ∑' y, (K x y - (c₂ : ℝ≥0∞) * L x y) ≤ ENNReal.ofReal δ₂ :=
      (ENNReal.le_ofReal_iff_toReal_le (excess_ne_top _ _ _) hδ₂).mpr (h x)
    have := excess_bind_bind_le p q K L c₁ c₂ _ h'
    calc hockeyStick (p.bind K) (q.bind L) (c₁ * c₂)
        ≤ (∑' x, (p x - (c₁ : ℝ≥0∞) * q x) + ENNReal.ofReal δ₂).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨excess_ne_top p q c₁,
            ENNReal.ofReal_ne_top⟩) this
      _ = hockeyStick p q c₁ + δ₂ := by
          rw [ENNReal.toReal_add (excess_ne_top p q c₁) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hδ₂, hockeyStick]

end Cslib.Crypto.Privacy
