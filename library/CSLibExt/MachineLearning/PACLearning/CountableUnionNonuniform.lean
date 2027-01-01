/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.FundamentalTheorem
public import CSLibExt.MachineLearning.PACLearning.RiskBridge
public import CSLibExt.MachineLearning.PACLearning.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Countable unions of uniformly convergent classes and countable classes are nonuniformly learnable

A class of hypotheses with a loss $L$ has the uniform convergence rate $\varepsilon(m, \delta)$
over a family $\mathcal D$ of probability laws (`HasUniformConvergenceRate`) if, for every law
$D \in \mathcal D$, every sample size $m \ge 1$ and every $\delta > 0$, a sample of $m$
independent draws from $D$ is $\varepsilon(m, \delta)$-representative (`IsRepresentative`) with
probability at least $1 - \delta$.

Let $C_0, C_1, \dots$ be classes of hypotheses with rates $\varepsilon_n$ over $\mathcal D$, let
$w_n > 0$ be summable weights with $\sum_n w_n \le 1$, let $D \in \mathcal D$, $m \ge 1$,
$\delta > 0$ and $\eta \ge 0$, and write $\mathrm{pen}_n = \varepsilon_n(m, w_n \delta)$. A rule
that picks, on each sample $S$, a pair $(j, g)$ with $g \in C_j$ whose penalized empirical risk
$L_S(g) + \mathrm{pen}_j$ is at most $\eta$ above that of every such pair is an
$\eta$-approximate structural risk minimizer.

* With probability at least $1 - \delta$, such a rule satisfies
  $L_D(g) \le L_D(h) + 2\,\mathrm{pen}_n + \eta$ for every $n$ and every $h \in C_n$
  (`risk_le_add_two_mul_add_of_isSRM`): the weighted union bound makes the sample
  $\mathrm{pen}_n$-representative for every $C_n$ at once.
* If all losses are bounded below by one constant, the rates are nonnegative and the union is
  nonempty, an $\eta$-approximate minimizer exists on every sample for every $\eta > 0$
  (`exists_isApproxSRM`); an exact one need not exist.
* If moreover $\varepsilon_n(m, \delta) \to 0$ as $m \to \infty$ for every $n$ and $\delta > 0$,
  there is one learner $A$ with values in the union such that for every $n$, every $h \in C_n$,
  every accuracy $\varepsilon > 0$ and every confidence $\delta > 0$ there is a sample size $M$ with
  $L_D(A(S)) \le L_D(h) + \varepsilon$ outside an event of outer probability at most $\delta$, for
  every $m \ge \max(M, 1)$ and every law $D \in \mathcal D$ (`exists_nonuniform_learner`): the union
  is nonuniformly learnable.
* A single hypothesis with a measurable loss in $[0, 1]$ has the Hoeffding rate
  $\sqrt{\log(2/\delta)/(2m)}$ over all laws (`hasUniformConvergenceRate_singleton`), so every
  countable class $\{f_0, f_1, \dots\}$ of classifiers with measurable misclassification sets is
  nonuniformly learnable over all laws. The least index of an approximate minimizer is a
  measurable function of the sample, so the event of success is measurable here
  (`exists_nonuniform_learner_of_seq`). The indicators of the finite subsets of $\mathbb{N}$ form
  such a class with infinite VC dimension, which is therefore not PAC learnable
  (`exists_seq_not_hasFiniteVCDim`).

The learner uses, at sample size $m$, an approximate structural risk minimizer with confidence
and slack $1/(k + 1)$, where $k = k(m)$ is the largest $k \le m$ such that
$\varepsilon_l(m, w_l/(k + 1)) \le 1/(k + 1)$ for every $l \le k$, and $0$ if there is none. For
each $K$ the index $K$ qualifies at every large $m$, so $k(m) \to \infty$, and for $h \in C_n$ and
every $m$ from some size on the bound gives the excess $3/(k(m) + 1)$ with probability at least
$1 - 1/(k(m) + 1)$, whatever the law, with no monotonicity of the rates.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open CSLibExt.MachineLearning.GeneralizationBounds (empiricalRisk risk measurable_empiricalRisk
  measureReal_exists_abs_empiricalRisk_sub_risk_ge_le)
open scoped ENNReal Topology

namespace Cslib.MachineLearning.PACLearning

variable {Z 𝓗 : Type*} [MeasurableSpace Z]

/-- **A loss $L$ on a class $H$ has the uniform convergence rate $\varepsilon(m, \delta)$ over a
family $\mathcal D$ of laws if, for every probability law $D \in \mathcal D$, every sample size
$m \ge 1$ and every $\delta > 0$, the set of $\varepsilon(m, \delta)$-representative samples of
size $m$ is measurable and has probability at least $1 - \delta$ under $m$ independent draws from
$D$.** Unlike a uniform convergence bound, which gives a sample size for an accuracy, the rate
gives an accuracy for each sample size. A sample is $\varepsilon$-representative if every loss of
the class is integrable under $D$ and its empirical risk is within $\varepsilon$ of its risk.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press (2014). -/
def HasUniformConvergenceRate {H : Type*} (L : H → Z → ℝ) (𝒟 : Set (Measure Z))
    (ε : ℕ → ℝ → ℝ) : Prop :=
  ∀ (D : Measure Z) [IsProbabilityMeasure D], D ∈ 𝒟 → ∀ (m : ℕ) [NeZero m] (δ : ℝ), 0 < δ →
    MeasurableSet {S : Fin m → Z | IsRepresentative L D S (ε m δ)} ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
        {S : Fin m → Z | IsRepresentative L D S (ε m δ)}

/-- **Structural risk minimization bound: let $C_0, C_1, \dots$ be classes of hypotheses, the loss
$L$ on each $C_n$ having the uniform convergence rate $\varepsilon_n$ over a family $\mathcal D$
of laws, let $w_n > 0$ be summable weights with $\sum_n w_n \le 1$, let $D \in \mathcal D$ be a
probability law, $m \ge 1$, $\delta > 0$ and $\eta \in \mathbb{R}$, and let $A$ map each sample $S$
of size $m$ to a pair $(j, g)$ with $g \in C_j$ and
$L_S(g) + \varepsilon_j(m, w_j\delta) \le L_S(h) + \varepsilon_n(m, w_n\delta) + \eta$ for every
$n$ and every $h \in C_n$. Then outside an event of outer probability at most $\delta$ under $m$
independent draws from $D$, $L_D(g) \le L_D(h) + 2\varepsilon_n(m, w_n\delta) + \eta$ for every
$n$ and every $h \in C_n$.** Here $L_D$ is the risk and $L_S$ the empirical risk; $\eta = 0$ is
exact minimization.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem risk_le_add_two_mul_add_of_isSRM (L : 𝓗 → Z → ℝ) (𝒟 : Set (Measure Z)) (C : ℕ → Set 𝓗)
    (ε : ℕ → ℕ → ℝ → ℝ) (hC : ∀ n, HasUniformConvergenceRate (fun h : C n ↦ L h) 𝒟 (ε n))
    (w : ℕ → ℝ) (hw0 : ∀ n, 0 < w n) (hws : Summable w) (hw1 : ∑' n, w n ≤ 1)
    (D : Measure Z) [IsProbabilityMeasure D] (hD : D ∈ 𝒟) (m : ℕ) [NeZero m] {δ : ℝ}
    (hδ : 0 < δ) {η : ℝ} (A : (Fin m → Z) → ℕ × 𝓗)
    (hA : ∀ S, (A S).2 ∈ C (A S).1 ∧ ∀ n, ∀ h ∈ C n,
      empiricalRisk L S (A S).2 + ε (A S).1 m (w (A S).1 * δ) ≤
        empiricalRisk L S h + ε n m (w n * δ) + η) :
    (Measure.pi fun _ : Fin m ↦ D) {S | ¬ ∀ n, ∀ h ∈ C n,
      risk L D (A S).2 ≤ risk L D h + 2 * ε n m (w n * δ) + η} ≤ ENNReal.ofReal δ := by
  set Pm := Measure.pi fun _ : Fin m ↦ D with hPm
  set G : ℕ → Set (Fin m → Z) := fun n ↦
    {S | IsRepresentative (fun h : C n ↦ L h) D S (ε n m (w n * δ))} with hG
  -- Each class fails to be representative with probability at most `w n * δ`.
  have hbad : ∀ n, Pm (G n)ᶜ ≤ ENNReal.ofReal (w n * δ) := fun n ↦ by
    obtain ⟨hmeas, hprob⟩ := hC n D hD m (w n * δ) (mul_pos (hw0 n) hδ)
    have hc : Pm.real (G n)ᶜ ≤ w n * δ := by
      rw [probReal_compl_eq_one_sub hmeas]
      linarith
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hc
  -- On the event where every class is representative, the bound holds.
  have hsub : {S | ¬ ∀ n, ∀ h ∈ C n,
      risk L D (A S).2 ≤ risk L D h + 2 * ε n m (w n * δ) + η} ⊆
      ⋃ n, (G n)ᶜ := by
    intro S hS
    by_contra hall
    simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hall
    apply hS
    intro n h hh
    obtain ⟨hg, hmin⟩ := hA S
    have h1 := (abs_le.1 ((hall (A S).1 ⟨(A S).2, hg⟩).2)).1
    have h2 := (abs_le.1 ((hall n ⟨h, hh⟩).2)).2
    have h3 := hmin n h hh
    change -ε (A S).1 m (w (A S).1 * δ) ≤ empiricalRisk L S (A S).2 - risk L D (A S).2 at h1
    change empiricalRisk L S h - risk L D h ≤ ε n m (w n * δ) at h2
    linarith
  calc Pm {S | ¬ ∀ n, ∀ h ∈ C n, risk L D (A S).2 ≤ risk L D h + 2 * ε n m (w n * δ) + η}
      ≤ Pm (⋃ n, (G n)ᶜ) := measure_mono hsub
    _ ≤ ∑' n, Pm (G n)ᶜ := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (w n * δ) := tsum_le_tsum hbad
    _ = ENNReal.ofReal (∑' n, w n * δ) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (mul_pos (hw0 n) hδ).le)
          (hws.mul_right δ)).symm
    _ ≤ ENNReal.ofReal δ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_right]
        nlinarith

omit [MeasurableSpace Z] in
/-- **Approximate structural risk minimizers exist: for classes $C_0, C_1, \dots$ of hypotheses, not
all empty, a loss $L$ bounded below by $b$, rates $\varepsilon_n \ge 0$, weights $w_n$, a sample
$S$ of size $m \ge 1$, $\delta \in \mathbb{R}$ and $\eta > 0$, there is a pair $(j, g)$ with
$g \in C_j$ and
$L_S(g) + \varepsilon_j(m, w_j\delta) \le L_S(h) + \varepsilon_n(m, w_n\delta) + \eta$ for every
$n$ and every $h \in C_n$.** Here $L_S$ is the empirical risk; an exact minimizer
need not exist, as for losses $0$ and penalties decreasing strictly in $n$.

Source: derived here. -/
theorem exists_isApproxSRM (L : 𝓗 → Z → ℝ) (C : ℕ → Set 𝓗) (ε : ℕ → ℕ → ℝ → ℝ) (w : ℕ → ℝ)
    {b : ℝ} (hb : ∀ h z, b ≤ L h z) (hε0 : ∀ n m δ, 0 ≤ ε n m δ) (hne : ∃ n, (C n).Nonempty)
    {m : ℕ} [NeZero m] (δ : ℝ) {η : ℝ} (hη : 0 < η) (S : Fin m → Z) :
    ∃ p : ℕ × 𝓗, p.2 ∈ C p.1 ∧ ∀ n, ∀ h ∈ C n,
      empiricalRisk L S p.2 + ε p.1 m (w p.1 * δ) ≤ empiricalRisk L S h + ε n m (w n * δ) + η := by
  set T : Set ℝ := {t | ∃ p : ℕ × 𝓗, p.2 ∈ C p.1 ∧
    t = empiricalRisk L S p.2 + ε p.1 m (w p.1 * δ)} with hT
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hemp : ∀ h, b ≤ empiricalRisk L S h := fun h ↦ by
    rw [empiricalRisk, one_div, le_inv_mul_iff₀ hmR]
    calc (m : ℝ) * b = ∑ _j : Fin m, b := by simp
      _ ≤ ∑ j, L h (S j) := Finset.sum_le_sum fun j _ ↦ hb h (S j)
  obtain ⟨n₀, h₀, hh₀⟩ := hne
  have hTne : T.Nonempty := ⟨_, (n₀, h₀), hh₀, rfl⟩
  have hTbdd : BddBelow T :=
    ⟨b, fun t ⟨p, _, ht⟩ ↦ ht ▸ by linarith [hemp p.2, hε0 p.1 m (w p.1 * δ)]⟩
  obtain ⟨t, ⟨p, hp, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hTne (lt_add_of_pos_right (sInf T) hη)
  refine ⟨p, hp, fun n h hh ↦ ?_⟩
  have := csInf_le hTbdd ⟨(n, h), hh, rfl⟩
  linarith

/-- **Hoeffding rate of a single hypothesis: for a hypothesis $h_0$ whose loss $L(h_0, \cdot)$ is
measurable with values in $[0, 1]$, the class $\{h_0\}$ has the uniform convergence rate
$\varepsilon(m, \delta) = \sqrt{\log(2/\delta)/(2m)}$ over all laws.** The square root of a
negative number is $0$, which is the rate for $\delta > 2$.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem hasUniformConvergenceRate_singleton (L : 𝓗 → Z → ℝ) (h₀ : 𝓗) (hL : Measurable (L h₀))
    (h01 : ∀ z, L h₀ z ∈ Set.Icc 0 1) :
    HasUniformConvergenceRate (fun h : ({h₀} : Set 𝓗) ↦ L h) Set.univ
      (fun m δ ↦ √(Real.log (2 / δ) / (2 * m))) := by
  intro D _ _ m _ δ hδ
  set t := √(Real.log (2 / δ) / (2 * m)) with ht
  have hLh : ∀ h : ({h₀} : Set 𝓗), L h = L h₀ := fun h ↦ by rw [Set.mem_singleton_iff.1 h.2]
  have hmeas : ∀ h : ({h₀} : Set 𝓗), Measurable (L h) := fun h ↦ by rw [hLh h]; exact hL
  have hE := measurableSet_isRepresentative hmeas D t (m := m)
  refine ⟨hE, ?_⟩
  set Pm := Measure.pi fun _ : Fin m ↦ D with hPm
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hind : iIndepFun (fun j (x : Fin m → Z) ↦ x j) Pm :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have hH := measureReal_exists_abs_empiricalRisk_sub_risk_ge_le (ν := D) (t := t)
    (L := fun h : ({h₀} : Set 𝓗) ↦ L h) hind (fun j ↦ measurable_pi_apply j)
    (fun j ↦ (measurePreserving_eval (fun _ : Fin m ↦ D) j).map_eq) hmeas
    (fun h ↦ Filter.Eventually.of_forall fun z ↦ by rw [hLh h]; exact h01 z)
    (by rw [ht]; exact sqrt_nonneg _) (ℓ := 1)
  -- The Hoeffding bound is at most `δ`.
  have hbound : 2 * (Fintype.card ({h₀} : Set 𝓗) : ℝ) * exp (-2 * m * t ^ 2 / 1 ^ 2) ≤ δ := by
    rw [Set.card_singleton, Nat.cast_one, mul_one, one_pow, div_one]
    rcases le_or_gt δ 2 with hδ2 | hδ2
    · have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
      rw [ht, sq_sqrt (div_nonneg hlog (by positivity)),
        show -2 * (m : ℝ) * (Real.log (2 / δ) / (2 * m)) = -Real.log (2 / δ) by field_simp,
        exp_neg, exp_log (by positivity)]
      field_simp
      rfl
    · have hlog : Real.log (2 / δ) < 0 :=
        Real.log_neg (by positivity) (by rw [div_lt_one hδ]; exact hδ2)
      rw [ht, sqrt_eq_zero'.2 (div_nonpos_of_nonpos_of_nonneg hlog.le (by positivity))]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero,
        mul_one]
      linarith
  -- Every sample outside the Hoeffding event is representative.
  have hsub : {S : Fin m → Z | IsRepresentative (fun h : ({h₀} : Set 𝓗) ↦ L h) D S t}ᶜ ⊆
      {S | ∃ h : ({h₀} : Set 𝓗), t ≤ |empiricalRisk (fun h : ({h₀} : Set 𝓗) ↦ L h) S h -
        risk (fun h : ({h₀} : Set 𝓗) ↦ L h) D h|} := by
    intro S hS
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_exists, not_le] at hnot
    apply hS
    intro h
    refine ⟨?_, (hnot h).le⟩
    change Integrable (L h) D
    rw [hLh h]
    exact Integrable.of_mem_Icc 0 1 hL.aemeasurable (ae_of_all _ h01)
  have h1 := probReal_compl_eq_one_sub hE (μ := Pm)
  have h2 := (measureReal_mono hsub).trans (hH.trans hbound)
  linarith

open scoped Classical in
-- The confidence index at sample size `m`: the largest `k ≤ m` with
-- `ε_l(m, w_l/(k + 1)) ≤ 1/(k + 1)` for every `l ≤ k`, and `0` if there is none.
private noncomputable def confIndex (ε : ℕ → ℕ → ℝ → ℝ) (w : ℕ → ℝ) (m : ℕ) : ℕ :=
  Nat.findGreatest (fun k ↦ ∀ l ≤ k, ε l m (w l * (1 / (k + 1))) ≤ 1 / (k + 1)) m

-- The diagonal argument: a rule that is, at each sample size `m ≥ 1`, an approximate structural
-- risk minimizer with confidence and slack `1/(k + 1)`, where `k` is the confidence index at `m`,
-- competes with every hypothesis of the union at every accuracy and confidence.
private theorem exists_forall_risk_le_of_confIndex (L : 𝓗 → Z → ℝ) (𝒟 : Set (Measure Z))
    (C : ℕ → Set 𝓗) (ε : ℕ → ℕ → ℝ → ℝ)
    (hC : ∀ n, HasUniformConvergenceRate (fun h : C n ↦ L h) 𝒟 (ε n))
    (hlim : ∀ n δ, 0 < δ → Tendsto (fun m ↦ ε n m δ) atTop (𝓝 0))
    (w : ℕ → ℝ) (hw0 : ∀ n, 0 < w n) (hws : Summable w) (hw1 : ∑' n, w n ≤ 1)
    (R : (m : ℕ) → (Fin m → Z) → ℕ × 𝓗)
    (hR : ∀ (m : ℕ) [NeZero m] (S : Fin m → Z), (R m S).2 ∈ C (R m S).1 ∧ ∀ n, ∀ h ∈ C n,
      empiricalRisk L S (R m S).2 + ε (R m S).1 m (w (R m S).1 * (1 / (confIndex ε w m + 1))) ≤
        empiricalRisk L S h + ε n m (w n * (1 / (confIndex ε w m + 1))) +
          1 / (confIndex ε w m + 1))
    {n : ℕ} {h : 𝓗} (hh : h ∈ C n) {ε' : ℝ} (hε' : 0 < ε') {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ (m : ℕ) [NeZero m], M ≤ m → ∀ (D : Measure Z) [IsProbabilityMeasure D],
      D ∈ 𝒟 → (Measure.pi fun _ : Fin m ↦ D) {S | ¬ risk L D (R m S).2 ≤ risk L D h + ε'} ≤
        ENNReal.ofReal δ := by
  set good : ℕ → ℕ → Prop := fun k m ↦
    ∀ l ≤ k, ε l m (w l * (1 / (k + 1))) ≤ 1 / (k + 1) with hgood
  -- A confidence index large enough for `n`, `ε'` and `δ`.
  obtain ⟨K, hnK, hKε, hKδ⟩ : ∃ K : ℕ, n ≤ K ∧ 3 / ((K : ℝ) + 1) < ε' ∧
      1 / ((K : ℝ) + 1) ≤ δ := by
    refine ⟨n + ⌈3 / ε'⌉₊ + ⌈1 / δ⌉₊, by omega, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      have := Nat.le_ceil (3 / ε')
      rw [div_le_iff₀ hε'] at this
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) ⌈1 / δ⌉₊]
    · rw [div_le_iff₀ (by positivity)]
      have := Nat.le_ceil (1 / δ)
      rw [div_le_iff₀ hδ] at this
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) ⌈3 / ε'⌉₊]
  -- Eventually the index `K` is admissible.
  have hev : ∀ᶠ m in atTop, good K m := by
    have h := (Filter.eventually_all_finset (Finset.range (K + 1))).2 fun l _ ↦
      (hlim l (w l * (1 / (K + 1))) (mul_pos (hw0 l) (by positivity))).eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (K + 1)))
    filter_upwards [h] with m hm l hl
    exact (hm l (Finset.mem_range.2 (by omega))).le
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine ⟨max M K, fun m _ hm D _ hD ↦ ?_⟩
  have hMm : M ≤ m := (le_max_left _ _).trans hm
  have hKm : K ≤ m := (le_max_right _ _).trans hm
  set k := confIndex ε w m with hk
  have hkK : K ≤ k := Nat.le_findGreatest (P := fun k ↦ good k m) hKm (hM m hMm)
  have hgk : good k m := Nat.findGreatest_spec (P := fun k ↦ good k m) hKm (hM m hMm)
  have hbound := risk_le_add_two_mul_add_of_isSRM L 𝒟 C ε hC w hw0 hws hw1 D hD m
    (δ := 1 / (k + 1)) (by positivity) (R m) (hR m)
  refine le_trans (measure_mono fun S hS ↦ ?_) (hbound.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Set.mem_ofPred_eq] at hS ⊢
    intro hall
    apply hS
    have h1 := hall n h hh
    have h2 := hgk n (hnK.trans hkK)
    have h3 : 3 / ((k : ℝ) + 1) ≤ 3 / ((K : ℝ) + 1) := by gcongr
    have h4 : 1 / ((k : ℝ) + 1) * 3 = 3 / ((k : ℝ) + 1) := by ring
    linarith
  · calc 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
      _ ≤ δ := hKδ

/-- **Nonuniform learnability of a countable union: let $C_0, C_1, \dots$ be classes of hypotheses,
not all empty, the loss $L$ being bounded below and having on each $C_n$ a nonnegative uniform
convergence rate $\varepsilon_n$ over a family $\mathcal D$ of laws with
$\varepsilon_n(m, \delta) \to 0$ as $m \to \infty$ for every $\delta > 0$, and let $w_n > 0$ be
summable weights with $\sum_n w_n \le 1$. Then there is a learner $A$ that maps each sample $S$ to a
hypothesis $A(S)$ of the union such that for every $n$, every $h \in C_n$, every $\varepsilon > 0$
and every $\delta > 0$ there is a sample size $M$ with: for every $m \ge \max(M, 1)$ and every
probability law $D \in \mathcal D$, outside an event of outer probability at most $\delta$ under $m$
independent draws $S$ from $D$, $L_D(A(S)) \le L_D(h) + \varepsilon$.** Here $L_D$ is the risk; the
learner and the threshold do not depend on $D$. The failure event need not be measurable, since the
learner chooses among the approximate minimizers of an arbitrary class.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem exists_nonuniform_learner (L : 𝓗 → Z → ℝ) (𝒟 : Set (Measure Z))
    (C : ℕ → Set 𝓗) (ε : ℕ → ℕ → ℝ → ℝ)
    (hC : ∀ n, HasUniformConvergenceRate (fun h : C n ↦ L h) 𝒟 (ε n))
    (hlim : ∀ n δ, 0 < δ → Tendsto (fun m ↦ ε n m δ) atTop (𝓝 0))
    (hε0 : ∀ n m δ, 0 ≤ ε n m δ) {b : ℝ} (hb : ∀ h z, b ≤ L h z) (hne : ∃ n, (C n).Nonempty)
    (w : ℕ → ℝ) (hw0 : ∀ n, 0 < w n) (hws : Summable w) (hw1 : ∑' n, w n ≤ 1) :
    ∃ A : (m : ℕ) → (Fin m → Z) → 𝓗, (∀ m S, ∃ n, A m S ∈ C n) ∧
      ∀ n, ∀ h ∈ C n, ∀ ε' : ℝ, 0 < ε' → ∀ δ : ℝ, 0 < δ →
        ∃ M : ℕ, ∀ (m : ℕ) [NeZero m], M ≤ m → ∀ (D : Measure Z) [IsProbabilityMeasure D],
          D ∈ 𝒟 → (Measure.pi fun _ : Fin m ↦ D) {S | ¬ risk L D (A m S) ≤ risk L D h + ε'} ≤
            ENNReal.ofReal δ := by
  -- At each sample size, an approximate minimizer at the confidence index.
  have hex : ∀ (m : ℕ) (S : Fin m → Z), ∃ p : ℕ × 𝓗, p.2 ∈ C p.1 ∧ ∀ [NeZero m], ∀ n, ∀ h ∈ C n,
      empiricalRisk L S p.2 + ε p.1 m (w p.1 * (1 / (confIndex ε w m + 1))) ≤
        empiricalRisk L S h + ε n m (w n * (1 / (confIndex ε w m + 1))) +
          1 / (confIndex ε w m + 1) := fun m S ↦ by
    rcases eq_or_ne m 0 with hm | hm
    · obtain ⟨n₀, h₀, hh₀⟩ := id hne
      exact ⟨(n₀, h₀), hh₀, fun {hm'} ↦ absurd hm hm'.out⟩
    · have : NeZero m := ⟨hm⟩
      obtain ⟨p, hp, hmin⟩ := exists_isApproxSRM L C ε w hb hε0 hne
        (1 / ((confIndex ε w m : ℝ) + 1)) (η := 1 / ((confIndex ε w m : ℝ) + 1)) (by positivity) S
      exact ⟨p, hp, hmin⟩
  choose R hRmem hRmin using hex
  exact ⟨fun m S ↦ (R m S).2, fun m S ↦ ⟨_, hRmem m S⟩, fun n h hh ε' hε' δ hδ ↦
    exists_forall_risk_le_of_confIndex L 𝒟 C ε hC hlim w hw0 hws hw1 R
      (fun m _ S ↦ ⟨hRmem m S, hRmin m S⟩) hh hε' hδ⟩

/-- **Countable classes are nonuniformly learnable: let $X$ and $Y$ be measurable spaces and
$f_0, f_1, \dots : X \to Y$ classifiers whose misclassification sets
$\{(x, y) \mid f_n(x) \ne y\}$ are measurable, with the 0-1 loss. Then there are measurable maps
$J_m$ from the samples of size $m$ to the indices such that the learner $A(S) = f_{J_m(S)}$ has the
following property: for every $n$, every $\varepsilon > 0$ and every $\delta > 0$ there is a sample
size $M$ such that, for every $m \ge \max(M, 1)$ and every probability law $D$ on $X \times Y$, the
event $L_D(A(S)) \le L_D(f_n) + \varepsilon$ is measurable and has probability at least $1 - \delta$
under $m$ independent draws $S$ from $D$.** Here $L_D$ is the risk. The index $J_m(S)$ is the least
$j$ at which the empirical risk of $f_j$ plus the Hoeffding rate at confidence $2^{-(j+1)}/(k + 1)$
is at most $1/(k + 1)$ above the same quantity at every index, where $k$ depends only on $m$ and
tends to infinity with it.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem exists_nonuniform_learner_of_seq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : ℕ → X → Y) (hf : ∀ n, MeasurableSet {p : X × Y | f n p.1 ≠ p.2}) :
    ∃ J : (m : ℕ) → (Fin m → X × Y) → ℕ, (∀ m, Measurable (J m)) ∧
      ∀ n, ∀ ε' : ℝ, 0 < ε' → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (m : ℕ) [NeZero m], M ≤ m →
        ∀ (D : Measure (X × Y)) [IsProbabilityMeasure D],
          MeasurableSet {S | risk zeroOneLoss D (f (J m S)) ≤ risk zeroOneLoss D (f n) + ε'} ∧
            1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
              {S | risk zeroOneLoss D (f (J m S)) ≤ risk zeroOneLoss D (f n) + ε'} := by
  -- The hypotheses are the indices, the classes the singletons, and the weights `2^{-(j+1)}`.
  set L : ℕ → X × Y → ℝ := fun j ↦ zeroOneLoss (f j) with hL
  have hLm : ∀ j, Measurable (L j) := fun j ↦ measurable_const.indicator (hf j)
  have hL01 : ∀ j p, L j p ∈ Set.Icc 0 1 := fun j p ↦ by
    simp only [hL, zeroOneLoss, Set.indicator]
    split_ifs <;> norm_num
  set ε : ℕ → ℕ → ℝ → ℝ := fun _ m δ ↦ √(Real.log (2 / δ) / (2 * m)) with hε
  set w : ℕ → ℝ := fun j ↦ (1 / 2) ^ (j + 1) with hw
  have hw0 : ∀ j, 0 < w j := fun j ↦ by positivity
  have hws : Summable w := (summable_geometric_two.mul_left (1 / 2)).congr fun j ↦ by
    simp only [hw, pow_succ]
    ring
  have hw1 : ∑' j, w j ≤ 1 := by
    rw [show w = fun j ↦ (1 / 2) * (1 / 2) ^ j from
      funext fun j ↦ by simp only [hw, pow_succ]; ring, tsum_mul_left, tsum_geometric_two]
    norm_num
  have hC : ∀ j, HasUniformConvergenceRate (fun h : ({j} : Set ℕ) ↦ L h) Set.univ (ε j) :=
    fun j ↦ hasUniformConvergenceRate_singleton L j (hLm j) (hL01 j)
  have hlim : ∀ (j : ℕ) (δ : ℝ), 0 < δ → Tendsto (fun m : ℕ ↦ ε j m δ) atTop (𝓝 0) :=
    fun j δ _ ↦ by
      have h := ((tendsto_const_div_atTop_nhds_zero_nat (Real.log (2 / δ) / 2)).sqrt)
      rw [sqrt_zero] at h
      refine h.congr fun m ↦ ?_
      rw [div_div]
  -- The least index of an approximate minimizer.
  set P : (m : ℕ) → (Fin m → X × Y) → ℕ → Prop := fun m S j ↦ ∀ [NeZero m], ∀ i,
    empiricalRisk L S j + ε j m (w j * (1 / (confIndex ε w m + 1))) ≤
      empiricalRisk L S i + ε i m (w i * (1 / (confIndex ε w m + 1))) +
        1 / (confIndex ε w m + 1) with hP
  have hex : ∀ m S, ∃ j, P m S j := fun m S ↦ by
    rcases eq_or_ne m 0 with hm | hm
    · exact ⟨0, fun {hm'} ↦ absurd hm hm'.out⟩
    · have : NeZero m := ⟨hm⟩
      obtain ⟨p, hp, hmin⟩ := exists_isApproxSRM L (fun j ↦ {j}) ε w (fun j p ↦ (hL01 j p).1)
        (fun _ _ _ ↦ sqrt_nonneg _) ⟨0, 0, rfl⟩
        (1 / ((confIndex ε w m : ℝ) + 1)) (η := 1 / ((confIndex ε w m : ℝ) + 1)) (by positivity) S
      rw [Set.mem_singleton_iff] at hp
      exact ⟨p.1, fun {_} i ↦ by simpa only [hp] using hmin i i rfl⟩
  classical
  have hJm : ∀ m, Measurable fun S ↦ Nat.find (hex m S) := fun m ↦ by
    refine measurable_find (hex m) fun j ↦ ?_
    rcases eq_or_ne m 0 with hm | hm
    · convert MeasurableSet.univ
      exact iff_of_true (fun {hm'} ↦ absurd hm hm'.out) trivial
    · have hm' : NeZero m := ⟨hm⟩
      have hemp : ∀ i, Measurable fun S : Fin m → X × Y ↦ empiricalRisk L S i := fun i ↦
        measurable_empiricalRisk (Z := fun (l : Fin m) (S : Fin m → X × Y) ↦ S l)
          (fun l ↦ measurable_pi_apply l) hLm i
      have hset : {S | P m S j} = ⋂ i, {S : Fin m → X × Y |
          empiricalRisk L S j + ε j m (w j * (1 / (confIndex ε w m + 1))) ≤
            empiricalRisk L S i + ε i m (w i * (1 / (confIndex ε w m + 1))) +
              1 / (confIndex ε w m + 1)} := by
        ext S
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun h i ↦ h i, fun h {_} i ↦ h i⟩
      rw [hset]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le ((hemp j).add_const _)
        (((hemp i).add_const _).add_const _)
  refine ⟨fun m S ↦ Nat.find (hex m S), hJm, fun n ε' hε' δ hδ ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_forall_risk_le_of_confIndex L Set.univ (fun j ↦ {j}) ε hC hlim w hw0 hws
    hw1 (fun m S ↦ (Nat.find (hex m S), Nat.find (hex m S)))
    (fun m _ S ↦ ⟨rfl, fun i h hh ↦ by
      rw [Set.mem_singleton_iff.1 hh]
      exact Nat.find_spec (hex m S) i⟩) (n := n) (h := n) rfl hε' hδ
  refine ⟨M, fun m _ hm D _ ↦ ?_⟩
  have hmeas : MeasurableSet {S : Fin m → X × Y |
      risk L D (Nat.find (hex m S)) ≤ risk L D n + ε'} :=
    hJm m (MeasurableSet.of_discrete (s := {j | risk L D j ≤ risk L D n + ε'}))
  refine ⟨hmeas, ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal hδ.le (hM m hm D (Set.mem_univ D))
  have h2 := probReal_compl_eq_one_sub hmeas (μ := Measure.pi fun _ : Fin m ↦ D)
  change 1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
    {S : Fin m → X × Y | risk L D (Nat.find (hex m S)) ≤ risk L D n + ε'}
  have h3 : (Measure.pi fun _ : Fin m ↦ D).real
      {S : Fin m → X × Y | risk L D (Nat.find (hex m S)) ≤ risk L D n + ε'}ᶜ ≤ δ := h1
  linarith

/-- **A countable class of infinite VC dimension, not PAC learnable: there is a sequence
$f_0, f_1, \dots$ of binary classifiers on $\mathbb{N}$, the indicators of the finite subsets of
$\mathbb{N}$, whose range has infinite VC dimension and is not PAC learnable over its realizable
laws.** By nonuniform learnability of countable classes, the range is still nonuniformly learnable
over all laws; "not PAC learnable" comes from the fundamental theorem of PAC learning on a countable
domain.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem exists_seq_not_hasFiniteVCDim :
    ∃ f : ℕ → ℕ → Bool, ¬ HasFiniteVCDim (Set.range f) ∧
      ¬ IsPACLearnable (Set.range f) (realizableFamily (Set.range f)) := by
  set f : ℕ → ℕ → Bool := fun k x ↦ decide (x ∈ (Encodable.decode k : Option (Finset ℕ)).getD ∅)
    with hf
  have hshatter : ∀ W : Finset ℕ, SetShatters (Set.range f) ↑W := fun W W' hW' ↦ by
    set t := (W.finite_toSet.subset hW').toFinset with ht
    refine ⟨f (Encodable.encode t), ⟨_, rfl⟩, ?_⟩
    ext x
    simp only [hf, Encodable.encodek, Option.getD_some, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, decide_eq_true_eq, ht, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hW' h⟩⟩
  have hvc : ¬ HasFiniteVCDim (Set.range f) := by
    rw [hasFiniteVCDim_iff]
    rintro ⟨N, hN⟩
    have := hN (Finset.range (N + 1)) (hshatter _)
    simp at this
  exact ⟨f, hvc, fun hpac ↦ hvc ((isPACLearnable_realizableFamily_iff_hasFiniteVCDim _).1 hpac)⟩

end Cslib.MachineLearning.PACLearning
