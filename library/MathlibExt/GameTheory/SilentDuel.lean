/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# The silent duel on $[0, 1]$, with hit probability equal to the firing time

Two duelists walk toward each other during the time interval $[0, 1]$; each holds one shot, chooses
in advance the time at which to fire, and does not hear the other's shot. We model the two potential
hits as independent given the firing times, with hit probability $x$ at time $x$. The first hit wins
$1$ and costs the opponent $1$; simultaneous shots or two misses give both duelists $0$. The payoff
of the first duelist for firing times $x$ and $y$ is $x - (1 - x)y$ if $x < y$, $(1 - y)x - y$ if
$y < x$ and $0$ if $x = y$. Each duelist chooses a law of firing times on $[0, 1]$. The times are
drawn independently, and the expected payoff is the integral of the payoff over the product of the
two laws. The law with density $1/(4x^3)$ on $[1/3, 1]$ scores at least $0$ against every law of
firing times on $[0, 1]$, and the value of this symmetric game is $0$: it is the largest score the
first duelist can guarantee and the least score the second can impose.

* `payoff`, `payoff_swap`: the payoff $x - (1 - x)y$ if $x < y$, $(1 - y)x - y$ if $y < x$ and $0$
  if $x = y$ of the first duelist for firing times $x$ and $y$; for all real $x$ and $y$ it changes
  sign when the duelists are exchanged.
* `IsTiming`, `gamePayoff`: the laws of firing times, probability laws on the real line with no mass
  outside $[0, 1]$, and the payoff of two measures, the integral of the payoff over their product
  (Lean's integral, $0$ for a non-integrable function).
* `duelLaw`, `duelLaw_facts`: the measure with density $1/(4x^3)$ on $[1/3, 1]$ is a law of firing
  times with no mass below $1/3$, distribution function $9/8 - 1/(8t^2)$ at every $t \in [1/3, 1]$
  and mean $1/2$.
* `integral_payoff_duelLaw`: for every real $t \le 1$, the integral of the payoff of this law
  against $t$ is $(1 - 3t)/2$ if $t < 1/3$ and $0$ otherwise. For $t < 0$ this is an algebraic
  extension, not a firing time in the game.
* `duelLaw_optimal`: among laws of firing times, this law scores at least $0$ against every law of
  the second duelist, $0$ is the largest score the first duelist can guarantee and $0$ is the least
  score the second duelist can impose.

**Reading.** In the silent duel where a shot at time $x$ hits with probability $x$, the law with
density $1/(4x^3)$ on $[1/3, 1]$ is optimal for the first duelist: it fires at a random time, never
before $1/3$, with mean $1/2$. Against an opponent who fires at time $0.1$ it scores
$(1 - 0.3)/2 = 0.35$ on average, and against every firing time from $1/3$ to $1$ it scores $0$.

## References

* S. Karlin, *Mathematical Methods and Theory in Games, Programming, and Economics*, Vol. II,
  Addison-Wesley, 1959.
* D. Blackwell and M. A. Girshick, *Theory of Games and Statistical Decisions*, Wiley, 1954.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SilentDuel

open MeasureTheory Set
open scoped ENNReal NNReal

/-- **The payoff of the silent duel for two firing times.** For firing times $x,y \in [0, 1]$ of the
first and second duelists, respectively, the expected payoff of the first duelist, extended by the
same formula to all real $x,y$, is $x - (1 - x)y$ if $x < y$, $(1 - y)x - y$ if $y < x$ and $0$ if
$x = y$.

Source: in substance S. Karlin, *Mathematical Methods and Theory in Games, Programming, and
Economics*, Vol. II, Addison-Wesley, 1959: for distinct $x,y \in [0, 1]$, the expected score of the
first duelist in the silent duel where a shot at time $t$ hits with probability $t$, the score being
$1$ for hitting first and $-1$ for being hit first. -/
noncomputable def payoff (x y : ℝ) : ℝ :=
  if x < y then x - (1 - x) * y else if y < x then (1 - y) * x - y else 0

/-- **A law of firing times.** A probability measure on the real line with no mass outside $[0, 1]$.

Source: in substance S. Karlin, *Mathematical Methods and Theory in Games, Programming, and
Economics*, Vol. II, Addison-Wesley, 1959: the mixed strategies of a game of timing on $[0, 1]$. -/
structure IsTiming (μ : Measure ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  support : μ (Icc 0 1)ᶜ = 0

/-- **The integral payoff of two measures; for probability laws of firing times on $[0,1]$, the
expected payoff under independent draws.** For measures $\mu$ and $\nu$ on the real line, the
integral of the payoff over the product measure $\mu \otimes \nu$; for laws of firing times it is
the expected payoff of the first duelist when the two firing times are drawn independently from
$\mu$ and $\nu$. The integral is Lean's, equal to $0$ for a non-integrable function.

Source: in substance S. Karlin, *Mathematical Methods and Theory in Games, Programming, and
Economics*, Vol. II, Addison-Wesley, 1959. -/
noncomputable def gamePayoff (μ ν : Measure ℝ) : ℝ := ∫ p, payoff p.1 p.2 ∂(μ.prod ν)

/-- **The measure with density $1/(4x^3)$ on $[1/3, 1]$.** The measure on the real line with density
$1/(4x^3)$ with respect to the Lebesgue measure on $[1/3, 1]$, and with no mass outside $[1/3, 1]$.

Source: in substance the optimal law of the silent duel in S. Karlin, *Mathematical Methods and
Theory in Games, Programming, and Economics*, Vol. II, Addison-Wesley, 1959, and in D. Blackwell and
M. A. Girshick, *Theory of Games and Statistical Decisions*, Wiley, 1954. -/
noncomputable def duelLaw : Measure ℝ :=
  (volume.restrict (Icc (1 / 3 : ℝ) 1)).withDensity fun x => ((1 / (4 * x ^ 3)).toNNReal : ℝ≥0∞)

/-! ### The payoff -/

/-- **Exchanging the duelists changes the sign of the payoff.** For all real $x$ and $y$, the payoff
for firing times $y$ against $x$ is minus the payoff for $x$ against $y$.

Source: derived here. -/
theorem payoff_swap (x y : ℝ) : payoff y x = -payoff x y := by
  unfold payoff
  rcases lt_trichotomy x y with h | rfl | h
  · simp [h, not_lt.2 h.le]
  · simp
  · simp [h, not_lt.2 h.le]

-- The payoff is a measurable function of the two firing times.
private theorem measurable_payoff : Measurable fun p : ℝ × ℝ => payoff p.1 p.2 := by
  unfold payoff
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop)
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop)
      measurable_const)

-- On $[0, 1]^2$ the payoff is at most $1$ in absolute value.
private theorem abs_payoff_le {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |payoff x y| ≤ 1 := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  unfold payoff
  split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith

/-! ### Integrals against the law -/

-- An antiderivative of $(px + q)/(4x^3)$ on an interval of positive numbers.
private theorem integral_div_cube {a b p q : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (p * x + q) / (4 * x ^ 3) =
      (-p / (4 * b) - q / (8 * b ^ 2)) - (-p / (4 * a) - q / (8 * a ^ 2)) := by
  have hb : 0 < b := ha.trans_le hab
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -p / (4 * x) - q / (8 * x ^ 2))
  · intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := (ha.trans_le hx.1).ne'
    have h1 := (hasDerivAt_const x (-p)).div ((hasDerivAt_id' x).const_mul 4)
      (mul_ne_zero (by norm_num) hx0)
    have h2 := (hasDerivAt_const x q).div ((hasDerivAt_pow 2 x).const_mul 8)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0))
    convert h1.sub h2 using 1
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have := ha.trans_le hx.1
    positivity

-- The same integral over a closed interval.
private theorem integral_Icc_div_cube {a b p q : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Icc a b, (p * x + q) / (4 * x ^ 3) =
      (-p / (4 * b) - q / (8 * b ^ 2)) - (-p / (4 * a) - q / (8 * a ^ 2)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_div_cube ha hab]

-- The same integral over a half-open interval.
private theorem integral_Ioc_div_cube {a b p q : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Ioc a b, (p * x + q) / (4 * x ^ 3) =
      (-p / (4 * b) - q / (8 * b ^ 2)) - (-p / (4 * a) - q / (8 * a ^ 2)) := by
  rw [← intervalIntegral.integral_of_le hab, integral_div_cube ha hab]

-- The density is measurable.
private theorem measurable_density :
    Measurable fun x : ℝ => (1 / (4 * x ^ 3)).toNNReal :=
  (by fun_prop : Measurable fun x : ℝ => 1 / (4 * x ^ 3)).real_toNNReal

-- Integrals over the law are integrals over $[1/3, 1]$ against the density.
private theorem integral_duelLaw (f : ℝ → ℝ) :
    ∫ x, f x ∂duelLaw = ∫ x in Icc (1 / 3 : ℝ) 1, 1 / (4 * x ^ 3) * f x := by
  rw [duelLaw, integral_withDensity_eq_integral_smul measurable_density]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (by positivity)]

-- The mass of a measurable set under the law.
private theorem duelLaw_apply {s : Set ℝ} (hs : MeasurableSet s) :
    duelLaw s = ENNReal.ofReal (∫ x in Icc (1 / 3 : ℝ) 1 ∩ s, 1 / (4 * x ^ 3)) := by
  have hint : Integrable (fun x : ℝ => ((1 / (4 * x ^ 3)).toNNReal : ℝ))
      ((volume.restrict (Icc (1 / 3 : ℝ) 1)).restrict s) := by
    refine Integrable.of_bound (measurable_density.coe_nnreal_real.aestronglyMeasurable) 7 ?_
    rw [Measure.restrict_restrict hs]
    filter_upwards [ae_restrict_mem (hs.inter measurableSet_Icc)] with x hx
    have hx1 : 1 / 3 ≤ x := hx.2.1
    have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx1
    rw [Real.norm_eq_abs, NNReal.abs_eq, Real.coe_toNNReal _ (by positivity),
      div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hx1 3]
  rw [duelLaw, withDensity_apply _ hs, lintegral_coe_eq_integral _ hint,
    Measure.restrict_restrict hs, inter_comm]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Icc.inter hs) fun x hx => ?_
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1.1
  rw [Real.coe_toNNReal _ (by positivity)]

/-- **The measure with density $1/(4x^3)$ on $[1/3, 1]$ is a law of firing times with mean $1/2$.**
It is a probability law with no mass outside $[0, 1]$, it puts no mass below $1/3$, its distribution
function at every $t \in [1/3, 1]$ is $9/8 - 1/(8t^2)$, and its mean is $1/2$.

Source: in substance the timing law of S. Karlin, *Mathematical Methods and Theory in Games,
Programming, and Economics*, Vol. II, Addison-Wesley (1959). The distribution function and mean are
calculated here from this density, with their proofs. -/
theorem duelLaw_facts :
    IsTiming duelLaw ∧ duelLaw (Iio (1 / 3)) = 0 ∧
      (∀ t ∈ Icc (1 / 3 : ℝ) 1, duelLaw.real (Iic t) = 9 / 8 - 1 / (8 * t ^ 2)) ∧
      ∫ x, x ∂duelLaw = 1 / 2 := by
  have hcube : ∀ x : ℝ, 1 / (4 * x ^ 3) = (0 * x + 1) / (4 * x ^ 3) := fun x => by ring
  have huniv : duelLaw univ = 1 := by
    rw [duelLaw_apply MeasurableSet.univ, inter_univ]
    simp_rw [hcube]
    rw [integral_Icc_div_cube (by norm_num) (by norm_num)]
    norm_num
  have hprob : IsProbabilityMeasure duelLaw := ⟨huniv⟩
  refine ⟨⟨hprob, ?_⟩, ?_, fun t ht => ?_, ?_⟩
  · rw [duelLaw_apply measurableSet_Icc.compl]
    have : Icc (1 / 3 : ℝ) 1 ∩ (Icc 0 1)ᶜ = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_compl_iff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, h3⟩; exact h3 ⟨by linarith, h2⟩
    rw [this]; simp
  · rw [duelLaw_apply measurableSet_Iio]
    have : Icc (1 / 3 : ℝ) 1 ∩ Iio (1 / 3) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, -⟩, h3⟩; linarith
    rw [this]; simp
  · have hset : Icc (1 / 3 : ℝ) 1 ∩ Iic t = Icc (1 / 3) t := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans ht.2⟩, h3⟩
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have hv : ∫ x in Icc (1 / 3 : ℝ) t, 1 / (4 * x ^ 3) = 9 / 8 - 1 / (8 * t ^ 2) := by
      simp_rw [hcube]
      rw [integral_Icc_div_cube (by norm_num) ht.1]
      ring
    have hle : 1 / (8 * t ^ 2) ≤ 9 / 8 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [ht.1]
    rw [measureReal_def, duelLaw_apply measurableSet_Iic, hset, hv,
      ENNReal.toReal_ofReal (by linarith)]
  · rw [integral_duelLaw]
    have : ∀ x : ℝ, 1 / (4 * x ^ 3) * x = (1 * x + 0) / (4 * x ^ 3) := fun x => by ring
    simp_rw [this]
    rw [integral_Icc_div_cube (by norm_num) (by norm_num)]
    norm_num

/-! ### The equalizing law -/

/-- **For every real $t \le 1$, the integral of the silent-duel payoff against $t$ under the law
with density $1/(4x^3)$ on $[1/3, 1]$ is $(1 - 3t)/2$ if $t < 1/3$ and $0$ otherwise.** For every
real $t \le 1$, the integral over this law of the payoff of a firing time $x$ against $t$ is
$(1 - 3t)/2$ if $t < 1/3$ and $0$ if $1/3 \le t \le 1$.

Source: in substance the equalizing silent-duel law of S. Karlin, *Mathematical Methods and Theory
in Games, Programming, and Economics*, Vol. II, Addison-Wesley (1959), for opponents with firing
times in $[1/3,1]$. The formula for all real $t<1/3$ is written here as an algebraic payoff
integral; its game interpretation uses $0\le t<1/3$. -/
theorem integral_payoff_duelLaw {t : ℝ} (ht : t ≤ 1) :
    ∫ x, payoff x t ∂duelLaw = if t < 1 / 3 then (1 - 3 * t) / 2 else 0 := by
  rw [integral_duelLaw]
  split_ifs with h
  · -- every firing time of the law comes after `t`
    have e : ∫ x in Icc (1 / 3 : ℝ) 1, 1 / (4 * x ^ 3) * payoff x t =
        ∫ x in Icc (1 / 3 : ℝ) 1, ((1 - t) * x + -t) / (4 * x ^ 3) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      have hxt : t < x := h.trans_le hx.1
      simp only [payoff, not_lt.2 hxt.le, hxt, ↓reduceIte]
      ring
    rw [e, integral_Icc_div_cube (by norm_num) (by norm_num)]
    ring
  · rw [not_lt] at h
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) h
    have hint : IntegrableOn (fun x : ℝ => 1 / (4 * x ^ 3) * payoff x t) (Icc (1 / 3) 1) := by
      refine Integrable.of_bound ?_ 7 ?_
      · exact ((by fun_prop : Measurable fun x : ℝ => 1 / (4 * x ^ 3)).mul
          (measurable_payoff.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
        have hp := abs_payoff_le ⟨hx0.le, hx.2⟩ ⟨ht0.le, ht⟩
        have hg : 1 / (4 * x ^ 3) ≤ 7 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hx.1 3]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * x ^ 3))]
        calc 1 / (4 * x ^ 3) * |payoff x t| ≤ 7 * 1 :=
              mul_le_mul hg hp (abs_nonneg _) (by norm_num)
          _ = 7 := by norm_num
    have hD : Disjoint (Icc (1 / 3 : ℝ) t) (Ioc t 1) :=
      Set.disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_le.2 h2.1)
    have e1 : ∫ x in Icc (1 / 3 : ℝ) t, 1 / (4 * x ^ 3) * payoff x t =
        ∫ x in Icc (1 / 3 : ℝ) t, ((1 + t) * x + -t) / (4 * x ^ 3) := by
      rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      simp only [payoff, hx.2, ↓reduceIte]
      ring
    have e2 : ∫ x in Ioc t 1, 1 / (4 * x ^ 3) * payoff x t =
        ∫ x in Ioc t 1, ((1 - t) * x + -t) / (4 * x ^ 3) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      simp only [payoff, not_lt.2 hx.1.le, hx.1, ↓reduceIte]
      ring
    rw [← Icc_union_Ioc_eq_Icc h ht, setIntegral_union hD measurableSet_Ioc
      (hint.mono_set fun x hx => ⟨hx.1, hx.2.trans ht⟩)
      (hint.mono_set fun x hx => ⟨h.trans hx.1.le, hx.2⟩), e1, e2,
      integral_Icc_div_cube (by norm_num) h, integral_Ioc_div_cube ht0 ht]
    field_simp
    ring

/-! ### The value -/

-- A law of firing times lives on $[0, 1]$.
private theorem ae_mem {μ : Measure ℝ} (hμ : IsTiming μ) : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ.support] with x hx
  simpa using hx

-- The payoff is integrable over the product of two laws of firing times.
private theorem integrable_payoff {μ ν : Measure ℝ} (hμ : IsTiming μ) (hν : IsTiming ν) :
    Integrable (fun p : ℝ × ℝ => payoff p.1 p.2) (μ.prod ν) := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  refine Integrable.of_bound measurable_payoff.aestronglyMeasurable 1 ?_
  have hs : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hae : ∀ᵐ p ∂(μ.prod ν), p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hs]
    filter_upwards [ae_mem hμ] with x hx
    filter_upwards [ae_mem hν] with y hy
    exact ⟨hx, hy⟩
  filter_upwards [hae] with p hp
  rw [Real.norm_eq_abs]
  exact abs_payoff_le hp.1 hp.2

-- Exchanging the two laws changes the sign of their payoff.
private theorem gamePayoff_swap {μ ν : Measure ℝ} (hμ : IsTiming μ) (hν : IsTiming ν) :
    gamePayoff μ ν = -gamePayoff ν μ := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  unfold gamePayoff
  rw [← integral_neg, ← integral_prod_swap]
  congr 1
  funext p
  exact payoff_swap p.2 p.1 ▸ (neg_neg _).symm

-- The law scores at least $0$ against every law of firing times.
private theorem gamePayoff_duelLaw_nonneg {ν : Measure ℝ} (hν : IsTiming ν) :
    0 ≤ gamePayoff duelLaw ν := by
  have hL := duelLaw_facts.1
  have := hL.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  unfold gamePayoff
  rw [integral_prod_symm _ (integrable_payoff hL hν)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_mem hν] with y hy
  rw [integral_payoff_duelLaw hy.2]
  split_ifs with h
  · simp only [Pi.zero_apply]; linarith
  · exact le_rfl

/-- **In the zero-sum silent duel with one shot each, independent firing times on $[0, 1]$ and
independent hit trials given the times with hit probability equal to time, the value is $0$, and the
law with density $1/(4x^3)$ on $[1/3, 1]$ guarantees it in expectation.** The law with density
$1/(4x^3)$ on $[1/3, 1]$ is a law of firing times and scores at least $0$ against every law of
firing times. The largest score the first duelist can guarantee with a law of firing times against
every law of firing times of the second, and the least score the second can impose in the same way,
are both $0$.

Source: in substance S. Karlin, *Mathematical Methods and Theory in Games, Programming, and
Economics*, Vol. II, Addison-Wesley, 1959, and D. Blackwell and M. A. Girshick, *Theory of Games and
Statistical Decisions*, Wiley, 1954. -/
theorem duelLaw_optimal :
    IsTiming duelLaw ∧ (∀ ν, IsTiming ν → 0 ≤ gamePayoff duelLaw ν) ∧
      IsGreatest {v | ∃ μ, IsTiming μ ∧ ∀ ν, IsTiming ν → v ≤ gamePayoff μ ν} 0 ∧
      IsLeast {v | ∃ ν, IsTiming ν ∧ ∀ μ, IsTiming μ → gamePayoff μ ν ≤ v} 0 := by
  have hL := duelLaw_facts.1
  refine ⟨hL, fun ν hν => gamePayoff_duelLaw_nonneg hν, ⟨⟨duelLaw, hL, fun ν hν =>
    gamePayoff_duelLaw_nonneg hν⟩, ?_⟩, ⟨⟨duelLaw, hL, fun μ hμ => ?_⟩, ?_⟩⟩
  · rintro v ⟨μ, hμ, hv⟩
    have := hv duelLaw hL
    rw [gamePayoff_swap hμ hL] at this
    linarith [gamePayoff_duelLaw_nonneg hμ]
  · rw [gamePayoff_swap hμ hL]
    linarith [gamePayoff_duelLaw_nonneg hμ]
  · rintro v ⟨ν, hν, hv⟩
    exact (gamePayoff_duelLaw_nonneg hν).trans (hv duelLaw hL)

end MathlibExt.GameTheory.SilentDuel
