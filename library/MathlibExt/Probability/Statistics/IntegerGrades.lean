/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
import MathlibExt.Probability.MonteCarloRate

/-!
# Integer grades

A judge must give a whole number as grade for a quality $x$ that is a real number. If the judge is
asked many times and the grades are averaged, does the average find $x$? Here $\lfloor x \rfloor$ is
the largest integer at most $x$, $\{x\} = x - \lfloor x \rfloor$ and $\|x\|$ is the distance from
$x$ to the nearest integer.

* `least_variance`: an integer-valued grade with finite second moment and mean $x$ has variance at
  least $\{x\}(1 - \{x\})$, with equality exactly when it takes only the values $\lfloor x \rfloor$
  and $\lfloor x \rfloor + 1$; for an integer $x$, only the constant $x$ has variance $0$.
* `noise_before_rounding`: for $U$ uniform on $[0, 1)$ and every real $x$, the grade
  $\lfloor x + U \rfloor$ has mean $x$ and variance $\{x\}(1 - \{x\})$.
* `constant_bias_iff_uniform_fract`: for an integrable noise $V$, the bias
  $\mathbb{E}\lfloor x + V \rfloor - x$ is the same for every real $x$ if and only if $\{V\}$ is
  uniform on $[0, 1)$.
* `average_of_noisy_grades`: for $n \ge 1$ pairwise independent noises uniform on $[0, 1)$, the
  average of the $n$ grades has mean squared error $\{x\}(1 - \{x\})/n \le 1/(4n)$, smaller than the
  squared error $\|x\|^2$ of the nearest integer exactly when $n\|x\| > 1 - \|x\|$.
* `order_of_two_qualities`: for $n \ge 1$, $x < y$ and $2n$ pairwise independent noises uniform on
  $[0, 1)$, the averages of $n$ grades each are tied or in the reverse order with probability at
  most $1/(2n(y - x)^2)$.

**Reading.** A judge without noise who rounds to the nearest integer, rounding half-integers up, is
wrong by $\|x\|$ however often it is asked. If $x < y$ round to the same integer, it gives both
qualities the same grade for every number of questions. A judge who draws a fresh independent noise
$U$ uniform on $[0, 1)$ for each question and gives $\lfloor x + U \rfloor$ has the least variance
among integer-valued grades with mean $x$. The average of $n \ge 1$ such grades has mean $x$ and
mean squared error $\{x\}(1 - \{x\})/n$: by the criterion $n\|x\| > 1 - \|x\|$, averaging has the
smaller mean squared error than the nearest integer from $n = 2$ when $\|x\| = 2/5$, from $n = 3$
when $\|x\| = 3/10$ and from $n = 10$ when $\|x\| = 1/10$. On a coarse scale the variation of these
grades is then not only a defect: it carries the fraction. More generally, an integrable noise gives
the same bias at every quality exactly when its fractional part is uniform; that bias is
$\mathbb{E}\lfloor V \rfloor$ and need not be zero. The scale here is all the integers. On a scale
with a lowest and a highest whole number, the same uniform noise keeps the grade on the scale when
$x$ lies between these numbers (not formalized). Not claimed: that real judges have this noise,
comparisons with other biased ways of grading, or conclusions for grades that are cut at the ends of
a scale.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024, §24.1.1, pp. 477–478, for squared error on a scalar grid,
  <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> (not read; unverified).
* G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed. (2002), the display following
  Definition 7.3.2 (not read; unverified).
* M. P. Connolly, N. J. Higham and T. Mary, *Stochastic rounding and its probabilistic backward
  error analysis*, SIAM J. Sci. Comput. 43(1):A566–A585 (2021) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.IntegerGrades

open MeasureTheory ProbabilityTheory

-- Adding `a ∈ [0, 1)` to `v` raises its floor by one exactly when `a + {v} ≥ 1`.
private theorem floor_add_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (v : ℝ) :
    (⌊a + v⌋ : ℝ) = ⌊v⌋ + if 1 ≤ a + Int.fract v then 1 else 0 := by
  have hf0 := Int.fract_nonneg v
  have hf1 := Int.fract_lt_one v
  have hv : v = ⌊v⌋ + Int.fract v := (Int.floor_add_fract v).symm
  split_ifs with h
  · have : ⌊a + v⌋ = ⌊v⌋ + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [this]
    push_cast
    ring
  · have : ⌊a + v⌋ = ⌊v⌋ := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    rw [this, add_zero]

-- The integral over `[0, 1)` of `a + b` times the indicator of `[t, ∞)`, for `0 ≤ t ≤ 1`.
private theorem integral_add_mul_indicator (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ u in Set.Ico (0 : ℝ) 1, (a + b * (Set.Ici t).indicator 1 u) = a + b * (1 - t) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  have hc : ∀ c : ℝ, Integrable (fun _ : ℝ => c) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    fun c => integrable_const c
  have hint : Integrable (fun u : ℝ => (Set.Ici t).indicator (1 : ℝ → ℝ) u)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    (hc 1).indicator measurableSet_Ici
  rw [integral_add (hc a) (hint.const_mul b), integral_const_mul,
    integral_indicator_one measurableSet_Ici, integral_const]
  have h1 : (volume.restrict (Set.Ico (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [Measure.real]
  have h2 : (volume.restrict (Set.Ico (0 : ℝ) 1)).real (Set.Ici t) = 1 - t := by
    have hs : Set.Ici t ∩ Set.Ico (0 : ℝ) 1 = Set.Ico t 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, by linarith, h3⟩
    rw [measureReal_restrict_apply measurableSet_Ici, hs, Real.volume_real_Ico_of_le ht1]
  rw [h1, h2, smul_eq_mul, one_mul]

-- The uniform law on `[0, 1)` gives `[s, ∞)` the weight `min 1 (max 0 (1 - s))`.
private theorem uniform_real_Ici (s : ℝ) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).real (Set.Ici s) = min 1 (max 0 (1 - s)) := by
  rw [measureReal_restrict_apply measurableSet_Ici]
  rcases le_or_gt s 0 with h | h
  · have hs : Set.Ici s ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 1 := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
      constructor
      · rintro ⟨-, h2⟩
        exact h2
      · rintro ⟨h1, h3⟩
        exact ⟨by linarith, h1, h3⟩
    rw [hs, Real.volume_real_Ico_of_le zero_le_one, max_eq_right (by linarith),
      min_eq_left (by linarith)]
    norm_num
  · rcases le_or_gt s 1 with h' | h'
    · have hs : Set.Ici s ∩ Set.Ico (0 : ℝ) 1 = Set.Ico s 1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
        constructor
        · rintro ⟨h1, -, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨h1, by linarith, h3⟩
      rw [hs, Real.volume_real_Ico_of_le h', max_eq_right (by linarith),
        min_eq_right (by linarith)]
    · have hs : Set.Ici s ∩ Set.Ico (0 : ℝ) 1 = ∅ := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico, Set.mem_empty_iff_false,
          iff_false, not_and, not_lt]
        intro h1 _
        linarith
      rw [hs, measureReal_empty, max_eq_left (by linarith), min_eq_right zero_le_one]

/-- **For an integer-valued random variable $G$ with finite second moment and mean $x$, the variance
of $G$ is at least $\{x\}(1 - \{x\})$, with equality exactly when $G$ takes only the values
$\lfloor x \rfloor$ and $\lfloor x \rfloor + 1$; for an integer $x$ the least variance is $0$,
reached only by the constant $x$.** Let $G$ be a real random variable on a probability space, with
$\mathbb{E}[G^2] < \infty$ and with integer values almost surely, and let $x = \mathbb{E}[G]$. For a
real $t$, $\lfloor t \rfloor$ is the largest integer at most $t$ and
$\{t\} = t - \lfloor t \rfloor \in [0, 1)$ is its fractional part.

1. $\operatorname{Var}(G) \ge \{x\}(1 - \{x\})$.
2. $\operatorname{Var}(G) = \{x\}(1 - \{x\})$ if and only if, almost surely, $G = \lfloor x \rfloor$
   or $G = \lfloor x \rfloor + 1$.
3. If $x$ is an integer, then $\operatorname{Var}(G) = 0$ if and only if $G = x$ almost surely.

Source: derived here, except that for a law with finitely many values items 1 and 2 are a case of a
theorem of the library on unbiased rounding to a grid, whose formula for the mass of the upper level
also gives item 3 for such laws. That theorem cites Y. Polyanskiy and Y. Wu, *Information Theory:
From Coding to Learning*, author edition of August 16, 2024, §24.1.1, pp. 477–478, for squared error
on a scalar grid, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> (not read;
unverified); the unbiased randomized optimum, the excess identity and the support characterization
are proved in the library, and they concern a different constraint from deterministic nearest-level
reconstruction. -/
theorem least_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → ℝ} (hG : MemLp G 2 μ) (hint : ∀ᵐ ω ∂μ, ∃ k : ℤ, G ω = k) :
    Int.fract (μ[G]) * (1 - Int.fract (μ[G])) ≤ variance G μ ∧
    (variance G μ = Int.fract (μ[G]) * (1 - Int.fract (μ[G])) ↔
      ∀ᵐ ω ∂μ, G ω = ⌊μ[G]⌋ ∨ G ω = ⌊μ[G]⌋ + 1) ∧
    (Int.fract (μ[G]) = 0 → (variance G μ = 0 ↔ ∀ᵐ ω ∂μ, G ω = μ[G])) := by
  set x := μ[G] with hx
  set m : ℝ := ((⌊x⌋ : ℤ) : ℝ) with hm
  have hf : Int.fract x = x - m := rfl
  have hGi : Integrable G μ := hG.integrable one_le_two
  have hG2 : Integrable (fun ω => G ω ^ 2) μ := hG.integrable_sq
  have hprod : Integrable (fun ω => (G ω - m) * (G ω - m - 1)) μ := by
    have : (fun ω => (G ω - m) * (G ω - m - 1)) =
        fun ω => G ω ^ 2 - (2 * m + 1) * G ω + m * (m + 1) := by
      funext ω
      ring
    rw [this]
    exact (hG2.sub (hGi.const_mul _)).add (integrable_const _)
  have hnn : 0 ≤ᵐ[μ] fun ω => (G ω - m) * (G ω - m - 1) := by
    filter_upwards [hint] with ω ⟨k, hk⟩
    rw [hk]
    rcases le_or_gt k ⌊x⌋ with h | h
    · have : (k : ℝ) ≤ m := by rw [hm]; exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : m + 1 ≤ (k : ℝ) := by rw [hm]; exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have hkey : variance G μ - Int.fract x * (1 - Int.fract x) =
      ∫ ω, (G ω - m) * (G ω - m - 1) ∂μ := by
    have : (fun ω => (G ω - m) * (G ω - m - 1)) =
        fun ω => G ω ^ 2 - (2 * m + 1) * G ω + m * (m + 1) := by
      funext ω
      ring
    have i1 : Integrable (fun ω => G ω ^ 2 - (2 * m + 1) * G ω) μ := hG2.sub (hGi.const_mul _)
    rw [variance_eq_sub hG, this, integral_add i1 (integrable_const _),
      integral_sub hG2 (hGi.const_mul _), integral_const_mul, integral_const, hf]
    simp only [Pi.pow_apply, probReal_univ, smul_eq_mul, ← hx]
    ring
  have hiff : variance G μ = Int.fract x * (1 - Int.fract x) ↔
      ∀ᵐ ω ∂μ, G ω = ⌊x⌋ ∨ G ω = ⌊x⌋ + 1 := by
    rw [← sub_eq_zero, hkey, integral_eq_zero_iff_of_nonneg_ae hnn hprod]
    constructor
    · intro h
      filter_upwards [h] with ω hω
      rcases mul_eq_zero.1 hω with h1 | h1
      · left; linarith
      · right; linarith
    · intro h
      filter_upwards [h] with ω hω
      rcases hω with h1 | h1
      · simp [h1, hm]
      · simp [h1, hm]
  refine ⟨by linarith [integral_nonneg_of_ae hnn], hiff, fun h0 => ?_⟩
  have hmx : m = x := by linarith
  rw [h0, sub_zero, mul_one] at hiff
  rw [hiff]
  constructor
  · intro h
    -- the grade is `x` or `x + 1`, and its mean is `x`, so it is `x`
    have hge : 0 ≤ᵐ[μ] fun ω => G ω - x := by
      filter_upwards [h] with ω hω
      rcases hω with h1 | h1
      · simp only [Pi.zero_apply]; rw [h1]; linarith
      · simp only [Pi.zero_apply]; rw [h1]; linarith
    have hz : ∫ ω, (G ω - x) ∂μ = 0 := by
      rw [integral_sub hGi (integrable_const x), integral_const, ← hx]
      simp
    have := (integral_eq_zero_iff_of_nonneg_ae hge (hGi.sub (integrable_const x))).1 hz
    filter_upwards [this] with ω hω
    simp only [Pi.zero_apply] at hω
    linarith
  · intro h
    filter_upwards [h] with ω hω
    left
    rw [hω, ← hm, hmx]

/-- **For a noise $U$ uniform on $[0, 1)$ and every real $x$, the integer grade
$\lfloor x + U \rfloor$ has mean $x$ and variance $\{x\}(1 - \{x\})$.** For a real $t$,
$\lfloor t \rfloor$ is the largest integer at most $t$ and
$\{t\} = t - \lfloor t \rfloor \in [0, 1)$ is its fractional part.

1. $\int_0^1 \lfloor x + u \rfloor \, du = x$.
2. $\int_0^1 (\lfloor x + u \rfloor - x)^2 \, du = \{x\}(1 - \{x\})$.

Source: derived here for the floor of $x$ plus uniform noise, except that both formulas for the
resulting law on two values, $\lfloor x \rfloor + 1$ with probability $\{x\}$ and
$\lfloor x \rfloor$ with the rest, are cases of the library's theorem on unbiased rounding to a
grid, which cites Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of August 16, 2024, §24.1.1, pp. 477–478, for squared error on a scalar grid (not read;
unverified) and is proved in the library; and that the mean is also a case of a theorem of the
library that generalises M. P. Connolly, N. J. Higham and T. Mary, *Stochastic rounding and its
probabilistic backward error analysis*, SIAM J. Sci. Comput. 43(1):A566–A585 (2021), §1, (1.1)–(1.2)
(proportional mode 2), and §2, (2.4a)–(2.4b), stated there for a binary floating-point system,
https://eprints.maths.manchester.ac.uk/2763/1/paper.pdf (not read; unverified). -/
theorem noise_before_rounding (x : ℝ) :
    ∫ u in Set.Ico (0 : ℝ) 1, (⌊x + u⌋ : ℝ) = x ∧
    ∫ u in Set.Ico (0 : ℝ) 1, ((⌊x + u⌋ : ℝ) - x) ^ 2 = Int.fract x * (1 - Int.fract x) := by
  set f := Int.fract x with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  have hx : x = ⌊x⌋ + f := (Int.floor_add_fract x).symm
  have hpt : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      (⌊x + u⌋ : ℝ) = ⌊x⌋ + (Set.Ici (1 - f)).indicator 1 u := by
    intro u hu
    rw [add_comm, floor_add_eq hu.1 hu.2, Set.indicator_apply]
    simp only [Set.mem_Ici, Pi.one_apply]
    congr 1
    exact if_congr ⟨fun h => by linarith, fun h => by linarith⟩ rfl rfl
  constructor
  · rw [setIntegral_congr_fun measurableSet_Ico hpt]
    have := integral_add_mul_indicator (⌊x⌋ : ℝ) 1 (1 - f) (by linarith) (by linarith)
    simp only [one_mul] at this
    rw [this]
    linarith
  · have hpt2 : ∀ u ∈ Set.Ico (0 : ℝ) 1, ((⌊x + u⌋ : ℝ) - x) ^ 2 =
        f ^ 2 + (1 - 2 * f) * (Set.Ici (1 - f)).indicator 1 u := by
      intro u hu
      rw [hpt u hu]
      by_cases h : u ∈ Set.Ici (1 - f)
      · rw [Set.indicator_of_mem h]
        simp only [Pi.one_apply]
        rw [show (⌊x⌋ : ℝ) + 1 - x = 1 - f by linarith]
        ring
      · rw [Set.indicator_of_notMem h]
        rw [show (⌊x⌋ : ℝ) + 0 - x = -f by linarith]
        ring
    rw [setIntegral_congr_fun measurableSet_Ico hpt2,
      integral_add_mul_indicator _ _ (1 - f) (by linarith) (by linarith)]
    ring

/-- **For an integrable random variable $V$, the bias $\mathbb{E}\lfloor x + V \rfloor - x$ is the
same number for every real $x$ if and only if the fractional part $\{V\}$ is uniform on $[0, 1)$.**
Let $V$ be an integrable real random variable on a probability space. For a real $t$,
$\lfloor t \rfloor$ is the largest integer at most $t$ and
$\{t\} = t - \lfloor t \rfloor \in [0, 1)$ is its fractional part. Then
$\mathbb{E}\lfloor x + V \rfloor - x = c$ for one number $c$ and every real $x$ if and only if the
law of $\{V\}$ is the uniform law on $[0, 1)$. The number is then $c = \mathbb{E}\lfloor V \rfloor$,
the value at $x = 0$; for $V$ uniform on $[0, 1)$ it is $0$. No bound on $V$ and no value of its
mean is assumed.

Source: derived here. -/
theorem constant_bias_iff_uniform_fract {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → ℝ} (hV : Integrable V μ) :
    (∃ c : ℝ, ∀ x : ℝ, ∫ ω, (⌊x + V ω⌋ : ℝ) ∂μ - x = c) ↔
      μ.map (fun ω => Int.fract (V ω)) = volume.restrict (Set.Ico 0 1) := by
  have hVm : AEMeasurable V μ := hV.aemeasurable
  set F : Ω → ℝ := fun ω => Int.fract (V ω) with hF
  have hFm : AEMeasurable F μ := measurable_fract.comp_aemeasurable hVm
  set ν := μ.map F with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hfl : ∀ a : ℝ, Integrable (fun ω => (⌊a + V ω⌋ : ℝ)) μ := by
    intro a
    have hm : Measurable (fun v : ℝ => (⌊a + v⌋ : ℝ)) := by fun_prop
    refine Integrable.mono' ((integrable_const (|a| + 1)).add hV.abs)
      (hm.comp_aemeasurable hVm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    have h1 := Int.floor_le (a + V ω)
    have h2 := Int.lt_floor_add_one (a + V ω)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> cases abs_cases a <;> cases abs_cases (V ω) <;> simp only [Pi.add_apply] <;>
      linarith
  have hfl0 : Integrable (fun ω => (⌊V ω⌋ : ℝ)) μ := by simpa using hfl 0
  -- the mean of the floor of `a + V` for `0 ≤ a < 1`
  have hmean : ∀ a, 0 ≤ a → a < 1 →
      ∫ ω, (⌊a + V ω⌋ : ℝ) ∂μ = ∫ ω, (⌊V ω⌋ : ℝ) ∂μ + ν.real (Set.Ici (1 - a)) := by
    intro a ha0 ha1
    have hpt : (fun ω => (⌊a + V ω⌋ : ℝ)) =
        fun ω => (⌊V ω⌋ : ℝ) + (Set.Ici (1 - a)).indicator 1 (F ω) := by
      funext ω
      rw [floor_add_eq ha0 ha1, Set.indicator_apply]
      simp only [Set.mem_Ici, Pi.one_apply, hF]
      congr 1
      exact if_congr ⟨fun h => by linarith, fun h => by linarith⟩ rfl rfl
    have hind : ∫ ω, (Set.Ici (1 - a)).indicator (1 : ℝ → ℝ) (F ω) ∂μ =
        ν.real (Set.Ici (1 - a)) := by
      rw [hν, ← integral_map hFm, integral_indicator_one measurableSet_Ici]
      exact ((measurable_const.indicator measurableSet_Ici).aestronglyMeasurable)
    have hint : Integrable (fun ω => (Set.Ici (1 - a)).indicator (1 : ℝ → ℝ) (F ω)) μ := by
      refine Integrable.mono' (integrable_const 1)
        ((measurable_const.indicator measurableSet_Ici).comp_aemeasurable
          hFm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp
    rw [hpt, integral_add hfl0 hint, hind]
  -- the weights of `[s, ∞)` under the law of the fractional part
  have hν0 : ∀ s, s ≤ 0 → ν.real (Set.Ici s) = 1 := by
    intro s hs
    have : F ⁻¹' Set.Ici s = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true, hF]
      linarith [Int.fract_nonneg (V ω)]
    rw [Measure.real, hν, Measure.map_apply_of_aemeasurable hFm measurableSet_Ici, this]
    simp
  have hν1 : ∀ s, 1 ≤ s → ν.real (Set.Ici s) = 0 := by
    intro s hs
    have : F ⁻¹' Set.Ici s = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_le, hF]
      linarith [Int.fract_lt_one (V ω)]
    rw [Measure.real, hν, Measure.map_apply_of_aemeasurable hFm measurableSet_Ici, this]
    simp
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c = ∫ ω, (⌊V ω⌋ : ℝ) ∂μ := by
      have := hc 0
      rw [hmean 0 le_rfl zero_lt_one, sub_zero, sub_zero, hν1 1 le_rfl] at this
      linarith
    have hmid : ∀ t, 0 < t → t ≤ 1 → ν.real (Set.Ici t) = 1 - t := by
      intro t ht0 ht1
      have := hc (1 - t)
      rw [hmean (1 - t) (by linarith) (by linarith), sub_sub_cancel] at this
      linarith
    have hall : ∀ s, ν.real (Set.Ici s) = min 1 (max 0 (1 - s)) := by
      intro s
      rcases le_or_gt s 0 with h | h
      · rw [hν0 s h, max_eq_right (by linarith), min_eq_left (by linarith)]
      · rcases le_or_gt s 1 with h' | h'
        · rw [hmid s h h', max_eq_right (by linarith), min_eq_right (by linarith)]
        · rw [hν1 s h'.le, max_eq_left (by linarith), min_eq_right zero_le_one]
    refine Measure.ext_of_Ici ν _ fun s => ?_
    have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 (by simp)
    rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ _),
      hall, uniform_real_Ici]
  · intro hlaw
    refine ⟨∫ ω, (⌊V ω⌋ : ℝ) ∂μ, fun x => ?_⟩
    set a := Int.fract x with ha
    have ha0 : 0 ≤ a := Int.fract_nonneg x
    have ha1 : a < 1 := Int.fract_lt_one x
    have hx : x = ⌊x⌋ + a := (Int.floor_add_fract x).symm
    have hshift : (fun ω => (⌊x + V ω⌋ : ℝ)) = fun ω => (⌊x⌋ : ℝ) + ⌊a + V ω⌋ := by
      funext ω
      rw [show x + V ω = (⌊x⌋ : ℝ) + (a + V ω) by linarith, Int.floor_intCast_add]
      push_cast
      ring
    rw [hshift, integral_add (integrable_const _) (hfl a), integral_const, hmean a ha0 ha1, hlaw,
      uniform_real_Ici, max_eq_right (by linarith), min_eq_right (by linarith)]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    linarith

-- One noisy grade: square-integrable, with mean `x` and variance `{x}(1 - {x})`.
private theorem grade_facts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → ℝ}
    (hU : HasLaw U (volume.restrict (Set.Ico 0 1)) μ) (x : ℝ) :
    MemLp (fun ω => (⌊x + U ω⌋ : ℝ)) 2 μ ∧ μ[fun ω => (⌊x + U ω⌋ : ℝ)] = x ∧
      variance (fun ω => (⌊x + U ω⌋ : ℝ)) μ = Int.fract x * (1 - Int.fract x) := by
  have hg : Measurable (fun u : ℝ => (⌊x + u⌋ : ℝ)) := by fun_prop
  have hmean : μ[fun ω => (⌊x + U ω⌋ : ℝ)] = x := by
    have h := hU.integral_comp (f := fun u : ℝ => (⌊x + u⌋ : ℝ)) hg.aestronglyMeasurable
    rw [Function.comp_def] at h
    rw [h]
    exact (noise_before_rounding x).1
  refine ⟨?_, hmean, ?_⟩
  · have hb : MemLp (fun u : ℝ => (⌊x + u⌋ : ℝ)) 2 (volume.restrict (Set.Ico 0 1)) := by
      refine MemLp.of_bound hg.aestronglyMeasurable (|x| + 1)
        (ae_restrict_of_forall_mem measurableSet_Ico fun u hu => ?_)
      have h1 := Int.floor_le (x + u)
      have h2 := Int.lt_floor_add_one (x + u)
      have hu0 : 0 ≤ u := hu.1
      have hu1 : u < 1 := hu.2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> cases abs_cases x <;> linarith
    exact hU.memLp_comp hb
  · have hae : AEMeasurable (fun ω => (⌊x + U ω⌋ : ℝ)) μ := hg.comp_aemeasurable hU.aemeasurable
    rw [variance_eq_integral hae, hmean]
    have hm2 : Measurable (fun u : ℝ => ((⌊x + u⌋ : ℝ) - x) ^ 2) := by fun_prop
    have h := hU.integral_comp (f := fun u : ℝ => ((⌊x + u⌋ : ℝ) - x) ^ 2) hm2.aestronglyMeasurable
    rw [Function.comp_def] at h
    rw [h]
    exact (noise_before_rounding x).2

/-- **For $n \ge 1$ pairwise independent noises $U_1, \dots, U_n$ uniform on $[0, 1)$ and a real
$x$, the average of the grades $\lfloor x + U_i \rfloor$ has mean squared error
$\{x\}(1 - \{x\})/n \le 1/(4n)$, and this is smaller than the squared error $\|x\|^2$ of the nearest
integer exactly when $n\|x\| > 1 - \|x\|$.** For a real $t$, $\lfloor t \rfloor$ is the largest
integer at most $t$ and $\{t\} = t - \lfloor t \rfloor \in [0, 1)$ is its fractional part. Let
$r(x)$ be a nearest integer to $x$ (the larger one for a half-integer) and $\|x\| = |x - r(x)|$; it
is $1/2$ at a half-integer whichever way it is rounded. The number $(x - r(x))^2 = \|x\|^2$ is the
squared error of a judge who always gives the nearest integer; repeating the question does not
change it. Let $A = \frac{1}{n} \sum_{i=1}^n \lfloor x + U_i \rfloor$.

1. $\mathbb{E}[(A - x)^2] = \{x\}(1 - \{x\})/n$.
2. $\{x\}(1 - \{x\})/n \le 1/(4n)$.
3. $\{x\}(1 - \{x\})/n < (x - r(x))^2$ if and only if $1 - \|x\| < n\|x\|$.

Source: derived here, except for the identity that the mean squared error of an unbiased estimator
is its variance, used in item 1, which the library attributes to the display following Definition
7.3.2 of G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed. (2002) (not read;
unverified). The variance of a sample mean of pairwise independent variables is a theorem of the
library. -/
theorem average_of_noisy_grades {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {U : Fin n → Ω → ℝ}
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Ico 0 1)) μ)
    (hind : Set.Pairwise (Finset.univ : Finset (Fin n)) fun i j => IndepFun (U i) (U j) μ)
    (x : ℝ) :
    ∫ ω, ((∑ i, (⌊x + U i ω⌋ : ℝ)) / n - x) ^ 2 ∂μ = Int.fract x * (1 - Int.fract x) / n ∧
    Int.fract x * (1 - Int.fract x) / n ≤ 1 / (4 * n) ∧
    (Int.fract x * (1 - Int.fract x) / n < (x - round x) ^ 2 ↔
      1 - |x - round x| < n * |x - round x|) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure μ := (hU ⟨0, hn⟩).isProbabilityMeasure
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set f := Int.fract x with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  have hg : Measurable (fun u : ℝ => (⌊x + u⌋ : ℝ)) := by fun_prop
  have hfacts := fun i => grade_facts (hU i) x
  have hind' : Set.Pairwise (Finset.univ : Finset (Fin n)) fun i j =>
      IndepFun (fun ω => (⌊x + U i ω⌋ : ℝ)) (fun ω => (⌊x + U j ω⌋ : ℝ)) μ :=
    fun i hi j hj hij => (hind hi hj hij).comp hg hg
  have hvar := variance_sample_mean_of_pairwise (X := fun i ω => (⌊x + U i ω⌋ : ℝ))
    (fun i => (hfacts i).1) hind' (fun i => (hfacts i).2.2)
  rw [Fintype.card_fin] at hvar
  have hfm : ∀ i, ∫ ω, (⌊x + U i ω⌋ : ℝ) ∂μ = x := fun i => (hfacts i).2.1
  have hmeanavg : μ[fun ω => (∑ i, (⌊x + U i ω⌋ : ℝ)) / n] = x := by
    have h := integral_sample_mean (X := fun i ω => (⌊x + U i ω⌋ : ℝ))
      (fun i => (hfacts i).1.integrable one_le_two) hfm
    rwa [Fintype.card_fin] at h
  have hmeas : AEMeasurable (fun ω => (∑ i, (⌊x + U i ω⌋ : ℝ)) / n) μ := by
    have h1 : ∀ i, AEMeasurable (fun ω => (⌊x + U i ω⌋ : ℝ)) μ :=
      fun i => hg.comp_aemeasurable (hU i).aemeasurable
    have h2 : AEMeasurable (fun ω => ∑ i, (⌊x + U i ω⌋ : ℝ)) μ := by
      have h3 := Finset.aemeasurable_sum Finset.univ fun i _ => h1 i
      rw [Finset.sum_fn] at h3
      exact h3
    exact h2.div_const _
  have hv4 : f * (1 - f) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * f - 1)]
  refine ⟨?_, ?_, ?_⟩
  · rw [variance_eq_integral hmeas, hmeanavg] at hvar
    exact hvar
  · rw [div_le_div_iff₀ hn0 (by positivity)]
    nlinarith
  · have hd : |x - round x| = min f (1 - f) := abs_sub_round_eq_min x
    have hsq : (x - round x) ^ 2 = |x - round x| ^ 2 := (sq_abs _).symm
    set d := |x - round x| with hdd
    have hd0 : 0 ≤ d := abs_nonneg _
    have hvd : f * (1 - f) = d * (1 - d) := by
      rcases le_total f (1 - f) with h | h
      · rw [hd, min_eq_left h]
      · rw [hd, min_eq_right h]
        ring
    rw [hsq, hvd, div_lt_iff₀ hn0]
    constructor
    · intro h
      rcases hd0.eq_or_lt with h0 | h0
      · rw [← h0] at h
        simp at h
      · nlinarith
    · intro h
      have h0 : 0 < d := by
        by_contra h0
        have : d = 0 := le_antisymm (not_lt.1 h0) hd0
        rw [this] at h
        simp at h
        linarith
      nlinarith

/-- **For $n \ge 1$, reals $x < y$ and $2n$ pairwise independent noises uniform on $[0, 1)$, the
probability that the average of $n$ grades $\lfloor y + V_i \rfloor$ is at most the average of $n$
grades $\lfloor x + U_i \rfloor$ is at most
$(\{x\}(1 - \{x\}) + \{y\}(1 - \{y\}))/(n(y - x)^2) \le 1/(2n(y - x)^2)$.** For a real $t$,
$\lfloor t \rfloor$ is the largest integer at most $t$ and
$\{t\} = t - \lfloor t \rfloor \in [0, 1)$ is its fractional part. Let
$U_1, \dots, U_n, V_1, \dots, V_n$ be pairwise independent random variables, each uniform on
$[0, 1)$, and let $A_x = \frac{1}{n} \sum_{i=1}^n \lfloor x + U_i \rfloor$ and
$A_y = \frac{1}{n} \sum_{i=1}^n \lfloor y + V_i \rfloor$.

1. $P(A_y \le A_x) \le (\{x\}(1 - \{x\}) + \{y\}(1 - \{y\}))/(n(y - x)^2)$.
2. $(\{x\}(1 - \{x\}) + \{y\}(1 - \{y\}))/(n(y - x)^2) \le 1/(2n(y - x)^2)$.

Source: derived here, by Chebyshev's inequality for the difference of the two averages. -/
theorem order_of_two_qualities {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {U V : Fin n → Ω → ℝ}
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Ico 0 1)) μ)
    (hV : ∀ i, HasLaw (V i) (volume.restrict (Set.Ico 0 1)) μ)
    (hind : Set.Pairwise (Finset.univ : Finset (Fin n ⊕ Fin n)) fun i j =>
      IndepFun (Sum.elim U V i) (Sum.elim U V j) μ) {x y : ℝ} (hxy : x < y) :
    μ.real {ω | (∑ i, (⌊y + V i ω⌋ : ℝ)) / n ≤ (∑ i, (⌊x + U i ω⌋ : ℝ)) / n} ≤
      (Int.fract x * (1 - Int.fract x) + Int.fract y * (1 - Int.fract y)) /
        (n * (y - x) ^ 2) ∧
    (Int.fract x * (1 - Int.fract x) + Int.fract y * (1 - Int.fract y)) / (n * (y - x) ^ 2) ≤
      1 / (2 * n * (y - x) ^ 2) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure μ := (hU ⟨0, hn⟩).isProbabilityMeasure
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < y - x := by linarith
  set vx := Int.fract x * (1 - Int.fract x) with hvx
  set vy := Int.fract y * (1 - Int.fract y) with hvy
  have hvx4 : vx ≤ 1 / 4 := by
    rw [hvx]; nlinarith [sq_nonneg (2 * Int.fract x - 1)]
  have hvy4 : vy ≤ 1 / 4 := by
    rw [hvy]; nlinarith [sq_nonneg (2 * Int.fract y - 1)]
  refine ⟨?_, ?_⟩
  swap
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (y - x), mul_pos hn0 (pow_pos hc 2)]
  -- the signed grades: minus the grades of `x`, plus the grades of `y`
  set h : Fin n ⊕ Fin n → ℝ → ℝ :=
    Sum.elim (fun _ u => -(⌊x + u⌋ : ℝ)) (fun _ u => (⌊y + u⌋ : ℝ)) with hh
  set Z : Fin n ⊕ Fin n → Ω → ℝ := fun j ω => h j (Sum.elim U V j ω) with hZ
  have hhm : ∀ j, Measurable (h j) := by
    intro j
    cases j with
    | inl i => exact (show Measurable (fun u : ℝ => -(⌊x + u⌋ : ℝ)) by fun_prop)
    | inr i => exact (show Measurable (fun u : ℝ => (⌊y + u⌋ : ℝ)) by fun_prop)
  have hZind : ∀ i j, i ≠ j → IndepFun (Z i) (Z j) μ := fun i j hij =>
    (hind (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) hij).comp
      (hhm i) (hhm j)
  have hZ2 : ∀ j, MemLp (Z j) 2 μ ∧ variance (Z j) μ = (Sum.elim (fun _ => vx) (fun _ => vy) j)
      ∧ μ[Z j] = Sum.elim (fun _ => -x) (fun _ => y) j := by
    intro j
    cases j with
    | inl i =>
      obtain ⟨h1, h2, h3⟩ := grade_facts (hU i) x
      refine ⟨h1.neg, ?_, ?_⟩
      · change variance (fun ω => -(⌊x + U i ω⌋ : ℝ)) μ = vx
        rw [variance_fun_neg, h3]
      · change ∫ ω, -(⌊x + U i ω⌋ : ℝ) ∂μ = -x
        rw [integral_neg, h2]
    | inr i =>
      obtain ⟨h1, h2, h3⟩ := grade_facts (hV i) y
      exact ⟨h1, h3, h2⟩
  set D : Ω → ℝ := fun ω => (1 / n) * ∑ j, Z j ω with hD
  have hDeq : ∀ ω, D ω = (∑ i, (⌊y + V i ω⌋ : ℝ)) / n - (∑ i, (⌊x + U i ω⌋ : ℝ)) / n := by
    intro ω
    simp only [hD, hZ, hh, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_neg_distrib]
    ring
  have hS2 : MemLp (fun ω => ∑ j, Z j ω) 2 μ := memLp_finsetSum _ fun j _ => (hZ2 j).1
  have hD2 : MemLp D 2 μ := hS2.const_mul _
  have hvarS : variance (fun ω => ∑ j, Z j ω) μ = n * vx + n * vy := by
    have := IndepFun.variance_sum (s := Finset.univ) (fun j _ => (hZ2 j).1)
      (fun i _ j _ hij => hZind i j hij)
    rw [Finset.sum_fn] at this
    rw [this, Fintype.sum_sum_type]
    simp only [fun j => (hZ2 j).2.1, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvarD : variance D μ = (vx + vy) / n := by
    rw [hD, variance_const_mul, hvarS]
    field_simp
  have hmeanD : μ[D] = y - x := by
    rw [hD, integral_const_mul, integral_finsetSum _ fun j _ => (hZ2 j).1.integrable one_le_two,
      Fintype.sum_sum_type]
    simp only [fun j => (hZ2 j).2.2, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hsub : {ω | (∑ i, (⌊y + V i ω⌋ : ℝ)) / n ≤ (∑ i, (⌊x + U i ω⌋ : ℝ)) / n} ⊆
      {ω | y - x ≤ |D ω - μ[D]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hmeanD, hDeq]
    rw [abs_sub_comm]
    exact le_abs.2 (Or.inl (by linarith))
  have hcheb := meas_ge_le_variance_div_sq hD2 hc
  calc μ.real {ω | (∑ i, (⌊y + V i ω⌋ : ℝ)) / n ≤ (∑ i, (⌊x + U i ω⌋ : ℝ)) / n}
      ≤ μ.real {ω | y - x ≤ |D ω - μ[D]|} := measureReal_mono hsub
    _ ≤ variance D μ / (y - x) ^ 2 :=
        ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
    _ = (vx + vy) / (n * (y - x) ^ 2) := by
        rw [hvarD]
        field_simp

end MathlibExt.Probability.Statistics.IntegerGrades
