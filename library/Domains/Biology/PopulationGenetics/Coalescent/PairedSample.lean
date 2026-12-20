/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.VariableSFS
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Two copies from each of two populations

At one polarized site record the two counts of derived copies. A daughter pair either
reaches the split separately or coalesces before reaching the split. The two survival decisions
are independent (isolated branches). The ancestral sample is exchangeable: when only one
lineage arrives from a daughter, retain the first of its two ancestral slots and give that
slot's state to both tips. The unused slot is an auxiliary sample, not another daughter edge.
Thus a uniformly placed ancestral mark can be restricted from four slots even when only two
or three reach the split. The daughter contribution counts marks below the split instead.

All lengths are in generations. The seven entries of `holdingForm` are *coefficients*
per unit mutation rate, not finite-rate probabilities. Ancestral holding times need not be
those of a constant-size population. At finite rates `Experiment.observedPMF` gives a joint
law: zero hits go to the residual, one hit is classified by its descendant copies, and only
multiple hits are scored by a chosen kernel. `Experiment.observed_firstOrder` proves all seven
slopes without specifying a finite-rate multiple-hit convention.

Source: P. Sjödin, J. McKenna and M. Jakobsson, “Estimating divergence times from DNA
sequences”, *Genetics* 217 (2021), iyab008, Theory, Table 2, equations (1)–(2), and Appendix,
<https://doi.org/10.1093/genetics/iyab008>.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.PairedSample

open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS

/-- A segregating observation records the ordered pair of derived-copy counts in two samples of
two copies each. The seven possibilities are (1,0), (0,1), (2,0), (0,2), (1,1), (2,1), and (1,2);
(0,0) and (2,2) are monomorphic. -/
inductive Pattern where
  | p10 | p01 | p20 | p02 | p11 | p21 | p12
  deriving DecidableEq

instance : Fintype Pattern where
  elems := {.p10, .p01, .p20, .p02, .p11, .p21, .p12}
  complete p := by cases p <;> decide

/-- The count pair of the outcome `pij` is `(i,j)`: `i` derived copies in population 1 and `j` in
population 2, out of two sampled copies in each. -/
def Pattern.counts : Pattern → ℕ × ℕ
  | .p10 => (1, 0) | .p01 => (0, 1) | .p20 => (2, 0) | .p02 => (0, 2)
  | .p11 => (1, 1) | .p21 => (2, 1) | .p12 => (1, 2)

/-- Exchange population labels in a segregating observation: `p10 ↔ p01`, `p20 ↔ p02`, `p21 ↔
p12`, and `p11` is fixed. -/
def Pattern.swap : Pattern → Pattern
  | .p10 => .p01 | .p01 => .p10 | .p20 => .p02 | .p02 => .p20
  | .p11 => .p11 | .p21 => .p12 | .p12 => .p21

/-- Count placements of `a` marks among two ancestral slots that yield `i` marked daughter tips.
If both lineages survive, this is `choose 2 a` when `i = a` and zero otherwise. If they coalesce,
both tips inherit the first slot: the count is `choose 1 a` for `i = 0`, `choose 1 (a−1)` for `i =
2` and `a > 0`, and zero otherwise. -/
def slotWays (survives : Bool) (i a : ℕ) : ℕ :=
  if survives then if i = a then Nat.choose 2 a else 0
  else if i = 0 then Nat.choose 1 a else if i = 2 ∧ 0 < a then Nat.choose 1 (a - 1) else 0

/-- Restrict an exchangeable four-slot sample with `r` marked slots to the arriving lineages.
For `r ≤ 4` the numerator counts subsets giving `(i,j)` and the denominator counts all
size-`r` subsets. For `r > 4`, division by zero gives zero, not a conditional law. -/
noncomputable def restriction (u v : Bool) (i j r : ℕ) : ℝ :=
  (∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
    if a + b = r then slotWays u i a * slotWays v j b else 0 : ℕ) / (Nat.choose 4 r : ℝ)

/-- Daughter edge length on which one mark subtends `i` sampled copies. With split time `t`, a
surviving pair contributes `2t` at `i = 1` and nothing elsewhere. A pair coalescing at age `n`
contributes `2n` at `i = 1` and `t−n` at `i = 2`, and zero elsewhere. In the branch
interpretation, `0 ≤ n ≤ t` and times are in generations. -/
def daughter (u : Bool) (t n : ℝ) (i : ℕ) : ℝ :=
  if i = 1 then 2 * (if u then t else n) else if i = 2 ∧ !u then t - n else 0

/-- Conditional first-order length for a pattern with counts `(i,j)`. The flags `u,v` say whether
the respective pairs reach the ancestor separately; `t,s` are split times and `n,m` are
within-branch coalescence ages (or their conditional means). Add `daughter u t n i` if `j = 0`,
`daughter v s m j` if `i = 0`, and the sum over `r = 1,2,3` of `restriction u v i j r * b r`. Here
`b r` is the ancestral length subtending `r` of four exchangeable slots. This is a length per unit
rate, not a finite-rate probability. -/
noncomputable def conditional (u v : Bool) (t s n m : ℝ) (b : ℕ → ℝ) (p : Pattern) : ℝ :=
  let (i, j) := p.counts
  (if j = 0 then daughter u t n i else 0) + (if i = 0 then daughter v s m j else 0) +
    restriction u v i j 1 * b 1 + restriction u v i j 2 * b 2 + restriction u v i j 3 * b 3

/-- Average `f u v` over two independent Bernoulli flags with survival probabilities `a,b`. In
order (false,false), (false,true), (true,false), (true,true), the weights are `(1−a)(1−b)`,
`(1−a)b`, `a(1−b)` and `ab`. The algebraic expression is defined for real `a,b`; the probability
interpretation uses `0 ≤ a,b ≤ 1`. -/
def mix (a b : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  (1 - a) * (1 - b) * f false false + (1 - a) * b * f false true +
    a * (1 - b) * f true false + a * b * f true true

/-- First-order coefficients per unit mutation rate in equation (1). Write `a,b` for the
probabilities of no daughter coalescence before the split; `t,s` for the split times; `n,m` for
the mean coalescence ages conditional on daughter coalescence; and `x,y,z` for the expected
ancestral lengths subtending one, two and three of four exchangeable slots. All times and lengths
are in generations. Four entries are:

* `p10`: `2(1−a)n + 2a(t+x/4) + a(1−b)y/3`;
* `p20`: `(1−a)(t+x/4−n) + (2−a−b+ab)y/6 + (1−b)z/4`;
* `p11`: `2aby/3`;
* `p21`: `(1−a)by/3 + bz/2`.

For `p01`, `p02`, `p12`, respectively use `p10`, `p20`, `p21` with `(a,t,n)` and `(b,s,m)`
interchanged, holding `x,y,z` fixed. The expressions are exact polynomials; multiplying by the
common rate gives first-order terms, not finite-rate probabilities. -/
noncomputable def spectrumForm (a b t s n m x y z : ℝ) : Pattern → ℝ
  | .p10 => 2 * (1 - a) * n + 2 * a * (t + x / 4) + a * (1 - b) * y / 3
  | .p01 => 2 * (1 - b) * m + 2 * b * (s + x / 4) + (1 - a) * b * y / 3
  | .p20 => (1 - a) * (t + x / 4 - n) + (2 - a - b + a * b) * y / 6 + (1 - b) * z / 4
  | .p02 => (1 - b) * (s + x / 4 - m) + (2 - a - b + a * b) * y / 6 + (1 - a) * z / 4
  | .p11 => 2 * a * b * y / 3
  | .p21 => (1 - a) * b * y / 3 + b * z / 2
  | .p12 => a * (1 - b) * y / 3 + a * z / 2

/-- For every segregating pattern, the independent-survival mixture of `conditional` equals
`spectrumForm a b t s n m (B 1) (B 2) (B 3)` at that pattern. Here `B r` assigns length to a mark
subtending `r` ancestral slots; only its first three entries matter. The identity is algebraic for
real inputs, including the probability parameters of equation (1). -/
theorem mix_conditional (a b t s n m : ℝ) (B : ℕ → ℝ) (p : Pattern) :
    mix a b (fun u v => conditional u v t s n m B p) =
      spectrumForm a b t s n m (B 1) (B 2) (B 3) p := by
  cases p <;> norm_num [mix, conditional, Pattern.counts, daughter, restriction, slotWays,
    Finset.sum_range_succ, Nat.choose, spectrumForm] <;> ring

/-- The seven length coefficients of equation (2) for paired samples. `a,b` are the probabilities
that the daughter pairs do not coalesce before their splits at times `t,s`; `n,m` are the mean
ages conditional on coalescence in the respective daughter. For the panmictic ancestor started
with four lineages, `h k = E[T₄ₖ]` is the mean time spent at `k` lineages. All times are in
generations. Put `H = 2h₂+3h₃`, with `hₖ = h k`. The four entries are:

* `p10`: `2(1−a)n + 2a(t+h₄) + a(4−b)H/9 − ah₂/3`;
* `p20`: `(1−a)(t+h₄−n) + (5−4a−b+ab)H/18 + (a−b)h₂/6`;
* `p11`: `2abH/9`;
* `p21`: `b(1−a)H/9 + bh₂/3`.

Exchange `(a,t,n)` with `(b,s,m)` in `p10`, `p20`, `p21` to obtain `p01`, `p02`, `p12`,
respectively, without changing `h`. At common mutation rate `μ`, multiply these coefficients by
`μ` to get the first-order terms: the paper uses `μt, μs, μn, μm` and `τₖ = μhₖ`. The coefficients
are not exact finite-rate probabilities. -/
noncomputable def holdingForm (a b t s n m : ℝ) (h : ℕ → ℝ) : Pattern → ℝ
  | .p10 => 2 * (1 - a) * n + 2 * a * (t + h 4) +
      a * (4 - b) * (2 * h 2 + 3 * h 3) / 9 - a * h 2 / 3
  | .p01 => 2 * (1 - b) * m + 2 * b * (s + h 4) +
      (4 - a) * b * (2 * h 2 + 3 * h 3) / 9 - b * h 2 / 3
  | .p20 => (1 - a) * (t + h 4 - n) +
      (5 - 4 * a - b + a * b) * (2 * h 2 + 3 * h 3) / 18 + (a - b) * h 2 / 6
  | .p02 => (1 - b) * (s + h 4 - m) +
      (5 - a - 4 * b + a * b) * (2 * h 2 + 3 * h 3) / 18 + (b - a) * h 2 / 6
  | .p11 => 2 * a * b * (2 * h 2 + 3 * h 3) / 9
  | .p21 => b * (1 - a) * (2 * h 2 + 3 * h 3) / 9 + b * h 2 / 3
  | .p12 => a * (1 - b) * (2 * h 2 + 3 * h 3) / 9 + a * h 2 / 3

/-- With four ancestral lineages, unit per-generation mark rate (`θ = 2`) and holding times `h k`,
the variable-size ancestral spectrum at derived counts 1, 2 and 3 is respectively `2h₂/3 + 2h₃ +
4h₄`, `2h₂/3 + h₃` and `2h₂/3`, where `hₖ = h k`. The kernel counts branches by uniform pair
joining (`SiteFrequencySpectrum.joinStep_iterate_count`); no constant-size holding-time values are
substituted. -/
theorem four_spectrum (h : ℕ → ℝ) :
    variableSFS 2 4 h 1 = 2 * h 2 / 3 + 2 * h 3 + 4 * h 4 ∧
    variableSFS 2 4 h 2 = 2 * h 2 / 3 + h 3 ∧ variableSFS 2 4 h 3 = 2 * h 2 / 3 := by
  have hr : Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) := by decide
  norm_num [variableSFS, sfsKernel, hr, Nat.choose]
  constructor <;> ring

/-- For every segregating pattern, supplying `variableSFS 2 4 h` (the four-slot unit-rate
ancestral spectrum) to `conditional` and averaging with survival probabilities `a,b` gives
`holdingForm a b t s n m h` at that pattern. This is an exact equality of first-order
coefficients, not of probabilities at positive rate. -/
theorem mix_holding (a b t s n m : ℝ) (h : ℕ → ℝ) (p : Pattern) :
    mix a b (fun u v => conditional u v t s n m (variableSFS 2 4 h) p) =
      holdingForm a b t s n m h p := by
  rw [mix_conditional, (four_spectrum h).1, (four_spectrum h).2.1, (four_spectrum h).2.2]
  cases p <;> simp only [spectrumForm, holdingForm] <;> ring

/-- Transposing the output count pair of `holdingForm a b t s n m h` gives `holdingForm b a s t m
n h` at the original pair: exchange the daughter survival probabilities, split times and
conditional mean ages, keeping all ancestral holding times fixed. -/
theorem holding_swap (a b t s n m : ℝ) (h : ℕ → ℝ) (p : Pattern) :
    holdingForm a b t s n m h p.swap = holdingForm b a s t m n h p := by
  cases p <;> simp only [Pattern.swap, holdingForm] <;> ring

/-- For the seven coefficients `c = holdingForm a b t s n m h`, the split-time difference in
generations is `t−s = (c p10−c p01)/2 + (c p20−c p02) + (c p21−c p12)/2`. Multiplication by the
common mutation rate gives the corresponding identity for the first-order terms; it does not give
an exact contrast of finite-rate probabilities. -/
theorem time_difference (a b t s n m : ℝ) (h : ℕ → ℝ) :
    let c := holdingForm a b t s n m h
    t - s = (c .p10 - c .p01) / 2 + (c .p20 - c .p02) + (c .p21 - c .p12) / 2 := by
  dsimp [holdingForm]
  ring

/-- In the seven first-order equations `holdingForm`, replacing the two split times `(t,s)` by
`(t+δ,s+δ)` and the fourth ancestral holding time `h 4` by `h 4−δ` leaves every coefficient
unchanged. Survival probabilities, conditional mean ages and all other holding times stay fixed.
This is an algebraic invariance of summary parameters, not an equality of finite-rate laws or a
claim that shifted parameters are realized by a demographic history. -/
theorem holding_shift (a b t s n m δ : ℝ) (h : ℕ → ℝ) :
    holdingForm a b (t + δ) (s + δ) n m (Function.update h 4 (h 4 - δ)) =
      holdingForm a b t s n m h := by
  funext p
  cases p <;> norm_num [holdingForm, Function.update]

open MeasureTheory Filter
open scoped Topology

/-- A daughter has a probability `survival ∈ [0,1]` that its two sampled lineages reach the split
separately, a split time `time` in generations, and a conditional coalescence age `age ω`
satisfying `0 ≤ age ω ≤ time` for every latent outcome `ω`. The age is used only when the pair
coalesces; even at unit survival its value must satisfy the same bounds but does not affect the
observations. -/
structure Daughter (Ω : Type*) where
  survival : Set.Icc (0 : ℝ) 1
  time : ℝ
  age : Ω → ℝ
  age_mem : ∀ ω, age ω ∈ Set.Icc 0 time

/-- Two daughter branches each have a survival probability, a split time and a bounded conditional
coalescence age. `T k ω` is the duration of epoch `k` in the four-slot ancestral sample, with `T k
ω ≥ 0` for `k = 2,3,4`; other indices are unused and unconstrained. The sampling construction
draws the two daughter survival flags independently of each other and of the latent durations. It
averages over exchangeable ancestral labels and uniform pair joining independently of the times.
The durations themselves may be dependent. -/
structure Experiment (Ω : Type*) where
  left : Daughter Ω
  right : Daughter Ω
  T : ℕ → Ω → ℝ
  T_nonneg : ∀ k ∈ Finset.Icc 2 4, ∀ ω, 0 ≤ T k ω

/-- Relative to the measure `P`, each daughter’s conditional coalescence age is measurable and
integrable, and each of the ancestral holding times `T 2`, `T 3` and `T 4` is measurable and
integrable. No condition is imposed at other indices. This predicate does not itself require that
`P` be a probability measure. -/
structure Experiment.Regular {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) : Prop where
  left_int : Integrable e.left.age P
  right_int : Integrable e.right.age P
  times_int : ∀ k ∈ Finset.Icc 2 4, Integrable (e.T k) P
  times_meas : ∀ k ∈ Finset.Icc 2 4, Measurable (e.T k)
  left_meas : Measurable e.left.age
  right_meas : Measurable e.right.age

/-- Total daughter edge length for split time `t` and conditional coalescence age `n`: `2t` if the
pair survives and `t+n` if it coalesces (two edges up to `n`, one from `n` to `t`). -/
def exposure (u : Bool) (t n : ℝ) : ℝ := if u then 2 * t else t + n

/-- Conditional on survival flags and durations, the total augmented-tree length is the sum of
both daughter exposures plus `2 T₂ + 3 T₃ + 4 T₄`. This includes unused ancestral slots: a mark
confined to them cannot segregate in the observed sample. -/
def Experiment.total {Ω : Type*} (e : Experiment Ω) (u v : Bool) (ω : Ω) : ℝ :=
  exposure u e.left.time (e.left.age ω) + exposure v e.right.time (e.right.age ω) +
    2 * e.T 2 ω + 3 * e.T 3 ω + 4 * e.T 4 ω

/-- For a segregating count pair and fixed survival flags, the expected mark-bearing length
conditional on the latent times is `conditional` at both split times, the realized daughter ages,
and the four-slot spectrum `variableSFS 2 4 (fun k => T k ω)`. This averages the ancestral
random-joining topology and exchangeable slot labels, not the latent durations. -/
noncomputable def Experiment.cell {Ω : Type*} (e : Experiment Ω) (u v : Bool) (p : Pattern)
    (ω : Ω) : ℝ := conditional u v e.left.time e.right.time (e.left.age ω) (e.right.age ω)
      (variableSFS 2 4 (fun k => e.T k ω)) p

/-- Nonnegative exposure on every conditional genealogy. -/
theorem Experiment.total_nonneg {Ω : Type*} (e : Experiment Ω) (u v : Bool) (ω : Ω) :
    0 ≤ e.total u v ω := by
  have l := e.left.age_mem ω
  have r := e.right.age_mem ω
  have l' := l.1.trans l.2
  have r' := r.1.trans r.2
  have l₀ := l.1
  have r₀ := r.1
  have h₂ := e.T_nonneg 2 (by decide) ω
  have h₃ := e.T_nonneg 3 (by decide) ω
  have h₄ := e.T_nonneg 4 (by decide) ω
  cases u <;> cases v <;> dsimp [Experiment.total, exposure] <;> positivity

/-- The integral of `μ c(ω) exp(−μ L(ω))` with respect to `P`. For a probability law on
genealogies, nonnegative rate `μ`, total exposed length `L`, and class length `0 ≤ c ≤ L`, this
counts precisely one Poisson mark in the requested class and no other mark. The real integral is
defined beyond those probability assumptions. -/
noncomputable def oneMark {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L c : Ω → ℝ) (μ : ℝ) : ℝ := ∫ ω, μ * (c ω * Real.exp (-(μ * L ω))) ∂P

/-- For a measure `P`, measurable total length `L` that is nonnegative almost everywhere, and
integrable `c`, `oneMark P L c μ / μ` tends to the integral of `c` under `P` as `μ → 0⁺`. Neither
a bound on `L` nor a second moment is required. The integral identity itself also allows signed
`c`. -/
theorem oneMark_slope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {L c : Ω → ℝ}
    (hL : Measurable L) (hn : ∀ᵐ ω ∂P, 0 ≤ L ω) (hc : Integrable c P) :
    Tendsto (fun μ => oneMark P L c μ / μ) (𝓝[>] 0) (𝓝 (∫ ω, c ω ∂P)) := by
  have he (μ : ℝ) : Measurable (fun ω => Real.exp (-(μ * L ω))) := by fun_prop
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝[>] (0 : ℝ))
    (F := fun μ ω => c ω * Real.exp (-(μ * L ω))) (fun ω => ‖c ω‖)
    (.of_forall fun μ => hc.aestronglyMeasurable.mul (he μ).aestronglyMeasurable) (by
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      filter_upwards [hn] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by
        exact neg_nonpos.mpr (mul_nonneg (le_of_lt hμ) hω)))) hc.norm (by
      apply ae_of_all
      intro ω
      have h : Continuous (fun μ : ℝ => c ω * Real.exp (-(μ * L ω))) := by fun_prop
      simpa using h.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  rw [oneMark, integral_const_mul, mul_div_cancel_left₀ _ (ne_of_gt hμ)]

/-- Average `oneMark P L c μ` over the two independent daughter survival flags, with `L` the total
augmented-tree length and `c` the length for the specified pattern. At nonnegative rate under the
probability model this is the mass of exactly one hit that gives the pattern, excluding all
multiple hits. -/
noncomputable def Experiment.single {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) (p : Pattern) (μ : ℝ) : ℝ :=
  mix e.left.survival e.right.survival fun u v => oneMark P (e.total u v) (e.cell u v p) μ

private theorem mix_tendsto {f : Bool → Bool → ℝ → ℝ} {g : Bool → Bool → ℝ} (a b : ℝ)
    (h : ∀ u v, Tendsto (f u v) (𝓝[>] 0) (𝓝 (g u v))) :
    Tendsto (fun μ => mix a b (fun u v => f u v μ)) (𝓝[>] 0) (𝓝 (mix a b g)) := by
  exact ((((tendsto_const_nhds.mul (h false false)).add
    (tendsto_const_nhds.mul (h false true))).add (tendsto_const_nhds.mul (h true false))).add
    (tendsto_const_nhds.mul (h true true)))

/-- Under a probability measure `P`, integrability of both daughter ages and of each holding time
`T 2`, `T 3`, `T 4` implies integrability of the conditional length for every pair of survival
flags and each segregating pattern. Only integrability, not separate measurability assumptions, is
required here. -/
theorem Experiment.integrable_cell {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e : Experiment Ω) (hl : Integrable e.left.age P)
    (hr : Integrable e.right.age P)
    (ht : ∀ k ∈ Finset.Icc 2 4, Integrable (e.T k) P) (u v : Bool) (p : Pattern) :
    Integrable (e.cell u v p) P := by
  have h₂ := ht 2 (by decide)
  have h₃ := ht 3 (by decide)
  have h₄ := ht 4 (by decide)
  unfold cell conditional
  simp only [(four_spectrum _).1, (four_spectrum _).2.1, (four_spectrum _).2.2]
  cases p <;> cases u <;> cases v <;> dsimp [Pattern.counts, daughter] <;> fun_prop

/-- Let `P` be a probability measure for which the two daughter ages and the holding times at 2, 3
and 4 lineages are integrable. For each pattern, the survival-weighted mixture of the expected
conditional cell lengths equals `holdingForm a b t s n m h` at that pattern: `a,b` are the
survival probabilities, `t,s` the split times, `n,m` the mean daughter ages and `h k` the mean
ancestral holding times under `P`. No independence between holding times is needed. -/
theorem Experiment.mean_cell {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (e : Experiment Ω) (hl : Integrable e.left.age P)
    (hr : Integrable e.right.age P)
    (ht : ∀ k ∈ Finset.Icc 2 4, Integrable (e.T k) P) (p : Pattern) :
    mix e.left.survival e.right.survival (fun u v => ∫ ω, e.cell u v p ω ∂P) =
      holdingForm e.left.survival e.right.survival e.left.time e.right.time
        (∫ ω, e.left.age ω ∂P) (∫ ω, e.right.age ω ∂P) (fun k => ∫ ω, e.T k ω ∂P) p := by
  rw [← mix_holding]
  congr 1
  funext u v
  have h₂ := ht 2 (by decide)
  have h₃ := ht 3 (by decide)
  have h₄ := ht 4 (by decide)
  unfold cell conditional
  simp only [(four_spectrum _).1, (four_spectrum _).2.1, (four_spectrum _).2.2]
  cases p <;> cases u <;> cases v <;> dsimp [Pattern.counts, daughter] <;>
    simp (disch := fun_prop) only [integral_add, integral_sub, integral_const_mul, integral_div,
      integral_const, probReal_univ, one_smul]

private theorem measurable_total {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} (h : e.Regular P) (u v : Bool) : Measurable (e.total u v) := by
  have hl := h.left_meas
  have hr := h.right_meas
  have h₂ := h.times_meas 2 (by decide)
  have h₃ := h.times_meas 3 (by decide)
  have h₄ := h.times_meas 4 (by decide)
  cases u <;> cases v <;> unfold Experiment.total <;> dsimp [exposure] <;> fun_prop

/-- Under a probability measure `P`, assume both daughter ages and the three ancestral holding
times are measurable and integrable (`e.Regular P`). As the common mutation rate `μ → 0⁺`, `single
P p μ / μ` tends to the entry for `p` of `holdingForm` at the two survival probabilities, split
times, mean conditional daughter ages and mean ancestral holding times. The slope is a length in
generations, not the single-hit probability at positive rate. -/
theorem Experiment.single_slope {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P)
    (p : Pattern) : Tendsto (fun μ => e.single P p μ / μ) (𝓝[>] 0)
      (𝓝 (holdingForm e.left.survival e.right.survival e.left.time e.right.time
        (∫ ω, e.left.age ω ∂P) (∫ ω, e.right.age ω ∂P) (fun k => ∫ ω, e.T k ω ∂P) p)) := by
  rw [← e.mean_cell P h.left_int h.right_int h.times_int]
  have hlim (u v : Bool) := oneMark_slope P (L := e.total u v) (c := e.cell u v p)
    (measurable_total h u v)
    (ae_of_all _ (e.total_nonneg u v))
    (e.integrable_cell P h.left_int h.right_int h.times_int u v p)
  apply (mix_tendsto _ _ hlim).congr'
  exact .of_forall fun μ => by simp [single, mix, add_div, mul_div_assoc]

private theorem restrict_nonneg (u v : Bool) (i j r : ℕ) : 0 ≤ restriction u v i j r := by
  unfold restriction
  positivity

private theorem daughter_nonneg (u : Bool) {t n : ℝ} (hn : n ∈ Set.Icc 0 t) (i : ℕ) :
    0 ≤ daughter u t n i := by
  have h := hn.1.trans hn.2
  have h' := hn.1
  unfold daughter
  split
  · cases u <;> dsimp <;> positivity
  · split
    · exact sub_nonneg.mpr hn.2
    · rfl

/-- Every conditional segregating class has nonnegative expected branch length. -/
theorem Experiment.cell_nonneg {Ω : Type*} (e : Experiment Ω) (u v : Bool) (p : Pattern) (ω : Ω) :
    0 ≤ e.cell u v p ω := by
  have h₂ := e.T_nonneg 2 (by decide) ω
  have h₃ := e.T_nonneg 3 (by decide) ω
  have h₄ := e.T_nonneg 4 (by decide) ω
  have hd₁ := daughter_nonneg u (e.left.age_mem ω) p.counts.1
  have hd₂ := daughter_nonneg v (e.right.age_mem ω) p.counts.2
  have h₁' := restrict_nonneg u v p.counts.1 p.counts.2 1
  have h₂' := restrict_nonneg u v p.counts.1 p.counts.2 2
  have h₃' := restrict_nonneg u v p.counts.1 p.counts.2 3
  unfold cell conditional
  simp only [(four_spectrum _).1, (four_spectrum _).2.1, (four_spectrum _).2.2]
  split_ifs <;> positivity

/-- Subsampling can discard marks, but the seven class lengths never exceed the total
exposure. The unused slots may contribute to either monomorphic cell. -/
theorem Experiment.sum_cell_le {Ω : Type*} (e : Experiment Ω) (u v : Bool) (ω : Ω) :
    ∑ p, e.cell u v p ω ≤ e.total u v ω := by
  have h₂ := e.T_nonneg 2 (by decide) ω
  have h₃ := e.T_nonneg 3 (by decide) ω
  have h₄ := e.T_nonneg 4 (by decide) ω
  have hu : (Finset.univ : Finset Pattern) =
      {.p10, .p01, .p20, .p02, .p11, .p21, .p12} := rfl
  rw [hu]
  cases u <;> cases v <;>
    norm_num [cell, conditional, Pattern.counts, restriction, slotWays, Nat.choose,
      Finset.sum_range_succ, daughter, total, exposure, (four_spectrum _).1,
      (four_spectrum _).2.1, (four_spectrum _).2.2] <;> linarith

private theorem mix_nonneg {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    {f : Bool → Bool → ℝ} (hf : ∀ u v, 0 ≤ f u v) : 0 ≤ mix a b f := by
  have ha₀ := ha.1
  have hb₀ := hb.1
  have ha₁ := sub_nonneg.mpr ha.2
  have hb₁ := sub_nonneg.mpr hb.2
  have h₀ := hf false false
  have h₁ := hf false true
  have h₂ := hf true false
  have h₃ := hf true true
  unfold mix
  positivity

/-- For every nonnegative mutation rate, the single-hit mass of every segregating pattern
is nonnegative. This inequality needs no integrability or probability-measure assumption. -/
theorem Experiment.single_nonneg {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) {μ : ℝ} (hμ : 0 ≤ μ) (p : Pattern) : 0 ≤ e.single P p μ := by
  apply mix_nonneg e.left.survival.property e.right.survival.property
  exact fun u v => integral_nonneg fun ω => mul_nonneg hμ
    (mul_nonneg (e.cell_nonneg u v p ω) (Real.exp_pos _).le)

/-- For Poisson mean `x ≥ 0`, the probability of two or more marks is `1 − (1+x) exp(−x)`, the
complement of the zero-hit and exactly-one-hit masses. -/
noncomputable def multiple (x : ℝ) : ℝ := 1 - (1 + x) * Real.exp (-x)

private theorem multiple_bounds (x : ℝ) :
    0 ≤ multiple x ∧ multiple x ≤ x * (1 - Real.exp (-x)) := by
  constructor
  · rw [multiple, sub_nonneg, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp x]
  · unfold multiple
    linarith [Real.add_one_le_exp (-x)]

/-- For a measure `P`, measurable pointwise nonnegative total length `L` with integrable `L²`, and
rate `μ ≥ 0`, the integral of `multiple (μ L)` is at most `μ²` times the integral of `L²`. This is
a bound on multiple-hit mass, not on the entire error of a linear approximation. -/
theorem multiple_quadratic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {L : Ω → ℝ}
    (hL : Measurable L) (hn : ∀ ω, 0 ≤ L ω) (h₂ : Integrable (fun ω => L ω ^ 2) P)
    {μ : ℝ} (hμ : 0 ≤ μ) : (∫ ω, multiple (μ * L ω) ∂P) ≤ μ ^ 2 * ∫ ω, L ω ^ 2 ∂P := by
  have hb (ω : Ω) : multiple (μ * L ω) ≤ μ ^ 2 * L ω ^ 2 := by
    have hx := mul_nonneg hμ (hn ω)
    calc
      _ ≤ (μ * L ω) * (1 - Real.exp (-(μ * L ω))) := (multiple_bounds _).2
      _ ≤ (μ * L ω) * (μ * L ω) := by
        apply mul_le_mul_of_nonneg_left _ hx
        linarith [Real.add_one_le_exp (-(μ * L ω))]
      _ = _ := by ring
  rw [← integral_const_mul]
  have hi := h₂.const_mul (μ ^ 2)
  apply integral_mono _ hi hb
  apply hi.mono' (by unfold multiple; fun_prop)
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (multiple_bounds _).1]
    exact hb ω

/-- If `L` is measurable, everywhere nonnegative, and integrable under `P`, the integral of
`multiple (μ L)` divided by `μ` tends to zero as `μ → 0⁺`. No second moment or uniform length
bound is assumed. -/
theorem multiple_slope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {L : Ω → ℝ}
    (hL : Measurable L) (hn : ∀ ω, 0 ≤ L ω) (hi : Integrable L P) :
    Tendsto (fun μ => (∫ ω, multiple (μ * L ω) ∂P) / μ) (𝓝[>] 0) (𝓝 0) := by
  have hbound {μ : ℝ} (hμ : 0 < μ) (ω : Ω) :
      multiple (μ * L ω) / μ ∈ Set.Icc 0 (L ω * (1 - Real.exp (-(μ * L ω)))) := by
    have h := multiple_bounds (μ * L ω)
    exact ⟨div_nonneg h.1 hμ.le, (div_le_iff₀ hμ).2 (by linarith only [h.2])⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝[>] (0 : ℝ))
    (F := fun μ ω => multiple (μ * L ω) / μ) (f := fun _ => (0 : ℝ)) L (by
      apply Eventually.of_forall
      intro μ
      unfold multiple
      fun_prop) (by
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      apply ae_of_all
      intro ω
      have hb := hbound hμ ω
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2.trans (by nlinarith [mul_nonneg (hn ω) (Real.exp_pos (-(μ * L ω))).le]))
    hi (by
      apply ae_of_all
      intro ω
      have hcont : Continuous (fun μ : ℝ => L ω * (1 - Real.exp (-(μ * L ω)))) := by fun_prop
      have hc : Tendsto (fun μ : ℝ => L ω * (1 - Real.exp (-(μ * L ω)))) (𝓝[>] 0) (𝓝 0) := by
        simpa using hcont.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      · filter_upwards [self_mem_nhdsWithin] with μ hμ using (hbound hμ ω).1
      · filter_upwards [self_mem_nhdsWithin] with μ hμ using (hbound hμ ω).2)
  simpa only [integral_div, integral_zero] using h

/-- The survival-weighted expectation of `1 − (1+μL) exp(−μL)`, where `L` is the total
augmented-tree length for the given daughter flags. Under a probability law and a nonnegative rate
this counts at least two hits, regardless of how they will be scored. -/
noncomputable def Experiment.multipleMass {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) (μ : ℝ) : ℝ := mix e.left.survival e.right.survival fun u v =>
      ∫ ω, multiple (μ * e.total u v ω) ∂P

/-- Let `P` be a probability measure and suppose both daughter ages and the three ancestral
holding times are measurable and integrable. For one segregating pattern `p`, suppose for every `μ
> 0` that `single P p μ ≤ obs μ ≤ single P p μ + multipleMass P μ`. Then `obs μ / μ` tends as `μ →
0⁺` to the `p` entry of `holdingForm` evaluated at the daughter survival probabilities, split
times, mean coalescence ages and mean ancestral holding times. This squeeze result is about one
scalar function; the bounds alone do not make seven such functions a probability distribution. -/
theorem Experiment.pattern_probability_firstOrder {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P)
    (p : Pattern) (obs : ℝ → ℝ) (hobs : ∀ μ > 0,
      e.single P p μ ≤ obs μ ∧ obs μ ≤ e.single P p μ + e.multipleMass P μ) :
    Tendsto (fun μ => obs μ / μ) (𝓝[>] 0)
      (𝓝 (holdingForm e.left.survival e.right.survival e.left.time e.right.time
        (∫ ω, e.left.age ω ∂P) (∫ ω, e.right.age ω ∂P) (fun k => ∫ ω, e.T k ω ∂P) p)) := by
  have hl := h.left_int
  have hr := h.right_int
  have hi₂ := h.times_int 2 (by decide)
  have hi₃ := h.times_int 3 (by decide)
  have hi₄ := h.times_int 4 (by decide)
  have hm (u v : Bool) := multiple_slope P (L := e.total u v)
    (measurable_total h u v)
    (e.total_nonneg u v) (by
      cases u <;> cases v <;> unfold total <;> dsimp [exposure] <;> fun_prop)
  have hm' : Tendsto (fun μ => e.multipleMass P μ / μ) (𝓝[>] 0) (𝓝 0) := by
    simpa [multipleMass, mix, add_div, mul_div_assoc] using
      (mix_tendsto (e.left.survival : ℝ) e.right.survival hm)
  have hs := Experiment.single_slope h p
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs (by simpa using hs.add hm')
  · filter_upwards [self_mem_nhdsWithin] with μ hμ using div_le_div_of_nonneg_right
      (hobs μ hμ).1 (le_of_lt hμ)
  · filter_upwards [self_mem_nhdsWithin] with μ hμ
    simpa [add_div] using div_le_div_of_nonneg_right (hobs μ hμ).2 (le_of_lt hμ)

/-- For a probability measure `P`, assume measurable integrable daughter ages and ancestral
holding times at 2, 3 and 4 lineages. Suppose `single P p μ ≤ obs p μ ≤ single P p μ +
multipleMass P μ` for each pattern and all `μ > 0`. Writing `cᵢⱼ = obs pᵢⱼ μ`, the contrast
`((c₁₀−c₀₁)/2 + (c₂₀−c₀₂) + (c₂₁−c₁₂)/2) / μ` tends to the difference of split times `t₁−t₂` as `μ
→ 0⁺`. This is a first-order limit, not a finite-rate identity. -/
theorem Experiment.split_contrast_limit {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P)
    (obs : Pattern → ℝ → ℝ) (hobs : ∀ p μ, 0 < μ →
      e.single P p μ ≤ obs p μ ∧ obs p μ ≤ e.single P p μ + e.multipleMass P μ) :
    Tendsto (fun μ => ((obs .p10 μ - obs .p01 μ) / 2 + (obs .p20 μ - obs .p02 μ) +
      (obs .p21 μ - obs .p12 μ) / 2) / μ) (𝓝[>] 0) (𝓝 (e.left.time - e.right.time)) := by
  have hs p := Experiment.pattern_probability_firstOrder h p (obs p) (hobs p)
  have h' := (((hs .p10).sub (hs .p01)).div_const 2).add ((hs .p20).sub (hs .p02))
  have h'' := h'.add (((hs .p21).sub (hs .p12)).div_const 2)
  rw [time_difference e.left.survival e.right.survival e.left.time e.right.time
    (∫ ω, e.left.age ω ∂P) (∫ ω, e.right.age ω ∂P) (fun k => ∫ ω, e.T k ω ∂P)]
  apply h''.congr'
  exact .of_forall fun μ => by ring

/-- Given multiple hits, the scorer draws *one* output from a probability mass function on
seven count patterns and a residual. The kernel may depend measurably on the genealogy and
on both daughter flags. A family of such kernels can be chosen separately at each rate. -/
structure Scoring (Ω : Type*) [MeasurableSpace Ω] where
  allocate : Bool → Bool → Ω → PMF (Option Pattern)
  measurable : ∀ u v q, Measurable (fun ω => ((allocate u v ω) q).toReal)

private theorem measurable_cell {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} (h : e.Regular P) (u v : Bool) (p : Pattern) : Measurable (e.cell u v p) := by
  have hl := h.left_meas
  have hr := h.right_meas
  have h₂ := h.times_meas 2 (by decide)
  have h₃ := h.times_meas 3 (by decide)
  have h₄ := h.times_meas 4 (by decide)
  unfold Experiment.cell conditional
  simp only [(four_spectrum _).1, (four_spectrum _).2.1, (four_spectrum _).2.2]
  cases p <;> cases u <;> cases v <;> dsimp [Pattern.counts, daughter] <;> fun_prop

/-- Single-hit length after subsampling, conditional on the survival flags and latent durations.
For `some p` it is the cell length for `p`. For `none` it is the total augmented-tree length minus
the sum of the seven segregating lengths; this accounts for single hits not visible as segregating
observations. -/
noncomputable def Experiment.singleLength {Ω : Type*} (e : Experiment Ω) (u v : Bool)
    (ω : Ω) : Option Pattern → ℝ
  | some p => e.cell u v p ω
  | none => e.total u v ω - ∑ p, e.cell u v p ω

/-- Conditional mass of output `q` given the daughter flags and durations. With rate `μ`, total
length `L`, single-hit length `c_q` and multiple-hit allocation probability `K_q`, the mass is
`1[q = none] exp(−μL) + μ c_q exp(−μL) + multiple(μL) K_q`. At nonnegative rate the three terms
respectively count no hits, exactly one hit (possibly invisible), and one shared allocation of all
multiple hits. Only the third term is scored by the kernel. -/
noncomputable def Experiment.scoreMass {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (K : Scoring Ω) (μ : ℝ) (u v : Bool) (ω : Ω) (q : Option Pattern) : ℝ :=
  let x := μ * e.total u v ω
  (if q = none then Real.exp (-x) else 0) + μ * (e.singleLength u v ω q * Real.exp (-x)) +
    multiple x * ((K.allocate u v ω) q).toReal

private theorem sum_pmf_real {ι : Type*} [Fintype ι] (a : PMF ι) : ∑ q, (a q).toReal = 1 := by
  have h := congrArg ENNReal.toReal a.tsum_coe
  simpa only [tsum_fintype, ENNReal.toReal_sum (fun q _ => a.apply_ne_top q),
    ENNReal.toReal_one] using h

/-- For fixed flags and latent durations, summing `scoreMass` over all seven patterns and the
residual gives one: zero, one and multiple hits exhaust the Poisson outcomes, and the multiple-hit
scoring kernel has total mass one. The sum identity holds algebraically at every real rate;
nonnegative probabilities require a nonnegative rate. -/
theorem Experiment.sum_scoreMass {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (K : Scoring Ω) (μ : ℝ) (u v : Bool) (ω : Ω) : ∑ q, e.scoreMass K μ u v ω q = 1 := by
  have hs : ∑ q, e.singleLength u v ω q = e.total u v ω := by
    rw [Fintype.sum_option]
    simp [singleLength]
  simp only [scoreMass, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_pmf_real, hs, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold multiple
  ring

/-- Every conditional score is nonnegative for a nonnegative rate. -/
theorem Experiment.scoreMass_nonneg {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (K : Scoring Ω) {μ : ℝ} (hμ : 0 ≤ μ) (u v : Bool) (ω : Ω) (q : Option Pattern) :
    0 ≤ e.scoreMass K μ u v ω q := by
  have hs : 0 ≤ e.singleLength u v ω q := by
    cases q with
    | none => exact sub_nonneg.mpr (e.sum_cell_le u v ω)
    | some p => exact e.cell_nonneg u v p ω
  have hm := (multiple_bounds (μ * e.total u v ω)).1
  unfold scoreMass
  split_ifs <;> positivity

private theorem measurable_scoreMass {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} (h : e.Regular P) (K : Scoring Ω) (μ : ℝ) (u v : Bool) (q : Option Pattern) :
    Measurable (fun ω => e.scoreMass K μ u v ω q) := by
  have hL := measurable_total h u v
  have hc := measurable_cell h u v
  have hK := K.measurable u v q
  have hs : Measurable (fun ω => e.singleLength u v ω q) := by
    cases q with
    | none => exact hL.sub (Finset.measurable_fun_sum _ fun p _ => hc p)
    | some p => exact hc p
  dsimp only [Experiment.scoreMass, multiple]
  split_ifs <;> exact Measurable.add (by fun_prop) (Measurable.mul (by fun_prop) hK)

private theorem integrable_scoreMass {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : Scoring Ω)
    {μ : ℝ} (hμ : 0 ≤ μ) (u v : Bool) (q : Option Pattern) :
    Integrable (fun ω => e.scoreMass K μ u v ω q) P := by
  apply Integrable.of_bound (measurable_scoreMass h K μ u v q).aestronglyMeasurable 1
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (e.scoreMass_nonneg K hμ u v ω q)]
  rw [← e.sum_scoreMass K μ u v ω]
  exact Finset.single_le_sum (fun j _ => e.scoreMass_nonneg K hμ u v ω j) (Finset.mem_univ q)

/-- The observed mass at `q` is the independent-survival mixture of the integral under `P` of the
conditional scoring mass at `q`. With a probability law, measurable integrable daughter ages and
three ancestral holding times, and nonnegative rate, these numbers form one distribution on seven
patterns and a common residual. The residual does not distinguish the two monomorphic count pairs.
-/
noncomputable def Experiment.observed {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) (K : Scoring Ω) (μ : ℝ) (q : Option Pattern) : ℝ :=
  mix e.left.survival e.right.survival fun u v => ∫ ω, e.scoreMass K μ u v ω q ∂P

/-- At rate `μ ≥ 0` the integrated, survival-weighted mass of every observed output is
nonnegative. The inequality itself needs neither `e.Regular P` nor the assumption that `P` is a
probability measure. -/
theorem Experiment.observed_nonneg {Ω : Type*} [MeasurableSpace Ω] (e : Experiment Ω)
    (P : Measure Ω) (K : Scoring Ω) {μ : ℝ} (hμ : 0 ≤ μ) (q : Option Pattern) :
    0 ≤ e.observed P K μ q := by
  apply mix_nonneg e.left.survival.property e.right.survival.property
  exact fun u v => integral_nonneg fun ω => e.scoreMass_nonneg K hμ u v ω q

/-- For a probability measure `P` and rate `μ ≥ 0`, assume both daughter ages and the three
ancestral holding times are measurable and integrable. For any measurable multiple-hit scorer the
observed masses of the seven disjoint patterns and the residual sum to one. -/
theorem Experiment.sum_observed {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : Scoring Ω)
    {μ : ℝ} (hμ : 0 ≤ μ) : ∑ q, e.observed P K μ q = 1 := by
  have hs (u v : Bool) : ∑ q, (∫ ω, e.scoreMass K μ u v ω q ∂P) = 1 := by
    rw [← integral_finsetSum _ (fun q _ => integrable_scoreMass h K hμ u v q)]
    simp [e.sum_scoreMass]
  simp only [observed, mix, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  ring

/-- For a probability measure `P`, rate `μ ≥ 0`, and measurable integrable daughter ages and
ancestral holding times at 2, 3 and 4 lineages, each measurable multiple-hit allocation gives a
probability mass function on seven patterns and one residual. Its mass at `q` is `ENNReal.ofReal
(e.observed P K μ q)`. -/
noncomputable def Experiment.observedPMF {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : Scoring Ω)
    {μ : ℝ} (hμ : 0 ≤ μ) : PMF (Option Pattern) :=
  PMF.ofFintype (fun q => ENNReal.ofReal (e.observed P K μ q)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => e.observed_nonneg P K hμ q),
      Experiment.sum_observed h K hμ, ENNReal.ofReal_one])

private theorem mix_mono {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    {f g : Bool → Bool → ℝ} (h : ∀ u v, f u v ≤ g u v) : mix a b f ≤ mix a b g := by
  have hd := mix_nonneg ha hb (f := fun u v => g u v - f u v) (fun u v => sub_nonneg.mpr (h u v))
  have he : mix a b (fun u v => g u v - f u v) = mix a b g - mix a b f := by unfold mix; ring
  linarith

/-- Under a probability measure `P` with measurable integrable daughter ages and the three
ancestral holding times, every rate `μ ≥ 0` and every measurable scoring kernel `K` satisfy
`single P p μ ≤ observed P K μ (some p) ≤ single P p μ + multipleMass P μ`. This is a finite-rate
bound for each segregating pattern, not a claim that all upper endpoints are attainable together.
-/
theorem Experiment.observed_envelope {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : Scoring Ω)
    {μ : ℝ} (hμ : 0 ≤ μ) (p : Pattern) : e.single P p μ ≤ e.observed P K μ (some p) ∧
      e.observed P K μ (some p) ≤ e.single P p μ + e.multipleMass P μ := by
  let s (u v : Bool) (ω : Ω) := μ * (e.cell u v p ω * Real.exp (-(μ * e.total u v ω)))
  let m (u v : Bool) (ω : Ω) := multiple (μ * e.total u v ω)
  have hd (u v : Bool) (ω : Ω) : e.scoreMass K μ u v ω (some p) = s u v ω +
      m u v ω * ((K.allocate u v ω) (some p)).toReal := by simp [scoreMass, singleLength, s, m]
  have hm₀ (u v : Bool) (ω : Ω) : 0 ≤ m u v ω := (multiple_bounds _).1
  have hm₁ (u v : Bool) (ω : Ω) : m u v ω ≤ 1 := by
    have hx := mul_nonneg hμ (e.total_nonneg u v ω)
    dsimp [m, multiple]
    exact sub_le_self _ (mul_nonneg (by linarith) (Real.exp_pos _).le)
  have bounds (u v : Bool) (ω : Ω) : s u v ω ≤ e.scoreMass K μ u v ω (some p) ∧
      e.scoreMass K μ u v ω (some p) ≤ s u v ω + m u v ω := by
    rw [hd]
    have hle := ENNReal.toReal_mono ENNReal.one_ne_top ((K.allocate u v ω).coe_le_one (some p))
    rw [ENNReal.toReal_one] at hle
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (hm₀ u v ω) ENNReal.toReal_nonneg)
    · exact add_le_add le_rfl (mul_le_of_le_one_right (hm₀ u v ω) hle)
  have si (u v : Bool) : Integrable (s u v) P := by
    have hL := measurable_total h u v
    have hc := measurable_cell h u v p
    have hsm : Measurable (s u v) := by dsimp [s]; fun_prop
    apply Integrable.of_bound hsm.aestronglyMeasurable 1
    apply ae_of_all
    intro ω
    have hsn : 0 ≤ s u v ω :=
      mul_nonneg hμ (mul_nonneg (e.cell_nonneg u v p ω) (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg hsn]
    apply (bounds u v ω).1.trans
    rw [← e.sum_scoreMass K μ u v ω]
    exact Finset.single_le_sum (fun j _ => e.scoreMass_nonneg K hμ u v ω j) (Finset.mem_univ _)
  have mi (u v : Bool) : Integrable (m u v) P := by
    have hL := measurable_total h u v
    have hmm : Measurable (m u v) := by dsimp [m, multiple]; fun_prop
    exact Integrable.of_bound hmm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hm₀ u v ω)] using hm₁ u v ω)
  constructor
  · apply mix_mono e.left.survival.property e.right.survival.property
    exact fun u v => integral_mono (si u v) (integrable_scoreMass h K hμ u v _) (fun ω =>
      (bounds u v ω).1)
  · have hup (u v : Bool) : (∫ ω, e.scoreMass K μ u v ω (some p) ∂P) ≤
        (∫ ω, s u v ω ∂P) + ∫ ω, m u v ω ∂P := by
      rw [← integral_add (si u v) (mi u v)]
      exact integral_mono (integrable_scoreMass h K hμ u v _) ((si u v).add (mi u v))
        (fun ω => (bounds u v ω).2)
    apply (mix_mono e.left.survival.property e.right.survival.property hup).trans_eq
    unfold single multipleMass oneMark mix
    dsimp [s, m]
    ring

/-- Let `P` be a probability measure under which both daughter ages and the ancestral times at 2,
3 and 4 lineages are measurable and integrable. For each rate let one measurable scorer distribute
all multiple-hit mass across the seven patterns and the residual. For each pattern `p`, `observed
P (K μ) μ (some p) / μ` tends as `μ → 0⁺` to `holdingForm` at `p`, with the two survival
probabilities, split times, mean conditional coalescence ages and mean ancestral holding times.
Thus multiplying the coefficient by `μ` gives the first-order term (in particular `τₖ = μ
E[T₄ₖ]`), not an exact finite-rate probability. No envelope hypothesis is required. -/
theorem Experiment.observed_firstOrder {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : ℝ → Scoring Ω) (p : Pattern) :
    Tendsto (fun μ => e.observed P (K μ) μ (some p) / μ) (𝓝[>] 0)
      (𝓝 (holdingForm e.left.survival e.right.survival e.left.time e.right.time
        (∫ ω, e.left.age ω ∂P) (∫ ω, e.right.age ω ∂P) (fun k => ∫ ω, e.T k ω ∂P) p)) :=
  Experiment.pattern_probability_firstOrder h p _
    (fun μ hμ => Experiment.observed_envelope h (K μ) hμ.le p)

/-- Let `P` be a probability measure, with measurable integrable daughter ages and ancestral times
at 2, 3 and 4 lineages. For one common scoring kernel at each rate, let `cᵢⱼ` be the observed
probability of pattern `pᵢⱼ` at rate `μ`. As `μ → 0⁺`, the scaled contrast `((c₁₀−c₀₁)/2 +
(c₂₀−c₀₂) + (c₂₁−c₁₂)/2) / μ` tends to `t₁−t₂`, the split-time difference in generations. The
limit does not assert equality at a fixed positive rate. -/
theorem Experiment.observed_contrast_limit {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : ℝ → Scoring Ω) :
    let c := fun p μ => e.observed P (K μ) μ (some p)
    Tendsto (fun μ => ((c .p10 μ - c .p01 μ) / 2 + (c .p20 μ - c .p02 μ) +
      (c .p21 μ - c .p12 μ) / 2) / μ) (𝓝[>] 0) (𝓝 (e.left.time - e.right.time)) :=
  Experiment.split_contrast_limit h (fun p μ => e.observed P (K μ) μ (some p))
    (fun p μ hμ => Experiment.observed_envelope h (K μ) hμ.le p)

/-- Under a probability measure `P` with measurable integrable daughter ages and ancestral times
at 2, 3 and 4 lineages, the probabilities of any two distinct observed outcomes add to at most one
at every rate `μ ≥ 0`. Either outcome may be the residual. Both are scored in the same experiment.
-/
theorem Experiment.observed_pair_le_one {Ω : Type*} [MeasurableSpace Ω] {e : Experiment Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : e.Regular P) (K : Scoring Ω)
    {μ : ℝ} (hμ : 0 ≤ μ) {p q : Option Pattern} (hpq : p ≠ q) :
    e.observed P K μ p + e.observed P K μ q ≤ 1 := by
  rw [← Experiment.sum_observed h K hμ]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({p, q} : Finset _))
    (fun r _ _ => e.observed_nonneg P K hμ r)
  simpa [hpq] using hsub

end Domains.Biology.PopulationGenetics.PairedSample
