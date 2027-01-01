/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.Quantile
import MathlibExt.Probability.CdfContinuityPoints

/-!
# Industry dynamics with private scrap values and setup costs

A firm's probability of being active next period encodes a cutoff on its private draw.
We integrate over ranks to avoid assigning an infinite cutoff a real value. The centered
integrals below are proved to agree with the cutoff formulas and to extend continuously
and uniquely to pure decisions.

## References

* [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
  (RAND Journal of Economics 41, 2010, §2, pp. 219–225;
  §4, pp. 228–229)][doraszelski2010computable].
-/

@[expose] public noncomputable section

namespace Economics.IndustryDynamics

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- A scrap value or setup cost has a measurable nonnegative density of total mass one,
positive inside an interval with nonempty interior and zero off that interval. The draw
has finite absolute first moment. The interval need not be closed or bounded.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, pp. 219–220, and Assumption 1(iv), pp. 228–229)][doraszelski2010computable]. -/
structure Shock where
  interval : Set ℝ
  connected : interval.OrdConnected
  nonempty : (interior interval).Nonempty
  density : ℝ → ℝ
  measurable : Measurable density
  nonneg : ∀ x, 0 ≤ density x
  positive : ∀ x ∈ interior interval, 0 < density x
  outside : ∀ x ∉ interval, density x = 0
  normalized : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (density x))
  finiteMean : Integrable (fun x : ℝ ↦ x) (volume.withDensity fun x ↦ ENNReal.ofReal (density x))

namespace Shock

variable (d : Shock)

/-- The private draw has law $\mu(A) = \int_A f(x)\,dx$. The paper specifies a positive
density on connected support and a finite first moment. We realize the law here by weighting
Lebesgue measure and derive the inverse and centered-tail properties from these assumptions.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, pp. 219–220; §4, Assumption 1(iv), pp. 228–229)][doraszelski2010computable]. -/
abbrev law : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (d.density x)

instance instIsProbabilityMeasureLaw : IsProbabilityMeasure d.law := d.normalized

private theorem ae_mem : ∀ᵐ x ∂d.law, x ∈ d.interval := by
  apply (ae_withDensity_iff d.measurable.ennreal_ofReal).2
  exact ae_of_all _ fun x hx ↦ by_contra fun h ↦ hx (by simp [d.outside x h])

private theorem interior_of_not_bounds {y : ℝ} (hl : y ∉ lowerBounds d.interval)
    (hu : y ∉ upperBounds d.interval) : y ∈ interior d.interval := by
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ d.interval, a < y := by
    by_contra! h; exact hl fun _ ha ↦ h _ ha
  obtain ⟨b, hb, hyb⟩ : ∃ b ∈ d.interval, y < b := by
    by_contra! h; exact hu fun _ hb ↦ h _ hb
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioo_mem_nhds hay hyb)
    (Ioo_subset_Icc_self.trans (d.connected.out ha hb)))

/-- Between distinct points of the closed support the draw law has positive mass,
so its distribution function is strictly increasing there. -/
theorem strictMonoOn_cdf : StrictMonoOn (cdf d.law) (closure d.interval) := by
  intro a ha b hb hab
  have h : d.law (Ioc a b) ≠ 0 := by
    rw [ne_eq, law, withDensity_apply_eq_zero d.measurable.ennreal_ofReal]
    intro hz
    apply (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
    apply measure_mono_null _ hz
    intro x hx
    refine ⟨ENNReal.ofReal_ne_zero_iff.mpr (d.positive x (d.interior_of_not_bounds ?_ ?_)),
      hx.1, hx.2.le⟩
    · rw [← lowerBounds_closure]; exact fun h ↦ hx.1.not_ge (h ha)
    · rw [← upperBounds_closure]; exact fun h ↦ hx.2.not_ge (h hb)
  rwa [MathlibExt.Probability.CdfContinuityPoints.measure_Ioc_eq_ofReal_cdf,
    ENNReal.ofReal_ne_zero_iff, sub_pos] at h

private theorem cdf_zero {y : ℝ} (h : y ∈ lowerBounds d.interval) : cdf d.law y = 0 := by
  rw [cdf_eq_real]
  have he : Iic y =ᵐ[d.law] ({y} : Set ℝ) := by
    filter_upwards [d.ae_mem] with x hx
    exact ⟨fun hxy ↦ le_antisymm hxy (h hx), fun hxy ↦ (show x = y from hxy).le⟩
  rw [measureReal_congr he, measureReal_def, measure_singleton, ENNReal.toReal_zero]

private theorem cdf_one {y : ℝ} (h : y ∈ upperBounds d.interval) : cdf d.law y = 1 := by
  rw [cdf_eq_real]
  have he : Iic y =ᵐ[d.law] univ := by
    filter_upwards [d.ae_mem] with x hx using iff_of_true (h hx) trivial
  rw [measureReal_congr he, probReal_univ]

/-- The graph of the finite inverse: at level `p` the cutoff is the point of the closed
support where the distribution function is `p`. An unbounded end has no real cutoff.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, p. 223, footnote 12)][doraszelski2010computable]. -/
def IsCutoff (p y : ℝ) : Prop := y ∈ closure d.interval ∧ cdf d.law y = p

/-- At an interior probability the quantile is in the interior of the interval and is
its unique cutoff, even allowing points on the boundary. -/
theorem cutoff_quantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    cdfQuantile d.law p ∈ interior d.interval ∧
      ∀ y, d.IsCutoff p y ↔ y = cdfQuantile d.law p := by
  have hq := cdf_cdfQuantile_eq_of_continuousAt d.law hp
    ((MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
      _ _).2 (measure_singleton _))
  have hi : cdfQuantile d.law p ∈ interior d.interval := d.interior_of_not_bounds
    (fun h ↦ hp.1.ne (by rw [← hq, d.cdf_zero h]))
    (fun h ↦ hp.2.ne (by rw [← hq, d.cdf_one h]))
  have hc := subset_closure (interior_subset hi)
  refine ⟨hi, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
  · exact d.strictMonoOn_cdf.injOn hy.1 hc (hy.2.trans hq.symm)
  · rintro rfl; exact ⟨hc, hq⟩

/-- A real cutoff for probability zero is precisely a finite left endpoint. -/
theorem cutoff_zero_iff (y : ℝ) : d.IsCutoff 0 y ↔ IsGLB d.interval y := by
  constructor
  · rintro ⟨hy, he⟩
    refine isGLB_of_mem_closure (fun x hx ↦ le_of_not_gt fun h ↦ ?_) hy
    exact (d.strictMonoOn_cdf (subset_closure hx) hy h).not_ge (he ▸ cdf_nonneg d.law x)
  · exact fun h ↦ ⟨h.mem_closure (d.nonempty.mono interior_subset), d.cdf_zero h.1⟩

/-- A real cutoff for probability one is precisely a finite right endpoint. -/
theorem cutoff_one_iff (y : ℝ) : d.IsCutoff 1 y ↔ IsLUB d.interval y := by
  constructor
  · rintro ⟨hy, he⟩
    refine isLUB_of_mem_closure (fun x hx ↦ le_of_not_gt fun h ↦ ?_) hy
    exact (d.strictMonoOn_cdf hy (subset_closure hx) h).not_ge (he ▸ cdf_le_one d.law x)
  · exact fun h ↦ ⟨h.mem_closure (d.nonempty.mono interior_subset), d.cdf_one h.1⟩

/-- The unconditional mean of the incumbent's scrap value or the entrant's setup cost,
before the firm observes the draw.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, pp. 219–220)][doraszelski2010computable]. -/
def mean : ℝ := ∫ x, x ∂d.law

/-- Centered scrap (`upper = true`, ranks above `p`) or setup cost (`upper = false`,
ranks below `p`), integrated against the full law without renormalizing the tail.
The rank representation and its endpoint values are derived here.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, (4), (7), (10), pp. 223–225; Proposition 1, p. 229)][doraszelski2010computable]. -/
def adjustment (upper : Bool) (p : ℝ) : ℝ :=
  ∫ x, if upper then (if p < cdf d.law x then x - d.mean else 0)
    else (if cdf d.law x < p then x - d.mean else 0) ∂d.law

/-- At any finite cutoff the correction is the centered integral strictly above or
strictly below that cutoff. This includes finite endpoints. -/
theorem adjustment_eq {p y : ℝ} (h : d.IsCutoff p y) (upper : Bool) :
    d.adjustment upper p = ∫ x in (if upper then Ioi y else Iio y), x - d.mean ∂d.law := by
  rw [adjustment, ← integral_indicator (by split <;> measurability)]
  apply integral_congr_ae
  filter_upwards [d.ae_mem] with x hx
  cases upper <;> simp [indicator_apply, ← h.2,
    d.strictMonoOn_cdf.lt_iff_lt h.1 (subset_closure hx),
    d.strictMonoOn_cdf.lt_iff_lt (subset_closure hx) h.1]

private theorem ae_cdf_ne (p : ℝ) : ∀ᵐ x ∂d.law, cdf d.law x ≠ p := by
  have h : {x | x ∈ d.interval ∧ cdf d.law x = p}.Subsingleton := by
    intro x hx y hy
    exact d.strictMonoOn_cdf.injOn (subset_closure hx.1) (subset_closure hy.1)
      (hx.2.trans hy.2.symm)
  have hne : ∀ᵐ x ∂d.law, ¬(x ∈ d.interval ∧ cdf d.law x = p) := by
    simpa only [ae_iff, not_not] using h.countable.measure_zero d.law
  filter_upwards [d.ae_mem, hne] with x hx he using fun e ↦ he ⟨hx, e⟩

/-- Pure decisions have no correction, including when the distribution has no finite
cutoff at the given end. -/
@[simp] theorem adjustment_endpoints (upper : Bool) :
    d.adjustment upper 0 = 0 ∧ d.adjustment upper 1 = 0 := by
  have h : (∫ x, x - d.mean ∂d.law) = 0 := by
    rw [integral_sub d.finiteMean (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  cases upper <;> constructor
  · simp [adjustment, not_lt_of_ge (cdf_nonneg d.law _)]
  · refine (integral_congr_ae ?_).trans h
    filter_upwards [d.ae_cdf_ne 1] with x hx using by simp [(cdf_le_one d.law x).lt_of_ne hx]
  · refine (integral_congr_ae ?_).trans h
    filter_upwards [d.ae_cdf_ne 0] with x hx using by simp [(cdf_nonneg d.law x).lt_of_ne hx.symm]
  · simp [adjustment, not_lt_of_ge (cdf_le_one d.law _)]

/-- Both centered tails vary continuously with the probability, also at zero and one. -/
theorem continuous_adjustment (upper : Bool) : Continuous (d.adjustment upper) := by
  rw [continuous_iff_continuousAt]
  intro p
  unfold adjustment
  apply continuousAt_of_dominated (bound := fun x ↦ ‖x - d.mean‖)
  · filter_upwards with q
    have hm := (monotone_cdf d.law).measurable
    cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      apply Measurable.aestronglyMeasurable
    · exact Measurable.ite (measurableSet_lt hm measurable_const)
        (measurable_id.sub measurable_const) measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_const hm)
        (measurable_id.sub measurable_const) measurable_const
  · filter_upwards with q
    filter_upwards with x
    split_ifs <;> simp
  · exact (d.finiteMean.sub (integrable_const d.mean)).norm
  · filter_upwards [d.ae_cdf_ne p] with x hx
    apply ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y :=
      if upper then (if p < cdf d.law x then x - d.mean else 0)
      else (if cdf d.law x < p then x - d.mean else 0)))
    rcases hx.lt_or_gt with h | h
    · filter_upwards [eventually_gt_nhds h] with q hq using by simp [h, hq, h.not_gt, hq.not_gt]
    · filter_upwards [eventually_lt_nhds h] with q hq using by simp [h, hq, h.not_gt, hq.not_gt]

/-- Any continuous completion on the closed probability interval agrees everywhere
there with the rank formula if it agrees for interior probabilities. -/
theorem adjustment_unique (upper : Bool) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (he : EqOn g (d.adjustment upper) (Ioo 0 1)) : EqOn g (d.adjustment upper) (Icc 0 1) :=
  he.of_subset_closure hg (d.continuous_adjustment upper).continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])

/-- Private draws for which the firm stays or enters. At an interior probability take
strictly smaller draws than the cutoff, and at zero and one use literal pure decisions.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, pp. 222–224, (3)–(7))][doraszelski2010computable]. -/
def participation (p : unitInterval) : Set ℝ :=
  if (p : ℝ) = 0 then ∅ else if (p : ℝ) = 1 then univ else Iio (cdfQuantile d.law p)

/-- From a rival's point of view the cutoff decision has the prescribed probability. -/
theorem prob_participation (p : unitInterval) : d.law.real (d.participation p) = p := by
  unfold participation
  split_ifs with h₀ h₁
  · simp [h₀]
  · rw [probReal_univ, h₁]
  · have hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨p.2.1.lt_of_ne (Ne.symm h₀), p.2.2.lt_of_ne h₁⟩
    rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
    exact (((d.cutoff_quantile hp).2 _).mpr rfl).2

end Shock

/-- With zero-based labels, the last of `M + 1` states denotes a potential entrant;
the previous `M` denote incumbents. The public state lists all `N` slots.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, p. 219)][doraszelski2010computable]. -/
abbrev State (N M : ℕ) := Fin N → Fin (M + 1)

variable {N M : ℕ}

/-- An incumbent may invest any amount in $[0,\bar x]$ and a potential entrant any
amount in $[0,\bar x^e]$, with the caps given by `incumbentCap` and `entryCap`.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, p. 220 and (8), p. 224)][doraszelski2010computable]. -/
abbrev Investment (incumbentCap entryCap : ℝ≥0) (s : Fin (M + 1)) :=
  ↥(Icc (0 : ℝ) (if s = Fin.last M then (entryCap : ℝ) else (incumbentCap : ℝ)))

/-- Industry primitives. Incumbents earn current product-market profits before exit
and entry take effect. Only firms that stay or enter (`χ i = true`) implement investments.
The joint transition assigns nonnegative masses summing to one and puts mass only on
states in which precisely these firms are incumbents. It need not factor across firms.
The income formula takes a real discount parameter without imposing conditions for
existence of equilibrium.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, pp. 219–221, (1), and p. 225, (10))][doraszelski2010computable]. -/
structure Model (N M : ℕ) where
  scrap : Shock
  setup : Shock
  discount : ℝ
  incumbentCap : ℝ≥0
  entryCap : ℝ≥0
  profit : (i : Fin N) → (ω : State N M) → ω i ≠ Fin.last M → ℝ
  transition : (ω : State N M) → (χ : Fin N → Bool) →
    ((j : {j // χ j = true}) → Investment incumbentCap entryCap (ω j)) →
    Convexity.StdSimplex ℝ (State N M)
  active : ∀ ω χ x ω', (transition ω χ x).weights ω' ≠ 0 →
    ∀ i, ω' i ≠ Fin.last M ↔ χ i = true

namespace Model

variable (G : Model N M)

/-- A fresh independent pair of potential draws for every date and firm. The incumbent
uses only its own scrap coordinate, the potential entrant only its own setup coordinate.
The second, unused draw in each slot is a convention of this realization.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, pp. 219–220)][doraszelski2010computable]. -/
def privateDraws : Measure ((ℕ × Fin N) → ℝ × ℝ) :=
  Measure.infinitePi fun _ ↦ G.scrap.law.prod G.setup.law

/-- An action pairs a probability in $[0,1]$ of remaining or entering with investment
conditional on doing so: $[0,\bar x]$ for an incumbent and $[0,\bar x^e]$ for a potential
entrant.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, (8) and the following paragraph, p. 224)][doraszelski2010computable]. -/
abbrev Action (ω : State N M) (i : Fin N) :=
  ↥unitInterval × Investment G.incumbentCap G.entryCap (ω i)

/-- A stationary Markov strategy assigns to every public state a probability in $[0,1]$
of remaining or entering and an investment in $[0,\bar x]$ for an incumbent or
$[0,\bar x^e]$ for a potential entrant. It does not depend on the date or past states.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, (8) and the following paragraph, p. 224)][doraszelski2010computable]. -/
abbrev Strategy (i : Fin N) := (ω : State N M) → G.Action ω i

/-- At a given date and public state, participation is decided from the firm's own
scrap draw if incumbent, its own setup draw otherwise, with no rival's draw as input.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, pp. 219–221 and pp. 223–224)][doraszelski2010computable]. -/
def activeEvent (t : ℕ) (i : Fin N) (ω : State N M) (a : G.Action ω i) :
    Set ((ℕ × Fin N) → ℝ × ℝ) :=
  if ω i = Fin.last M then
    (Prod.snd ∘ Function.eval (t, i)) ⁻¹' G.setup.participation a.1
  else
    (Prod.fst ∘ Function.eval (t, i)) ⁻¹' G.scrap.participation a.1

/-- The private decision at every date has the probability in the public action. -/
theorem prob_activeEvent (t : ℕ) (i : Fin N) (ω : State N M) (a : G.Action ω i) :
    G.privateDraws.real (G.activeEvent t i ω a) = a.1 := by
  have hm (d : Shock) : MeasurableSet (d.participation a.1) := by
    unfold Shock.participation
    split_ifs <;> measurability
  have he := measurePreserving_eval_infinitePi
    (fun _ : ℕ × Fin N ↦ G.scrap.law.prod G.setup.law) (t, i)
  unfold activeEvent privateDraws
  split
  · rw [← map_measureReal_apply (measurable_snd.comp he.measurable) (hm G.setup),
      ← Measure.map_map measurable_snd he.measurable, he.map_eq, Measure.map_snd_prod,
      measure_univ, one_smul, Shock.prob_participation]
  · rw [← map_measureReal_apply (measurable_fst.comp he.measurable) (hm G.scrap),
      ← Measure.map_map measurable_fst he.measurable, he.map_eq, Measure.map_fst_prod,
      measure_univ, one_smul, Shock.prob_participation]

/-- Conditional continuation value for firm `i`. Fix its decision to stay or enter, even
when it would do so with probability zero, and integrate the transition-weighted value
over independent Bernoulli decisions of the rivals. The investment vector restricts to
firms active at the end of the period.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, (1), p. 221; (2), p. 222; (5)–(7), pp. 223–224)][doraszelski2010computable]. -/
def continuation (i : Fin N) (ω : State N M) (u : ∀ j, G.Action ω j) (V : State N M → ℝ) : ℝ :=
  ∫ χ : Fin N → Bool, ∑ ω',
    (G.transition ω χ (fun j ↦ (u j).2)).weights ω' * V ω'
    ∂Measure.pi (fun j ↦ bernoulliMeasure true false (if j = i then 1 else (u j).1))

/-- Local income before the private draw. An incumbent earns its current profit plus
expected scrap on exit or net continuation on staying. A potential entrant pays setup
cost only on entry and earns nothing on staying out. Both pay for investment only when
active next period. The centered upper and lower tails adjust for selection on the draw.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, (4), (7), (10), pp. 223–225)][doraszelski2010computable]. -/
def localIncome (i : Fin N) (ω : State N M) (u : ∀ j, G.Action ω j) (V : State N M → ℝ) : ℝ :=
  let p : ℝ := (u i).1
  let x : ℝ := (u i).2
  let future := G.discount * G.continuation i ω u V
  if h : ω i = Fin.last M then
    -G.setup.adjustment false p + p * (-G.setup.mean - x + future)
  else
    G.profit i ω h + (1 - p) * G.scrap.mean + G.scrap.adjustment true p + p * (-x + future)

/-- **Stationary Markov-perfect equilibrium with random scrap values and setup costs.**
For every firm in every state, its value is the least upper bound of local incomes over
all feasible unilateral replacements of its action, holding rivals' actions and its own
continuation value function fixed. Its prescribed action attains that bound. Feasibility
uses the whole unit interval of participation probabilities and the appropriate closed
investment interval, even in states never reached from the initial state.

Source: [U. Doraszelski and M. Satterthwaite, *Computable Markov-perfect industry dynamics*
(2010, §2, (8)–(10) and equilibrium, pp. 224–225)][doraszelski2010computable]. -/
def IsStationaryMarkovPerfect (V : Fin N → State N M → ℝ) (u : ∀ i, G.Strategy i) : Prop :=
  ∀ i ω,
    let a := fun j ↦ u j ω
    IsLUB (range fun b : G.Action ω i ↦ G.localIncome i ω (Function.update a i b) (V i))
      (V i ω) ∧ G.localIncome i ω a (V i) = V i ω

end Model

end Economics.IndustryDynamics
