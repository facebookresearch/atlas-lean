/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Bertrand's paradox: three random chords and three probabilities

Draw a chord of the unit circle at random. How likely is it to be longer than $\sqrt3$, the side of
the equilateral triangle inscribed in the circle? The answer depends on what "at random" means, and
three natural laws for the chord give three different answers. With two independent uniform
endpoints on the circle the probability is $1/3$; with the chord perpendicular to a radius at a
distance from the centre uniform in $[0, 1]$ it is $1/2$; with a midpoint uniform in the unit disc
it is $1/4$. In each case "at least $\sqrt3$" gives the same value as "longer than $\sqrt3$".

The point of the unit circle at the position $s \in \mathbb{R}/\mathbb{Z}$ is the point at the angle
$2\pi s$, and the chord between the points at the positions $s$ and $t$ has the length
$2 |\sin(\pi (s - t))|$. A chord at the distance $d \in [0, 1]$ from the centre has the length
$2\sqrt{1 - d^2}$, and so has the chord whose midpoint is at the distance $d$ from the centre.

* `chordBetween`, `chordAtDistance`: the length of the chord between two points of the unit circle,
  and the length of a chord at a given distance from the centre.
* `measureReal_chordBetween`: for two independent uniform points of the unit circle, the chord
  between them is longer than $\sqrt3$ with probability $1/3$, and at least $\sqrt3$ with
  probability $1/3$.
* `measureReal_chordAtDistance`: for a distance uniform in $[0, 1]$, the chord at this distance from
  the centre is longer than $\sqrt3$ with probability $1/2$, and at least $\sqrt3$ with probability
  $1/2$.
* `measureReal_chordAtMidpoint`: for a midpoint uniform in the unit disc, the chord with this
  midpoint is longer than $\sqrt3$ with probability $1/4$, and at least $\sqrt3$ with probability
  $1/4$.

**Reading.** The chord between the points at the positions $0$ and $1/3$ has the length $\sqrt3$, as
has the chord at the distance $1/2$ from the centre, and the diameter has the length $2$; the three
probabilities $1/4 < 1/3 < 1/2$ are different (tests).

## References

* J. Bertrand, *Calcul des probabilités*, Gauthier-Villars, Paris, 1889.
-/

@[expose] public section

namespace MathlibExt.Probability.BertrandParadox

open MeasureTheory ProbabilityTheory Real Set AddCircle

/-- **The length of the chord between two points of the unit circle.** For the points at the
positions $z$ and $w$ of $\mathbb{R}/\mathbb{Z}$, at the angles $2\pi z$ and $2\pi w$, let
$x \in [0, 1)$ be the position of $z$ counted from $w$, the number in $[0, 1)$ that represents
$z - w$. The length of the chord is $2 \sin(\pi x)$, which is $2 |\sin(\pi (s - t))|$ for any
numbers $s$ and $t$ that represent $z$ and $w$.

Source: introduced here, as notation. -/
noncomputable def chordBetween (z w : UnitAddCircle) : ℝ :=
  2 * Real.sin (π * (equivIco 1 0 (z - w) : ℝ))

/-- **The length of a chord of the unit circle at a given distance from the centre.** A chord at the
distance $d \in [0, 1]$ from the centre of the unit circle has the length $2\sqrt{1 - d^2}$; the
definition takes this formula for every real $d$.

Source: introduced here, as notation. -/
noncomputable def chordAtDistance (d : ℝ) : ℝ := 2 * √(1 - d ^ 2)

/-! ### Chords between two points of the circle -/

-- The position of a point counted from `0`, in `[0, 1)`.
private noncomputable def pos (z : UnitAddCircle) : ℝ := (equivIco 1 0 z : ℝ)

private lemma pos_mem (z : UnitAddCircle) : pos z ∈ Ico (0 : ℝ) 1 := by
  have := (equivIco 1 0 z).2
  simpa [pos] using this

private lemma measurable_pos : Measurable pos :=
  measurable_subtype_coe.comp (measurableEquivIco 1 0).measurable

-- For `x ∈ [0, 1)`, `2 sin(πx)` exceeds `√3` exactly when `x ∈ (1/3, 2/3)`.
private lemma sin_iff {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (√3 < 2 * Real.sin (π * x) ↔ x ∈ Ioo (1 / 3 : ℝ) (2 / 3)) ∧
      (√3 ≤ 2 * Real.sin (π * x) ↔ x ∈ Icc (1 / 3 : ℝ) (2 / 3)) := by
  have hpi := Real.pi_pos
  have h3 : √3 = 2 * Real.sin (π / 3) := by rw [Real.sin_pi_div_three]; ring
  have hm : π / 3 ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  rcases le_or_gt x (1 / 2) with hle | hgt
  · have hmem : π * x ∈ Icc (-(π / 2)) (π / 2) := ⟨by nlinarith [hx.1], by nlinarith⟩
    rw [h3]
    constructor
    · rw [mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),
        Real.strictMonoOn_sin.lt_iff_lt hm hmem]
      constructor
      · intro h
        exact ⟨by nlinarith, by linarith⟩
      · intro h
        nlinarith [h.1]
    · rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),
        Real.strictMonoOn_sin.le_iff_le hm hmem]
      constructor
      · intro h
        exact ⟨by nlinarith, by linarith⟩
      · intro h
        nlinarith [h.1]
  · have hsym : Real.sin (π * x) = Real.sin (π * (1 - x)) := by
      rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub]
    have hmem : π * (1 - x) ∈ Icc (-(π / 2)) (π / 2) :=
      ⟨by nlinarith [hx.2], by nlinarith⟩
    rw [h3, hsym]
    constructor
    · rw [mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),
        Real.strictMonoOn_sin.lt_iff_lt hm hmem]
      constructor
      · intro h
        exact ⟨by linarith, by nlinarith⟩
      · intro h
        nlinarith [h.2]
    · rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),
        Real.strictMonoOn_sin.le_iff_le hm hmem]
      constructor
      · intro h
        exact ⟨by linarith, by nlinarith⟩
      · intro h
        nlinarith [h.2]

-- An arc of positions in an interval `I ⊆ (0, 1)` has the measure of `I`.
private lemma volume_arc {I : Set ℝ} (hI : MeasurableSet I) (hI0 : I ⊆ Ioo 0 1) :
    volume {z : UnitAddCircle | pos z ∈ I} = volume I := by
  have hmeas : MeasurableSet {z : UnitAddCircle | pos z ∈ I} := measurable_pos hI
  rw [add_projection_respects_measure 1 0 hmeas, zero_add]
  congr 1
  ext a
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioc]
  have hc := coe_equivIco_mk_apply (p := (1 : ℝ)) a
  simp only [div_one, mul_one] at hc
  change (equivIco 1 0 (a : UnitAddCircle) : ℝ) ∈ I ∧ _ ↔ _
  rw [hc]
  constructor
  · rintro ⟨h, h0, h1⟩
    rcases h1.lt_or_eq with h1 | rfl
    · rwa [Int.fract_eq_self.2 ⟨h0.le, h1⟩] at h
    · rw [Int.fract_one] at h
      exact absurd (hI0 h).1 (lt_irrefl 0)
  · intro h
    have h' := hI0 h
    refine ⟨?_, h'.1, h'.2.le⟩
    rwa [Int.fract_eq_self.2 ⟨h'.1.le, h'.2⟩]

-- Two independent uniform points have their difference in an arc with the arc's measure.
private lemma volume_diff_mem {I : Set ℝ} (hI : MeasurableSet I) (hI0 : I ⊆ Ioo 0 1) :
    (volume : Measure (UnitAddCircle × UnitAddCircle)) {p | pos (p.1 - p.2) ∈ I} = volume I := by
  have hS : MeasurableSet {p : UnitAddCircle × UnitAddCircle | pos (p.1 - p.2) ∈ I} :=
    (measurable_pos.comp (measurable_fst.sub measurable_snd)) hI
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS]
  have hsec : ∀ w : UnitAddCircle,
      volume ((fun z => (z, w)) ⁻¹' {p : UnitAddCircle × UnitAddCircle | pos (p.1 - p.2) ∈ I}) =
        volume I := by
    intro w
    have : (fun z => (z, w)) ⁻¹' {p : UnitAddCircle × UnitAddCircle | pos (p.1 - p.2) ∈ I} =
        (fun z => z + -w) ⁻¹' {z | pos z ∈ I} := by
      ext z
      simp [sub_eq_add_neg]
    rw [this, measure_preimage_add_right, volume_arc hI hI0]
  simp_rw [hsec]
  rw [lintegral_const]
  simp

/-- **For two independent uniform points of the unit circle, the chord between them is longer than
$\sqrt3$ with probability $1/3$, and at least $\sqrt3$ with probability $1/3$.** Let the positions
$z$ and $w$ of two points of the unit circle be independent and uniform in $\mathbb{R}/\mathbb{Z}$.
Then the chord between them has a length larger than $\sqrt3$ with probability $1/3$, and a length
at least $\sqrt3$ with probability $1/3$.

Source: in substance, J. Bertrand, *Calcul des probabilités*, Gauthier-Villars, Paris, 1889. Derived
here: the statement in this form. -/
theorem measureReal_chordBetween :
    (volume : Measure (UnitAddCircle × UnitAddCircle)).real
        {p | √3 < chordBetween p.1 p.2} = 1 / 3 ∧
      (volume : Measure (UnitAddCircle × UnitAddCircle)).real
        {p | √3 ≤ chordBetween p.1 p.2} = 1 / 3 := by
  have e1 : {p : UnitAddCircle × UnitAddCircle | √3 < chordBetween p.1 p.2} =
      {p | pos (p.1 - p.2) ∈ Ioo (1 / 3 : ℝ) (2 / 3)} := by
    ext p
    exact (sin_iff (pos_mem _)).1
  have e2 : {p : UnitAddCircle × UnitAddCircle | √3 ≤ chordBetween p.1 p.2} =
      {p | pos (p.1 - p.2) ∈ Icc (1 / 3 : ℝ) (2 / 3)} := by
    ext p
    exact (sin_iff (pos_mem _)).2
  constructor
  · rw [measureReal_def, e1, volume_diff_mem measurableSet_Ioo
      (Ioo_subset_Ioo (by norm_num) (by norm_num)), Real.volume_Ioo]
    norm_num
  · rw [measureReal_def, e2, volume_diff_mem measurableSet_Icc
      (Icc_subset_Ioo (by norm_num) (by norm_num)), Real.volume_Icc]
    norm_num

/-! ### Chords at a given distance from the centre -/

-- A chord at distance `r ≥ 0` is longer than `√3` exactly when `r < 1/2`.
private lemma chordAtDistance_iff {r : ℝ} (hr : 0 ≤ r) :
    (√3 < chordAtDistance r ↔ r < 1 / 2) ∧ (√3 ≤ chordAtDistance r ↔ r ≤ 1 / 2) := by
  have h2 : chordAtDistance r = √(4 * (1 - r ^ 2)) := by
    rw [chordAtDistance, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h2]
  constructor
  · rw [Real.sqrt_lt_sqrt_iff (by norm_num)]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · constructor
    · intro h
      have h3 : (0 : ℝ) < √(4 * (1 - r ^ 2)) := lt_of_lt_of_le (by positivity) h
      rw [Real.sqrt_pos] at h3
      rw [Real.sqrt_le_sqrt_iff h3.le] at h
      nlinarith
    · intro h
      rw [Real.sqrt_le_sqrt_iff (by nlinarith)]
      nlinarith

/-- **For a distance uniform in $[0, 1]$, the chord at this distance from the centre is longer than
$\sqrt3$ with probability $1/2$, and at least $\sqrt3$ with probability $1/2$.** Let the chord be
perpendicular to a radius of the unit circle, at a distance $d$ from the centre that is uniform in
$[0, 1]$; the direction of the radius does not change the length. Then the chord has a length larger
than $\sqrt3$ with probability $1/2$, and a length at least $\sqrt3$ with probability $1/2$.

Source: in substance, J. Bertrand, *Calcul des probabilités*, Gauthier-Villars, Paris, 1889. Derived
here: the statement in this form. -/
theorem measureReal_chordAtDistance :
    (volume[|Icc (0 : ℝ) 1]).real {d | √3 < chordAtDistance d} = 1 / 2 ∧
      (volume[|Icc (0 : ℝ) 1]).real {d | √3 ≤ chordAtDistance d} = 1 / 2 := by
  have h1 : Icc (0 : ℝ) 1 ∩ {d | √3 < chordAtDistance d} = Ico 0 (1 / 2) := by
    ext d
    simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩
      exact ⟨h0, ((chordAtDistance_iff h0).1).1 h⟩
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, by linarith⟩, ((chordAtDistance_iff h0).1).2 h⟩
  have h2 : Icc (0 : ℝ) 1 ∩ {d | √3 ≤ chordAtDistance d} = Icc 0 (1 / 2) := by
    ext d
    simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩
      exact ⟨h0, ((chordAtDistance_iff h0).2).1 h⟩
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, by linarith⟩, ((chordAtDistance_iff h0).2).2 h⟩
  constructor
  · rw [measureReal_def, cond_apply measurableSet_Icc, h1, Real.volume_Icc, Real.volume_Ico]
    norm_num
  · rw [measureReal_def, cond_apply measurableSet_Icc, h2, Real.volume_Icc, Real.volume_Icc]
    norm_num

/-- **For a midpoint uniform in the unit disc, the chord with this midpoint is longer than $\sqrt3$
with probability $1/4$, and at least $\sqrt3$ with probability $1/4$.** Let the midpoint $m$ of the
chord be uniform in the open unit disc of the plane, so that the chord has the length
$2\sqrt{1 - \|m\|^2}$. Then the chord has a length larger than $\sqrt3$ with probability $1/4$, and
a length at least $\sqrt3$ with probability $1/4$.

Source: in substance, J. Bertrand, *Calcul des probabilités*, Gauthier-Villars, Paris, 1889. Derived
here: the statement in this form. -/
theorem measureReal_chordAtMidpoint :
    (volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1]).real
        {m | √3 < chordAtDistance ‖m‖} = 1 / 4 ∧
      (volume[|Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1]).real
        {m | √3 ≤ chordAtDistance ‖m‖} = 1 / 4 := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hB0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hBt : μ (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : {m : EuclideanSpace ℝ (Fin 2) | √3 < chordAtDistance ‖m‖} = Metric.ball 0 (1 / 2) := by
    ext m
    simp only [mem_ofPred_eq, mem_ball_zero_iff]
    exact ((chordAtDistance_iff (norm_nonneg m)).1)
  have h2 : {m : EuclideanSpace ℝ (Fin 2) | √3 ≤ chordAtDistance ‖m‖} =
      Metric.closedBall 0 (1 / 2) := by
    ext m
    simp only [mem_ofPred_eq, mem_closedBall_zero_iff]
    exact ((chordAtDistance_iff (norm_nonneg m)).2)
  have hsub1 : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.ball 0 (1 / 2) =
      Metric.ball 0 (1 / 2) :=
    inter_eq_right.2 (Metric.ball_subset_ball (by norm_num))
  have hsub2 : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.closedBall 0 (1 / 2) =
      Metric.closedBall 0 (1 / 2) :=
    inter_eq_right.2 (Metric.closedBall_subset_ball (by norm_num))
  have key : ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
      μ S = ENNReal.ofReal ((1 / 2) ^ 2) * μ (Metric.ball 0 1) →
      (μ (Metric.ball 0 1))⁻¹ * μ S = ENNReal.ofReal (1 / 4) := by
    intro S hS
    rw [hS, mul_comm, mul_assoc, mul_comm (μ (Metric.ball 0 1)),
      ENNReal.inv_mul_cancel hB0 hBt, mul_one]
    norm_num
  constructor
  · rw [measureReal_def, cond_apply Metric.isOpen_ball.measurableSet, h1, hsub1,
      key _ (by rw [Measure.addHaar_ball μ 0 (by norm_num : (0 : ℝ) ≤ 1 / 2), hfin]),
      ENNReal.toReal_ofReal (by norm_num)]
  · rw [measureReal_def, cond_apply Metric.isOpen_ball.measurableSet, h2, hsub2,
      key _ (by rw [Measure.addHaar_closedBall μ 0 (by norm_num : (0 : ℝ) ≤ 1 / 2), hfin]),
      ENNReal.toReal_ofReal (by norm_num)]

end MathlibExt.Probability.BertrandParadox
