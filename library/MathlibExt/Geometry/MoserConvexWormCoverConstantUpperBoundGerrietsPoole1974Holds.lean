/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover
public import MathlibExt.Geometry.MoserWormCover.HalfDisk
public import MathlibExt.Geometry.MoserWormCover.HalfSemidisk
public import MathlibExt.Geometry.MoserWormCover.MinimalConvexCover
public import MathlibExt.Geometry.MoserWormCover.UpperBoundPiOverFour
public import MathlibExt.Geometry.MoserConvexWormCoverConstantUpperBoundWetzel1973Holds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The Gerriets–Poole bound for convex worm covers

`MoserConvexWormCoverConstant.upperBoundGerrietsPoole1974_holds` follows by cutting
one vertex off a rhombus. Three projections control the two pairs of parallel sides
and the height needed to accommodate the cut.
-/

@[expose] public section

open MeasureTheory Set

namespace MoserConvexWormCoverConstant


/-- **Statement of the Gerriets–Poole upper bound $0.2861$ for convex worm covers.** The
proposition that Moser's convex worm cover constant, the infimum of the areas of convex planar
sets containing a rotated and translated copy of every planar curve of length $1$, is at most
$0.2861$.

Source: Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc
adaptation.
-/
def upperBoundGerrietsPoole1974 : Prop := convexWormCoverConstant ≤ (28610 : ℝ) / 100000

section Helpers

noncomputable section

private abbrev slope : ℝ := 433 / 250

private def directions : Set ℂ := {⟨1, slope⟩, ⟨-1, slope⟩, ⟨0, 2⟩}

private lemma small (w : ℂ) (hw : w ∈ directions) : ‖w‖ ≤ 2 := by
  simp only [directions, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl <;>
    rw [Complex.norm_def, Real.sqrt_le_iff] <;> norm_num [Complex.normSq_apply, slope]

private lemma close (w v : ℂ) (hw : w ∈ directions) (hv : v ∈ directions) :
    ‖w - v‖ ≤ 2 := by
  simp only [directions, mem_insert_iff, mem_singleton_iff] at hw hv
  rcases hw with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rw [Complex.norm_def, Real.sqrt_le_iff] <;> norm_num [Complex.normSq_apply, slope]

private lemma three (arc : UnitArc) {a b c d : ArcParameter}
    (h : a ≤ b) (i : b ≤ c) (j : c ≤ d) :
    dist (arc.path a) (arc.path b) + dist (arc.path b) (arc.path c) +
      dist (arc.path c) (arc.path d) ≤ 1 := by
  let p : ℕ → ArcParameter
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d
  have hp : Monotone p := by
    apply monotone_nat_of_le_succ
    rintro (_ | _ | _ | n)
    exacts [h, i, j, le_rfl]
  have H := eVariationOn.sum_le (f := arc.path) (n := 3) hp (fun n => mem_univ (p n))
  rw [arc.length_eq_one] at H
  simpa [Finset.sum_range_succ, p, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg,
    ENNReal.ofReal_le_one, dist_comm] using H

-- On the overlap of the two parameter intervals we charge the combined increment.
private lemma ordered (arc : UnitArc) (f g : ArcParameter → ℝ)
    (hf : ∀ x y, f y - f x ≤ 2 * dist (arc.path x) (arc.path y))
    (hg : ∀ x y, g y - g x ≤ 2 * dist (arc.path x) (arc.path y))
    (hs : ∀ x y, f y - f x + (g y - g x) ≤ 2 * dist (arc.path x) (arc.path y))
    {a b c d : ArcParameter} (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c) :
    f b - f a + (g d - g c) ≤ 2 := by
  rcases le_total b c with h | h
  · linarith [three arc hab h hcd, hf a b, hg c d, dist_nonneg (x := arc.path b)
      (y := arc.path c)]
  rcases le_total b d with i | i
  · linarith [three arc hac h i, hf a c, hs c b, hg b d]
  · linarith [three arc hac hcd i, hf a c, hs c d, hf d b]

private def turn (θ : ℝ) (z : ℂ) : ℂ := move θ 0 z

private lemma opposite (θ : ℝ) (z : ℂ) : turn (θ + Real.pi) z = -turn θ z := by
  simp [turn, move, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]

private def proj (w z : ℂ) : ℝ := (w * z).re

private lemma increment (arc : UnitArc) (θ : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 2)
    (x y : ArcParameter) :
    proj w (turn θ (arc.path y)) - proj w (turn θ (arc.path x)) ≤
      2 * dist (arc.path x) (arc.path y) := by
  unfold proj turn
  rw [← Complex.sub_re, ← mul_sub]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, ← dist_eq_norm, (move_isometry θ 0).dist_eq, dist_comm]
  exact mul_le_mul_of_nonneg_right hw dist_nonneg

private def bad (arc : UnitArc) (s : ℝ) : Set ℝ :=
  {θ | ∃ w ∈ directions, ∃ a b : ArcParameter, a ≤ b ∧
    1 < s * (proj w (turn θ (arc.path b)) - proj w (turn θ (arc.path a)))}

private lemma bad_open (arc : UnitArc) (s : ℝ) : IsOpen (bad arc s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro θ ⟨w, hw, a, b, h, ht⟩
  have hc : Continuous fun t : ℝ =>
      s * (proj w (turn t (arc.path b)) - proj w (turn t (arc.path a))) := by
    unfold proj turn move
    fun_prop
  exact Filter.mem_of_superset ((isOpen_lt continuous_const hc).mem_nhds ht)
    fun _ hi => ⟨w, hw, a, b, h, hi⟩

private lemma incompatible (arc : UnitArc) (θ : ℝ) (h : θ ∈ bad arc 1)
    (k : θ ∈ bad arc (-1)) : False := by
  obtain ⟨w, hw, a, b, hab, h₁⟩ := h
  obtain ⟨v, hv, c, d, hcd, h₂⟩ := k
  let f := fun x => proj w (turn θ (arc.path x))
  let g := fun x => -proj v (turn θ (arc.path x))
  have hf : ∀ x y, f y - f x ≤ 2 * dist (arc.path x) (arc.path y) :=
    increment arc θ w (small w hw)
  have hg : ∀ x y, g y - g x ≤ 2 * dist (arc.path x) (arc.path y) := by
    intro x y
    simpa [g, proj] using increment arc θ (-v) (by simpa using small v hv) x y
  have hs (x y) : f y - f x + (g y - g x) ≤ 2 * dist (arc.path x) (arc.path y) := by
    have H := increment arc θ (w - v) (close w v hw hv) x y
    simp only [f, g, proj, sub_mul, Complex.sub_re] at H ⊢
    linarith
  have h₃ : 1 < f b - f a := by simpa [f] using h₁
  have h₄ : 1 < g d - g c := by unfold g; linarith
  rcases le_total a c with i | i
  · linarith [ordered arc f g hf hg hs hab hcd i]
  · have H := ordered arc g f hg hf (fun x y => by rw [add_comm]; exact hs x y) hcd hab i
    linarith

private lemma balanced (arc : UnitArc) :
    ∃ θ : ℝ, ∀ w ∈ directions, ∀ a b : ArcParameter,
      proj w (turn θ (arc.path b)) - proj w (turn θ (arc.path a)) ≤ 1 := by
  have hex : ∃ θ, θ ∉ bad arc 1 ∪ bad arc (-1) := by
    by_contra! h
    have flip (s θ : ℝ) (hs : θ ∈ bad arc s) : θ + Real.pi ∈ bad arc (-s) := by
      obtain ⟨w, hw, a, b, i, j⟩ := hs
      refine ⟨w, hw, a, b, i, ?_⟩
      simp only [opposite, proj, mul_neg, Complex.neg_re] at j ⊢
      linarith
    have hn : (univ ∩ bad arc 1).Nonempty ∧ (univ ∩ bad arc (-1)).Nonempty := by
      rcases h 0 with i | i
      · exact ⟨⟨0, trivial, i⟩, ⟨_, trivial, flip 1 0 i⟩⟩
      · exact ⟨⟨_, trivial, by simpa using flip (-1) 0 i⟩, ⟨0, trivial, i⟩⟩
    obtain ⟨θ, -, hp, hm⟩ := isPreconnected_univ _ _ (bad_open arc 1) (bad_open arc (-1))
      (fun x _ => h x) hn.1 hn.2
    exact incompatible arc θ hp hm
  obtain ⟨θ, ht⟩ := hex
  refine ⟨θ, fun w hw a b => ?_⟩
  by_contra! h
  rcases le_total a b with i | i
  · exact ht (.inl ⟨w, hw, a, b, i, by linarith⟩)
  · exact ht (.inr ⟨w, hw, b, a, i, by linarith⟩)

private def diamond : Set ℂ :=
  {z | |z.re - slope * z.im| ≤ 1 / 2 ∧ |-z.re - slope * z.im| ≤ 1 / 2}

private def pentagon : Set ℂ := diamond ∩ {z | z.im ≤ 1 / 4}

private lemma convex_pentagon : Convex ℝ pentagon := by
  rintro x ⟨⟨hx, hx'⟩, hx''⟩ y ⟨⟨hy, hy'⟩, hy''⟩ a b ha hb hab
  have mix (u v : ℝ) (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
      |a * u + b * v| ≤ 1 / 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
  change x.im ≤ 1 / 4 at hx''
  change y.im ≤ 1 / 4 at hy''
  simp only [pentagon, diamond, mem_inter_iff, mem_ofPred_eq, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · convert mix _ _ hx hy using 2
    ring
  · convert mix _ _ hx' hy' using 2
    ring
  · linarith [mul_le_mul_of_nonneg_left hx'' ha, mul_le_mul_of_nonneg_left hy'' hb]

private lemma covers : CoversEveryUnitArc pentagon := by
  intro arc
  obtain ⟨θ, hθ⟩ := balanced arc
  let p := fun t => turn θ (arc.path t)
  have center (w : ℂ) (hw : w ∈ directions) :
      ∃ m : ℝ, ∀ t, |proj w (p t) - m| ≤ 1 / 2 := by
    have hc : Continuous fun t => proj w (p t) := by
      unfold proj p turn move
      fun_prop
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    refine ⟨proj w (p a) + 1 / 2, fun t => abs_le.mpr ?_⟩
    have hl : proj w (p a) ≤ proj w (p t) := ha (mem_univ t)
    have hu : proj w (p t) - proj w (p a) ≤ 1 := hθ w hw a t
    constructor <;> linarith
  obtain ⟨m, hm⟩ := center ⟨1, slope⟩ (by simp [directions])
  obtain ⟨n, hn⟩ := center ⟨-1, slope⟩ (by simp [directions])
  let τ : ℂ := ⟨(n - m) / 2, (m + n) / (2 * slope)⟩
  let q := fun t => p t + τ
  have hd (t) : q t ∈ diamond := by
    have h := hm t
    have k := hn t
    simp only [diamond, mem_ofPred_eq, q, τ, Complex.add_re, Complex.add_im, proj,
      Complex.mul_re, slope] at h k ⊢
    constructor
    · convert h using 2
      ring
    · convert k using 2
      ring
  by_cases ht : ∀ t, (q t).im ≤ 1 / 4
  · refine ⟨θ, τ, fun t => ?_⟩
    have e : move θ τ (arc.path t) = q t := by simp [q, p, turn, move]
    rw [e]
    exact ⟨hd t, ht t⟩
  push Not at ht
  obtain ⟨u, hu⟩ := ht
  refine ⟨θ + Real.pi, -τ, fun t => ?_⟩
  have e : move (θ + Real.pi) (-τ) (arc.path t) = -q t := by
    have H := opposite θ (arc.path t)
    simp only [turn, move, add_zero] at H
    simp only [q, p, turn, move, add_zero, H]
    ring
  rw [e]
  refine ⟨?_, ?_⟩
  · obtain ⟨h, k⟩ := hd t
    simp only [diamond, mem_ofPred_eq, Complex.neg_re, Complex.neg_im]
    constructor
    · rw [← abs_neg (_ - _)]
      convert h using 2
      ring
    · rw [← abs_neg (_ - _)]
      convert k using 2
      ring
  · have H : proj ⟨0, 2⟩ (p t) - proj ⟨0, 2⟩ (p u) ≤ 1 :=
      hθ _ (by simp [directions]) u t
    change (-q t).im ≤ 1 / 4
    simp only [q, Complex.neg_im, Complex.add_im, proj, Complex.mul_re] at hu H ⊢
    linarith

-- A small margin lets open horizontal slices include the boundary of the polygon.
private abbrev radius : ℝ := 500001 / 1000000

private def strip (k a b : ℝ) : Set ℂ :=
  (Prod.swap ∘ Complex.measurableEquivRealProd) ⁻¹'
    regionBetween (fun y => -(radius + k * y)) (fun y => radius + k * y) (Icc a b)

private lemma strip_area (k a b : ℝ) (hab : a ≤ b)
    (h : ∀ y ∈ Icc a b, 0 ≤ radius + k * y) :
    volume (strip k a b) =
      ENNReal.ofReal ((b - a) * (2 * radius) + 2 * k * ((b ^ 2 - a ^ 2) / 2)) := by
  have hp : MeasurePreserving (Prod.swap ∘ Complex.measurableEquivRealProd)
      volume ((volume : Measure ℝ).prod volume) := by
    have he := Complex.volume_preserving_equiv_real_prod
    rw [Measure.volume_eq_prod] at he
    exact Measure.measurePreserving_swap.comp he
  have hf : Continuous fun y : ℝ => -(radius + k * y) := by fun_prop
  have hg : Continuous fun y : ℝ => radius + k * y := by fun_prop
  have hm := measurableSet_regionBetween hf.measurable hg.measurable
    (measurableSet_Icc (a := a) (b := b))
  rw [strip, hp.measure_preimage hm.nullMeasurableSet,
    volume_regionBetween_eq_integral hf.integrableOn_Icc hg.integrableOn_Icc
      measurableSet_Icc (fun y hy => by linarith [h y hy]),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have he : ((fun y : ℝ => radius + k * y) - (fun y => -(radius + k * y))) =
      fun y => 2 * radius + 2 * k * y := by
    ext y
    simp only [Pi.sub_apply]
    ring
  rw [he, intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]

private lemma area : volume pentagon ≤ ENNReal.ofReal (28610 / 100000 : ℝ) := by
  have hs : pentagon ⊆ strip slope (-125 / 433) 0 ∪ strip (-slope) 0 (1 / 4) := by
    rintro z ⟨⟨hx, hy⟩, hz⟩
    change z.im ≤ 1 / 4 at hz
    obtain ⟨h₁, h₂⟩ := abs_le.mp hx
    obtain ⟨h₃, h₄⟩ := abs_le.mp hy
    unfold slope at h₁ h₂ h₃ h₄
    rcases le_total z.im 0 with i | i
    · left
      change z.im ∈ Icc (-125 / 433) 0 ∧
        z.re ∈ Ioo (-(radius + slope * z.im)) (radius + slope * z.im)
      simp only [mem_Icc, mem_Ioo, radius, slope]
      constructor <;> constructor <;> linarith
    · right
      change z.im ∈ Icc 0 (1 / 4) ∧
        z.re ∈ Ioo (-(radius + -slope * z.im)) (radius + -slope * z.im)
      simp only [mem_Icc, mem_Ioo, radius, slope]
      constructor <;> constructor <;> linarith
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [strip_area _ _ _ (by norm_num) (by
        intro y hy
        unfold slope radius
        linarith [hy.1]),
      strip_area _ _ _ (by norm_num) (by
        intro y hy
        unfold slope radius
        linarith [hy.2]),
      ← ENNReal.ofReal_add (by norm_num [radius, slope]) (by norm_num [radius, slope])]
  apply ENNReal.ofReal_le_ofReal
  norm_num [radius, slope]

end

end Helpers

/-- **Gerriets–Poole upper bound for the convex worm cover constant.** Moser's convex worm cover
constant, the infimum of the areas of convex planar sets containing a rotated and translated copy
of every planar curve of length $1$, is at most $0.2861$.

Source: Optimization Problems, constant 13a, closed claim `upperBoundGerrietsPoole1974`. -/
public theorem upperBoundGerrietsPoole1974_holds : upperBoundGerrietsPoole1974
    := by
  exact convexUpperBound_of_cover (by norm_num)
    ⟨pentagon, ⟨covers.nonempty, convex_pentagon, covers⟩, area⟩

end MoserConvexWormCoverConstant
