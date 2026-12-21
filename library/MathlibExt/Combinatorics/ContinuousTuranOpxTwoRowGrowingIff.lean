/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuranGrid
public import MathlibExt.Combinatorics.ContinuousTuranMonotonicity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Computability.Ackermann
public import MathlibExt.Combinatorics.ContinuousTuranRectangleAlteration
public import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound
public import MathlibExt.Combinatorics.ContinuousTuranPlanarIncrement
public import MathlibExt.Combinatorics.ContinuousTuranProjection
public import MathlibExt.Combinatorics.ContinuousTuranStaircase
public import MathlibExt.Combinatorics.ContinuousTuranSuperadditivity
public import MathlibExt.Combinatorics.ContinuousTuran
public import MathlibExt.Combinatorics.ContinuousTuranOpxUnionSegmentLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxDDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridIsBigO
public import MathlibExt.Combinatorics.ContinuousTuranExistsOpxIsBigORpow
public import MathlibExt.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.MeanInequalities
import MathlibExt.Combinatorics.ContinuousTuranAvoidance

/-!
# Two-row patterns of growing width

* `MetaMathlibExt.opx_two_row_growing_iff` characterizes near-quadratic avoidance area
  in terms of the width of the pattern.
-/

namespace MetaMathlibExt

section Helpers

open MeasureTheory Set
open scoped ENNReal

private theorem strip_le_opx {P : Set (ℝ × ℝ)} {n w : ℝ}
    (hn : 0 ≤ n) (hmin : (0 : ℝ) ∈ Prod.fst '' P) (hmax : w ∈ Prod.fst '' P)
    (hw : 0 < w) : min n w * n ≤ opx n P := by
  obtain ⟨p, hp, hp0⟩ := hmin
  obtain ⟨q, hq, hqw⟩ := hmax
  let S := Ioo 0 (min n w) ×ˢ Ioo 0 n
  have hSq : S ⊆ Icc 0 n ×ˢ Icc 0 n :=
    prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (min_le_left _ _)))
      Ioo_subset_Icc_self
  have hfree : ¬ PointSetContainsPattern S P :=
    not_pointSetContainsPattern_of_fst_gap hp hq (by simpa [hp0, hqw] using hw)
      (by simp [hp0, hqw]) fun _ hr => hr.1
  have harea : volume.real S = min n w * n := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo, sub_zero, sub_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (le_min hn hw.le), ENNReal.toReal_ofReal hn]
  rw [← harea]
  exact volume_real_le_opx_of_avoids (isOpen_Ioo.prod isOpen_Ioo) hSq hfree

-- A common horizontal slice contains the interval needed by both rows once its measure exceeds
-- the width of the pattern.
private theorem common_slice_le {P S : Set (ℝ × ℝ)} {n w a b : ℝ}
    (hw : 0 ≤ w) (hx : ∀ p ∈ P, p.1 ∈ Icc 0 w) (hy : ∀ p ∈ P, p.2 = 0 ∨ p.2 = 1)
    (hS : IsOpen S) (hSn : S ⊆ Icc 0 n ×ˢ Icc 0 n) (hfree : ¬ PointSetContainsPattern S P)
    (ha : a ∈ Icc 0 n) (hab : 1 ≤ b - a) :
    volume {x : ℝ | (x, a) ∈ S ∧ (x, b) ∈ S} ≤ ENNReal.ofReal w := by
  let R : Set (ℝ × ℝ) := S ∩ (fun p : ℝ × ℝ => (p.1, p.2 + (b - a))) ⁻¹' S
  have hR : IsOpen R := hS.inter (hS.preimage (by fun_prop))
  have havoid : ¬ PointSetContainsPattern R (Icc 0 (0 + w) ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨f, g, hf, -, hfg⟩
    have hmem (p : ℝ × ℝ) (hp : p ∈ P) :
        (f p.1, g 0) ∈ S ∧ (f p.1, g 0 + (b - a)) ∈ S :=
      hfg (p.1, 0) ⟨by simpa only [zero_add] using hx p hp, mem_singleton _⟩
    apply hfree
    refine ⟨f, fun y => g 0 + y * (b - a), ?_, ?_, ?_⟩
    · intro p hp q hq hpq
      exact hf (p.1, 0) ⟨by simpa only [zero_add] using hx p hp, mem_singleton _⟩
        (q.1, 0) ⟨by simpa only [zero_add] using hx q hq, mem_singleton _⟩ hpq
    · intro p hp q hq hpq
      linarith [mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hpq.le),
        mul_sub_left_distrib (b - a) p.2 q.2, mul_comm (b - a) p.2, mul_comm (b - a) q.2]
    · intro p hp
      rcases hy p hp with h | h
      · simpa only [h, zero_mul, add_zero] using (hmem p hp).1
      · simpa only [h, one_mul] using (hmem p hp).2
  have h := volume_section_le_of_segment_free hw hR (inter_subset_left.trans hSn) havoid a ha
  have hab' : a + (b - a) = b := by ring
  simpa only [R, mem_inter_iff, mem_preimage, hab'] using h

private theorem volume_close_pairs (n : ℝ) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc 0 n ∧ |p.2 - p.1| < 1} =
      ENNReal.ofReal 2 * ENNReal.ofReal n := by
  let D : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 n ∧ |p.2 - p.1| < 1}
  have hD : MeasurableSet D :=
    (measurable_fst measurableSet_Icc).inter
      (measurableSet_lt (f := fun p : ℝ × ℝ => |p.2 - p.1|) (by fun_prop) measurable_const)
  change volume D = _
  rw [Measure.volume_eq_prod, Measure.prod_apply hD]
  have hsection (y : ℝ) : volume (Prod.mk y ⁻¹' D) =
      (Icc 0 n).indicator (fun _ => ENNReal.ofReal 2) y := by
    by_cases hy : y ∈ Icc 0 n
    · have he : Prod.mk y ⁻¹' D = Ioo (y - 1) (y + 1) := by
        ext z
        change (y ∈ Icc 0 n ∧ |z - y| < 1) ↔ y - 1 < z ∧ z < y + 1
        simp only [hy, true_and, abs_lt]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      rw [he, indicator_of_mem hy, Real.volume_Ioo]
      congr 1
      ring
    · have he : Prod.mk y ⁻¹' D = ∅ :=
        eq_empty_of_forall_notMem fun _ hz => hy hz.1
      rw [he, measure_empty, indicator_of_notMem hy]
  simp_rw [hsection]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero]

-- Count triples consisting of a horizontal coordinate and two heights above it.
private theorem volume_le_of_rows_free {P S : Set (ℝ × ℝ)} {n w : ℝ}
    (hn : 0 < n) (hw : 0 ≤ w) (hx : ∀ p ∈ P, p.1 ∈ Icc 0 w)
    (hy : ∀ p ∈ P, p.2 = 0 ∨ p.2 = 1)
    (hS : IsOpen S) (hSn : S ⊆ Icc 0 n ×ˢ Icc 0 n) (hfree : ¬ PointSetContainsPattern S P) :
    volume.real S ≤ (n ^ 3 * (w + 2)) ^ (1 / 2 : ℝ) := by
  let I := Icc (0 : ℝ) n
  let T : Set (ℝ × (ℝ × ℝ)) := {p | (p.1, p.2.1) ∈ S ∧ (p.1, p.2.2) ∈ S}
  have hT : MeasurableSet T :=
    (hS.measurableSet.preimage (by fun_prop)).inter (hS.measurableSet.preimage (by fun_prop))
  let m : ℝ → ℝ≥0∞ := fun x => volume (Prod.mk x ⁻¹' S)
  have hm : Measurable m := measurable_measure_prodMk_left hS.measurableSet
  have hsupport : Function.support m ⊆ I := by
    intro x hx
    by_contra hxI
    have he : Prod.mk x ⁻¹' S = ∅ := eq_empty_of_forall_notMem fun _ hz => hxI (hSn hz).1
    exact hx (by simp [m, he])
  have hvol : volume S = ∫⁻ x in I, m x := by
    rw [setLIntegral_eq_of_support_subset hsupport, Measure.volume_eq_prod,
      Measure.prod_apply hS.measurableSet]
  have hTvol : volume T = ∫⁻ x, m x ^ 2 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hT]
    refine lintegral_congr fun x => ?_
    change volume ((Prod.mk x ⁻¹' S) ×ˢ (Prod.mk x ⁻¹' S)) = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, sq]
  let D := I ×ˢ I
  let N : Set (ℝ × ℝ) := {p | p.1 ∈ I ∧ |p.2 - p.1| < 1}
  have hDm : MeasurableSet D := measurableSet_Icc.prod measurableSet_Icc
  have hNm : MeasurableSet N :=
    (measurable_fst measurableSet_Icc).inter
      (measurableSet_lt (f := fun p : ℝ × ℝ => |p.2 - p.1|) (by fun_prop) measurable_const)
  have hslice (p : ℝ × ℝ) :
      volume ((fun x : ℝ => (x, p)) ⁻¹' T) ≤
        D.indicator (fun _ => ENNReal.ofReal w) p + N.indicator (fun _ => ENNReal.ofReal n) p := by
    let U := (fun x : ℝ => (x, p)) ⁻¹' T
    by_cases hp : p ∈ D
    · rw [indicator_of_mem hp]
      by_cases hclose : p ∈ N
      · rw [indicator_of_mem hclose]
        calc
          volume U ≤ volume I := measure_mono fun _ hxU => (hSn hxU.1).1
          _ = ENNReal.ofReal n := by simp [I, Real.volume_Icc]
          _ ≤ _ := le_add_of_nonneg_left zero_le
      · rw [indicator_of_notMem hclose, add_zero]
        have hgap : 1 ≤ |p.2 - p.1| := le_of_not_gt fun h => hclose ⟨hp.1, h⟩
        rcases le_total p.1 p.2 with hab | hba
        · rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hgap
          exact common_slice_le hw hx hy hS hSn hfree hp.1 hgap
        · rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub] at hgap
          change volume {x : ℝ | (x, p.1) ∈ S ∧ (x, p.2) ∈ S} ≤ _
          simpa only [and_comm] using
            common_slice_le hw hx hy hS hSn hfree hp.2 hgap
    · have he : U = ∅ :=
        eq_empty_of_forall_notMem fun _ hxU => hp ⟨(hSn hxU.1).2, (hSn hxU.2).2⟩
      change volume U ≤ _
      rw [he, measure_empty]
      exact zero_le
  have hIvol : volume I = ENNReal.ofReal n := by simp [I, Real.volume_Icc]
  have hTle : volume T ≤ ENNReal.ofReal (n ^ 2 * (w + 2)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT]
    refine (lintegral_mono hslice).trans_eq ?_
    rw [lintegral_add_right _ (measurable_const.indicator hNm),
      lintegral_indicator_const hDm, lintegral_indicator_const hNm,
      show volume N = _ from volume_close_pairs n,
      show volume D = (ENNReal.ofReal n) ^ 2 by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hIvol, sq]]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hn.le,
      ENNReal.ofReal_add hw (by norm_num), mul_add, sq, mul_comm (ENNReal.ofReal w)]
    ac_rfl
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I)
    Real.HolderConjugate.two_two hm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, hIvol] at hHolder
  have hm2 : ∫⁻ x in I, m x ^ (2 : ℝ) ≤ ENNReal.ofReal (n ^ 2 * (w + 2)) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
    simp_rw [ENNReal.rpow_natCast]
    exact (setLIntegral_le_lintegral _ _).trans (hTvol ▸ hTle)
  have hbound : volume S ≤ ENNReal.ofReal ((n ^ 3 * (w + 2)) ^ (1 / 2 : ℝ)) := by
    rw [hvol]
    refine hHolder.trans ?_
    calc
      _ ≤ (ENNReal.ofReal (n ^ 2 * (w + 2))) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal n) ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        have hprod : (n ^ 2 * (w + 2)) * n = n ^ 3 * (w + 2) := by ring
        rw [hprod, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound

open Filter in
private theorem eventually_le_rpow (c a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℝ in atTop, c ≤ n ^ a :=
  (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop c)

end Helpers

@[expose] public section

/-- **Two-row patterns of growing width.** For each real $n$ let $Q_n \subseteq \mathbb{R}^2$
be a set all of whose points have $y$-coordinate $0$ or $1$, whose least $x$-coordinate is $0$
and whose greatest $x$-coordinate is $s(n)$. Then the following are equivalent: for every
$\varepsilon > 0$, $\operatorname{opx}(n, Q_n) \ge n^{2 - \varepsilon}$ for all sufficiently large
real $n$; and for every $\varepsilon > 0$, $s(n) \ge n^{1 - \varepsilon}$ for all sufficiently
large real $n$.

In asymptotic notation: $\operatorname{opx}(n, Q_n) = \Omega(n^{2 - o(1)})$ if and only if
$s(n) = \Omega(n^{1 - o(1)})$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1,
Proposition 6.4 (`integers-2024-A1-prop-6-4`). -/
public theorem opx_two_row_growing_iff (s : ℝ → ℝ) (Q : ℝ → Set (ℝ × ℝ))
    (hmin : ∀ n, IsLeast (Prod.fst '' Q n) 0) (hmax : ∀ n, IsGreatest (Prod.fst '' Q n) (s n))
    (hy : ∀ n, ∀ p ∈ Q n, p.2 = 0 ∨ p.2 = 1) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, n ^ (2 - ε) ≤ opx n (Q n)) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, n ^ (1 - ε) ≤ s n
    := by
  have hx (n : ℝ) (p : ℝ × ℝ) (hp : p ∈ Q n) : p.1 ∈ Set.Icc 0 (s n) :=
    ⟨(hmin n).2 (Set.mem_image_of_mem Prod.fst hp), (hmax n).2 (Set.mem_image_of_mem Prod.fst hp)⟩
  have hs (n : ℝ) : 0 ≤ s n := (hmax n).2 (hmin n).1
  constructor
  · intro h ε hε
    let δ := min (ε / 4) (1 / 4)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδε : δ ≤ ε / 4 := min_le_left _ _
    have hδquarter : δ ≤ 1 / 4 := min_le_right _ _
    filter_upwards [h δ hδ, Filter.eventually_ge_atTop (1 : ℝ),
      eventually_le_rpow 4 (1 - 2 * δ) (by linarith),
      eventually_le_rpow 2 (ε - 2 * δ) (by linarith)] with n hlow hn hfour htwo
    have hn0 : 0 < n := by positivity
    have hrad : 0 ≤ n ^ 3 * (s n + 2) := mul_nonneg (by positivity) (by linarith [hs n])
    have hupper : opx n (Q n) ≤ (n ^ 3 * (s n + 2)) ^ (1 / 2 : ℝ) :=
      (opx_le_iff (Real.rpow_nonneg hrad _)).2 fun _ hS hSn hfree =>
        volume_le_of_rows_free hn0 (hs n) (hx n) (hy n) hS hSn hfree
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) (hlow.trans hupper) 2
    have hleft : (n ^ (2 - δ : ℝ)) ^ (2 : ℕ) = n ^ 3 * n ^ (1 - 2 * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast, ← Real.rpow_add hn0]
      congr 1
      push_cast
      ring
    have hright : ((n ^ 3 * (s n + 2)) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = n ^ 3 * (s n + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrad]
      norm_num
    rw [hleft, hright] at hsq
    have hwidth : n ^ (1 - 2 * δ) ≤ s n + 2 := le_of_mul_le_mul_left hsq (by positivity)
    have hscale : n ^ (1 - ε) * n ^ (ε - 2 * δ) = n ^ (1 - 2 * δ) := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    have hdouble := mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hn0.le (1 - ε))
    rw [hscale] at hdouble
    linarith
  · intro h ε hε
    filter_upwards [h ε hε, Filter.eventually_ge_atTop (1 : ℝ)] with n hwidth hn
    have hn0 : 0 < n := by positivity
    have hw := (Real.rpow_pos_of_pos hn0 (1 - ε)).trans_le hwidth
    have hnwidth : n ^ (1 - ε) ≤ n := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn (show 1 - ε ≤ 1 by linarith)
    calc
      n ^ (2 - ε) = n ^ (1 - ε) * n := by rw [← Real.rpow_add_one hn0.ne']; congr 1; ring
      _ ≤ min n (s n) * n := mul_le_mul_of_nonneg_right (le_min hnwidth hwidth) hn0.le
      _ ≤ opx n (Q n) := strip_le_opx hn0.le (hmin n).1 (hmax n).1 hw

end

end MetaMathlibExt
