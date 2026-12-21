/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import MathlibExt.Geometry.MoserWormCover.UpperBoundPiOverFour
import MathlibExt.MeasureTheory.Measure.Lebesgue.AreaBySections

/-!
# Gerriets' upper bound for the convex worm cover constant

This module states `upperBoundGerriets1972`, that the convex worm cover constant is at most
`0.3214`, and proves it as `upperBoundGerriets1972_holds` by exhibiting a convex universal cover of
smaller area: the rhombus cut out by two strips of width `1/2` meeting at 60 degrees, of area
`1 / (2 √3) ≈ 0.2887`.

* `MoserConvexWormCoverConstant.upperBoundGerriets1972`
* `MoserConvexWormCoverConstant.upperBoundGerriets1972_holds`
-/

@[expose] public section

open MeasureTheory Set

namespace MoserConvexWormCoverConstant

/-- **Statement of Gerriets' upper bound $0.3214$ for convex worm covers.** The proposition that
Moser's convex worm cover constant, the infimum of the areas of convex planar sets containing a
rotated and translated copy of every planar curve of length $1$, is at most $0.3214$.

Source: Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc
adaptation.
-/
def upperBoundGerriets1972 : Prop := convexWormCoverConstant ≤ (3214 : ℝ) / 10000

section Helpers

private def projection (a z : ℂ) : ℝ := (a * z).re

private lemma projection_sub (a z w : ℂ) :
    projection a (z - w) = projection a z - projection a w := by
  simp [projection, mul_sub]

private lemma projection_le_norm {a : ℂ} (ha : ‖a‖ = 1) (z : ℂ) :
    projection a z ≤ ‖z‖ := by
  simpa [projection, norm_mul, ha] using Complex.re_le_norm (a * z)

private lemma three_steps (arc : UnitArc) {s t u v : ArcParameter}
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    ‖arc.path t - arc.path s‖ + ‖arc.path u - arc.path t‖ + ‖arc.path v - arc.path u‖ ≤ 1 := by
  let p : ℕ → ArcParameter
    | 0 => s
    | 1 => t
    | 2 => u
    | _ => v
  have hp : Monotone p := by
    apply monotone_nat_of_le_succ
    rintro (_ | _ | _ | i)
    exacts [hst, htu, huv, le_rfl]
  have h := eVariationOn.sum_le (f := arc.path) (n := 3) hp (fun i => mem_univ (p i))
  rw [arc.length_eq_one] at h
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, p, edist_dist,
    dist_eq_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
    ENNReal.ofReal_le_one] using h

-- Split the two parameter intervals at their endpoints. On an overlap the projections add.
private lemma projection_pair_of_ordered_starts (arc : UnitArc)
    {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ‖a + b‖ = 1)
    {s t u v : ArcParameter} (hst : s ≤ t) (huv : u ≤ v) (hsu : s ≤ u) :
    projection a (arc.path t - arc.path s) + projection b (arc.path v - arc.path u) ≤ 1 := by
  have hadd (z : ℂ) : projection a z + projection b z = projection (a + b) z := by
    simp [projection, add_mul]
  rcases le_total t u with htu | hut
  · linarith [three_steps arc hst htu huv,
      projection_le_norm ha (arc.path t - arc.path s),
      projection_le_norm hb (arc.path v - arc.path u), norm_nonneg (arc.path u - arc.path t)]
  · rcases le_total t v with htv | hvt
    · have h₁ := projection_le_norm ha (arc.path u - arc.path s)
      have h₂ := (hadd (arc.path t - arc.path u)).le.trans (projection_le_norm hab _)
      have h₃ := projection_le_norm hb (arc.path v - arc.path t)
      simp only [projection_sub] at h₁ h₂ h₃ ⊢
      linarith [three_steps arc hsu hut htv]
    · have h₁ := projection_le_norm ha (arc.path u - arc.path s)
      have h₂ := (hadd (arc.path v - arc.path u)).le.trans (projection_le_norm hab _)
      have h₃ := projection_le_norm ha (arc.path t - arc.path v)
      simp only [projection_sub] at h₁ h₂ h₃ ⊢
      linarith [three_steps arc hsu huv hvt]

/-- A rotation multiplier for the angle of 120 degrees. -/
private noncomputable def turn : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma sqrt_three_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

private lemma norm_turn : ‖turn‖ = 1 := by
  rw [Complex.norm_def, turn, Complex.normSq_mk]
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [show (-1 / 2 : ℝ) * (-1 / 2) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 by
    nlinarith, Real.sqrt_one]

private lemma turn_add : 1 + turn = -(turn * turn) := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext <;>
    simp only [turn, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im] <;> nlinarith

private lemma turn_cycle : turn * (turn * turn) = 1 := by
  linear_combination (turn - 1) * turn_add

private lemma norm_turn_mul {a : ℂ} (ha : ‖a‖ = 1) : ‖turn * a‖ = 1 := by
  rw [norm_mul, norm_turn, ha, one_mul]

private lemma norm_add_turn_mul {a : ℂ} (ha : ‖a‖ = 1) : ‖a + turn * a‖ = 1 := by
  rw [show a + turn * a = (1 + turn) * a by ring, turn_add, norm_mul, norm_neg, norm_mul,
    norm_turn, ha, one_mul, one_mul]

/-- The arc has an ordered displacement projecting to more than half its length. -/
private def Bad (arc : UnitArc) (a : ℂ) : Prop :=
  ∃ s t : ArcParameter, s ≤ t ∧ 1 / 2 < projection a (arc.path t - arc.path s)

private lemma not_bad_pair (arc : UnitArc) {a b : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ‖a + b‖ = 1) :
    ¬ (Bad arc a ∧ Bad arc b) := by
  rintro ⟨⟨s, t, hst, h₁⟩, ⟨u, v, huv, h₂⟩⟩
  rcases le_total s u with hsu | hus
  · linarith [projection_pair_of_ordered_starts arc ha hb hab hst huv hsu]
  · rw [add_comm] at hab
    linarith [projection_pair_of_ordered_starts arc hb ha hab huv hst hus]

private lemma not_bad_turn (arc : UnitArc) {a : ℂ} (ha : ‖a‖ = 1) :
    ¬ (Bad arc a ∧ Bad arc (turn * a)) :=
  not_bad_pair arc ha (norm_turn_mul ha) (norm_add_turn_mul ha)

/-- An open condition on the multiplier, since any witnessing chord has a strict margin. -/
private lemma isOpen_bad (arc : UnitArc) : IsOpen {a : ℂ | Bad arc a} := by
  rw [show {a : ℂ | Bad arc a} =
      ⋃ (s : ArcParameter) (t : ArcParameter) (_ : s ≤ t),
        {a : ℂ | 1 / 2 < projection a (arc.path t - arc.path s)} by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Bad]]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))

private noncomputable def rotation (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

private lemma continuous_rotation : Continuous rotation :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private lemma norm_rotation (θ : ℝ) : ‖rotation θ‖ = 1 := by simp [rotation]

private lemma rotation_arg {a : ℂ} (ha : ‖a‖ = 1) : rotation a.arg = a := by
  simpa [rotation, ha] using Complex.norm_mul_exp_arg_mul_I a

private lemma turn_rotation (θ : ℝ) : rotation (turn.arg + θ) = turn * rotation θ := by
  calc
    rotation (turn.arg + θ) = rotation turn.arg * rotation θ := by
      simp only [rotation, Complex.ofReal_add, add_mul, Complex.exp_add]
    _ = turn * rotation θ := by rw [rotation_arg norm_turn]

private lemma turn_mul_cycle (a : ℂ) : turn * (turn * (turn * a)) = a := by
  rw [← mul_assoc turn turn a, ← mul_assoc turn (turn * turn) a, turn_cycle, one_mul]

-- The three open bad sets are pairwise disjoint. If they covered the angle line, the first
-- would be clopen. Rotation cyclically permutes the three sets, so it could be neither empty
-- nor the whole line.
private lemma exists_no_positive_bad (arc : UnitArc) :
    ∃ θ : ℝ, ¬ Bad arc (rotation θ) ∧ ¬ Bad arc (turn * rotation θ) ∧
      ¬ Bad arc (turn * (turn * rotation θ)) := by
  classical
  by_contra! h
  let A : Set ℝ := {θ | Bad arc (rotation θ)}
  let B : Set ℝ := {θ | Bad arc (turn * rotation θ)}
  let C : Set ℝ := {θ | Bad arc (turn * (turn * rotation θ))}
  have hA : IsOpen A := (isOpen_bad arc).preimage continuous_rotation
  have hB : IsOpen B := (isOpen_bad arc).preimage (continuous_const.mul continuous_rotation)
  have hC : IsOpen C := (isOpen_bad arc).preimage
    (continuous_const.mul (continuous_const.mul continuous_rotation))
  have hab (θ : ℝ) : ¬ (θ ∈ A ∧ θ ∈ B) := not_bad_turn arc (norm_rotation θ)
  have hca (θ : ℝ) : ¬ (θ ∈ C ∧ θ ∈ A) := by
    change ¬ (Bad arc (turn * (turn * rotation θ)) ∧ Bad arc (rotation θ))
    simpa only [turn_mul_cycle] using
      not_bad_turn arc (norm_turn_mul (norm_turn_mul (norm_rotation θ)))
  have hcover (θ : ℝ) : θ ∈ A ∨ θ ∈ B ∨ θ ∈ C := by
    by_cases ha : θ ∈ A
    · exact Or.inl ha
    by_cases hb : θ ∈ B
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr (h θ ha hb))
  have hcompl : Aᶜ = B ∪ C := by
    ext θ
    change θ ∉ A ↔ θ ∈ B ∨ θ ∈ C
    exact ⟨fun hn => (hcover θ).resolve_left hn,
      fun hb ha => hb.elim (fun hb => hab θ ⟨ha, hb⟩) (fun hc => hca θ ⟨hc, ha⟩)⟩
  have hclopen : IsClopen A := ⟨isOpen_compl_iff.mp (hcompl ▸ hB.union hC), hA⟩
  have habShift (θ : ℝ) : turn.arg + θ ∈ A ↔ θ ∈ B := by
    change Bad arc (rotation (turn.arg + θ)) ↔ _
    rw [turn_rotation]
    rfl
  have hacShift (θ : ℝ) : turn.arg + (turn.arg + θ) ∈ A ↔ θ ∈ C := by
    change Bad arc (rotation (turn.arg + (turn.arg + θ))) ↔ _
    rw [turn_rotation, turn_rotation]
    rfl
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · rcases hcover 0 with ha | hb | hc
    · simp [hempty] at ha
    · have hmem := (habShift 0).mpr hb
      simp [hempty] at hmem
    · have hmem := (hacShift 0).mpr hc
      simp [hempty] at hmem
  · exact hab 0 ⟨by simp [huniv], (habShift 0).mp (by simp [huniv])⟩

-- The negative multipliers also have at most one bad direction.
private lemma exists_good_pair (arc : UnitArc) :
    ∃ θ : ℝ, (¬ Bad arc (rotation θ) ∧ ¬ Bad arc (-rotation θ)) ∧
      (¬ Bad arc (turn * rotation θ) ∧ ¬ Bad arc (-(turn * rotation θ))) := by
  obtain ⟨θ, h₀, h₁, h₂⟩ := exists_no_positive_bad arc
  let a := rotation θ
  let b := turn * a
  let c := turn * b
  have hna : ‖-a‖ = 1 := by rw [norm_neg]; exact norm_rotation θ
  have hnb : ‖-b‖ = 1 := by rw [norm_neg]; exact norm_turn_mul (norm_rotation θ)
  have hab : ¬ (Bad arc (-a) ∧ Bad arc (-b)) := by
    simpa only [mul_neg] using not_bad_turn arc hna
  have hbc : ¬ (Bad arc (-b) ∧ Bad arc (-c)) := by
    simpa only [mul_neg] using not_bad_turn arc hnb
  have hca : ¬ (Bad arc (-c) ∧ Bad arc (-a)) := by
    have hc : ‖-c‖ = 1 := by rw [norm_neg]; exact norm_turn_mul (norm_turn_mul (norm_rotation θ))
    have hcycle : turn * c = a := turn_mul_cycle a
    simpa only [mul_neg, hcycle] using not_bad_turn arc hc
  by_cases ha : Bad arc (-a)
  · refine ⟨turn.arg + θ, ?_⟩
    rw [turn_rotation]
    exact ⟨⟨h₁, fun hb => hab ⟨ha, hb⟩⟩, h₂, fun hc => hca ⟨hc, ha⟩⟩
  by_cases hb : Bad arc (-b)
  · refine ⟨turn.arg + (turn.arg + θ), ?_⟩
    rw [turn_rotation, turn_rotation, turn_mul_cycle]
    exact ⟨⟨h₂, fun hc => hbc ⟨hb, hc⟩⟩, h₀, ha⟩
  exact ⟨θ, ⟨h₀, ha⟩, h₁, hb⟩

private lemma projection_range (arc : UnitArc) {a : ℂ}
    (hpos : ¬ Bad arc a) (hneg : ¬ Bad arc (-a)) :
    ∃ m : ℝ, ∀ t : ArcParameter, projection a (arc.path t) - m ∈ Icc 0 (1 / 2) := by
  have hcont : Continuous fun t => projection a (arc.path t) :=
    Complex.continuous_re.comp (continuous_const.mul arc.path.continuous)
  obtain ⟨s, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  refine ⟨projection a (arc.path s), fun t => ⟨sub_nonneg.mpr (hmin (mem_univ t)), ?_⟩⟩
  apply le_of_not_gt
  intro ht
  rcases le_total s t with hst | hts
  · exact hpos ⟨s, t, hst, by rwa [projection_sub]⟩
  · exact hneg ⟨t, s, hts, by
      rw [projection_sub]
      simp only [projection] at ht ⊢
      simp only [neg_mul, Complex.neg_re]
      linarith⟩

/-- The intersection of two strips of width one half at 60 degrees. -/
private noncomputable def rhombus : Set ℂ :=
  {z | z.re ∈ Icc 0 (1 / 2) ∧ projection turn z ∈ Icc 0 (1 / 2)}

private lemma projection_turn (z : ℂ) :
    projection turn z = -z.re / 2 - (Real.sqrt 3 / 2) * z.im := by
  simp only [projection, turn, Complex.mul_re]
  ring

private lemma rhombus_convex : Convex ℝ rhombus := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  have hI : Convex ℝ (Icc (0 : ℝ) (1 / 2)) := convex_Icc _ _
  refine ⟨?_, ?_⟩
  · simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using hI hx hy ha hb hab
  · have hadd : projection turn (a • x + b • y) =
        a * projection turn x + b * projection turn y := by
      simp only [projection_turn, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul]
      ring
    rw [hadd]
    exact hI hx' hy' ha hb hab

private lemma rhombus_covers : CoversEveryUnitArc rhombus := by
  intro arc
  obtain ⟨θ, ⟨ha, ha'⟩, hb, hb'⟩ := exists_good_pair arc
  obtain ⟨m, hm⟩ := projection_range arc ha ha'
  obtain ⟨n, hn⟩ := projection_range arc hb hb'
  let τ : ℂ := ⟨-m, (2 * n + m) / Real.sqrt 3⟩
  have hτ : projection turn τ = -n := by
    rw [projection_turn]
    change -(-m) / 2 - (Real.sqrt 3 / 2) * ((2 * n + m) / Real.sqrt 3) = -n
    field_simp [sqrt_three_pos.ne']
    ring
  refine ⟨θ, τ, fun t => ⟨?_, ?_⟩⟩
  · change (rotation θ * arc.path t + τ).re ∈ Icc 0 (1 / 2)
    simpa only [projection, Complex.add_re, show τ.re = -m from rfl, ← sub_eq_add_neg] using hm t
  · change projection turn (rotation θ * arc.path t + τ) ∈ Icc 0 (1 / 2)
    have heq : projection turn (rotation θ * arc.path t + τ) =
        projection (turn * rotation θ) (arc.path t) - n := by
      rw [show projection turn (rotation θ * arc.path t + τ) =
        projection (turn * rotation θ) (arc.path t) + projection turn τ by
          simp only [projection, mul_add, mul_assoc, Complex.add_re], hτ, sub_eq_add_neg]
    rw [heq]
    exact hn t

private lemma rhombus_volume : volume rhombus = ENNReal.ofReal (1 / (2 * Real.sqrt 3)) := by
  let E : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Icc 0 (1 / 2) ∧ -p.1 / 2 - (Real.sqrt 3 / 2) * p.2 ∈ Icc 0 (1 / 2)}
  have hE : MeasurableSet E := by
    refine (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_Icc.preimage ?_)
    exact (measurable_fst.neg.div_const _).sub (measurable_const.mul measurable_snd)
  have hpre : Complex.measurableEquivRealProd ⁻¹' E = rhombus := by
    ext z
    change (z.re ∈ Icc 0 (1 / 2) ∧ -z.re / 2 - (Real.sqrt 3 / 2) * z.im ∈ Icc 0 (1 / 2)) ↔ _
    simp only [rhombus, mem_ofPred_eq, projection_turn]
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage hE.nullMeasurableSet]
  let f : ℝ → ℝ := fun x => (-1 - x) / Real.sqrt 3
  let g : ℝ → ℝ := fun x => -x / Real.sqrt 3
  have hf : Continuous f := (continuous_const.sub continuous_id).div_const _
  have hg : Continuous g := continuous_id.neg.div_const _
  have hsection (x : ℝ) (hx : x ∈ Icc 0 (1 / 2)) : Prod.mk x ⁻¹' E = Icc (f x) (g x) := by
    ext y
    change (x ∈ Icc 0 (1 / 2) ∧ -x / 2 - (Real.sqrt 3 / 2) * y ∈ Icc 0 (1 / 2)) ↔
      f x ≤ y ∧ y ≤ g x
    simp only [hx, true_and, mem_Icc, f, g, div_le_iff₀ sqrt_three_pos,
      le_div_iff₀ sqrt_three_pos]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [volume_eq_ofReal_intervalIntegral_of_sections hE hf hg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun x hx => by rw [hsection x (Ioo_subset_Icc_self hx)]; exact Ioo_subset_Icc_self)
    (fun x hx => by rw [hsection x (Ioo_subset_Icc_self hx)])
    (fun x hx => eq_empty_iff_forall_notMem.mpr fun y hy => hx hy.1)]
  have hdiff (x : ℝ) : max (g x - f x) 0 = 1 / Real.sqrt 3 := by
    rw [show g x - f x = 1 / Real.sqrt 3 by dsimp [f, g]; rw [← sub_div]; congr 1; ring]
    exact max_eq_left (by positivity)
  simp only [hdiff, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  congr 1
  ring

end Helpers

/-- **Gerriets' upper bound for the convex worm cover constant.** Moser's convex worm cover
constant, the infimum of the areas of convex planar sets containing a rotated and translated copy
of every planar curve of length $1$, is at most $0.3214$.

Source: Optimization Problems, constant 13a, closed claim `upperBoundGerriets1972`. -/
theorem upperBoundGerriets1972_holds : upperBoundGerriets1972 := by
  refine convexUpperBound_of_cover (by norm_num)
    ⟨rhombus, ⟨rhombus_covers.nonempty, rhombus_convex, rhombus_covers⟩, ?_⟩
  rw [rhombus_volume]
  apply ENNReal.ofReal_le_ofReal
  have h : (5 : ℝ) / 3 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [div_le_iff₀ (by positivity)]
  linarith

end MoserConvexWormCoverConstant
