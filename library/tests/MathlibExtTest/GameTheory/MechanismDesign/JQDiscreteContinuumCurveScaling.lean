/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.CurveScaling
import MathlibExt.GameTheory.MechanismDesign.RevenueCurveVirtualCutoff
import Mathlib.Tactic.NormNum

/-! # Removing units on actual curves

* **Positive scaling** with `r(q) = 1 + q` (virtual value `1` with probability `1`, endpoint mass
  `r(0) = 1`) and `A = 2`:
  * price: `C(r, 2) = 2` and `C(r/2, 1) = 1`;
  * objective: `V(r) = 1 + 1 = 2` and `V(r/2) = 1`; endpoint `(r/2)(0) = 1/2`;
  * `C(r, p) ≤ 2` at every `p ≥ 0`, so any normalized bound `c*` gives `V(r) ≤ 2 c*`; with
    `V(r) = 2` this forces `c* ≥ 1`.
* **`A = 0`**: the zero curve has `C ≤ 0` at every `p ≥ 0`; the transfer gives `V ≤ 0`, and indeed
  `V = 0`.
* **`A < 0`** is impossible: `C(r, 0) = 0`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuumCurveScaling

open Set Filter Topology MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

/-- The right slope of a function that is affine on `[w, b]`. -/
private theorem rightSlope_affine {f : ℝ → ℝ} {w b α β : ℝ} (hwb : w < b)
    (h : ∀ q ∈ Icc w b, f q = α * q + β) : rightSlope f w = α := by
  have hev : f =ᶠ[𝓝[Ioi w] w] fun q => α * q + β := by
    filter_upwards [Ioo_mem_nhdsGT hwb] with q hq using h q ⟨hq.1.le, hq.2.le⟩
  rw [rightSlope, hev.derivWithin_eq (h w ⟨le_rfl, hwb.le⟩)]
  have hd : HasDerivAt (fun q => α * q + β) α w := by
    simpa using ((hasDerivAt_id w).const_mul α).add_const β
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi w)

/-! ### The curve `r(q) = 1 + q` -/

private noncomputable def r (q : ℝ) : ℝ := 1 + q

private theorem concave_r : ConcaveOn ℝ (Icc 0 1) r :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => by
    simp only [r, smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; apply le_of_eq; ring⟩

private theorem cont_r : ContinuousOn r (Icc 0 1) := by
  unfold r; fun_prop

private theorem valid_r : ValidCurve r :=
  ⟨concave_r, cont_r, by norm_num [r], by norm_num [r]⟩

private theorem rs_r {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) : rightSlope r w = 1 :=
  rightSlope_affine (β := 1) hw.2 fun q _ => by simp only [r]; ring

private theorem one_sub_vcdf {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f) (x : ℝ) :
    1 - virtualCDF f x = virtualQuantile f x := by
  change 1 - (virtualLaw f).real (Iio x) = _
  rw [virtualLaw_real_Iio hf x]
  ring

private theorem le_vq_of_forall {f : ℝ → ℝ} {a y : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (h : ∀ w ∈ Ioo 0 a, y ≤ rightSlope f w) : a ≤ virtualQuantile f y := by
  by_contra hlt
  push Not at hlt
  have hm0 := le_max_right (virtualQuantile f y) 0
  have hm1 := le_max_left (virtualQuantile f y) 0
  have hmax : max (virtualQuantile f y) 0 < a := max_lt hlt ha0
  have hw : (max (virtualQuantile f y) 0 + a) / 2 ∈ Ioo 0 a := ⟨by linarith, by linarith⟩
  have hwle : (max (virtualQuantile f y) 0 + a) / 2 ≤ virtualQuantile f y :=
    le_csSup (bddAbove_insert_virtualSet (r := f) y)
      (mem_insert_of_mem _ ⟨⟨hw.1, by linarith [hw.2]⟩, h _ hw⟩)
  linarith [hwle, hm1, hmax]

private theorem vq_low {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : virtualQuantile r x = 1 :=
  le_antisymm (virtualQuantile_le_one x)
    (le_vq_of_forall one_pos le_rfl fun w hw => by rw [rs_r hw]; exact hx.2)

private theorem vq_high {x : ℝ} (hx : 1 < x) : virtualQuantile r x = 0 :=
  virtualQuantile_eq_zero (γ := 1) (fun _ hu => (rs_r hu).le) hx

private theorem sell_r2 : sellQuantile r 2 = 1 :=
  le_antisymm (sellQuantile_mem cont_r (by norm_num [r]) 2).1.2
    (le_csSup (bddAbove_sellSet 2) ⟨⟨zero_le_one, le_rfl⟩, by norm_num [r]⟩)

private theorem C_r2 : barePrice {0} (fun _ => r) 2 = 2 := by
  unfold barePrice
  simp only [Finset.prod_singleton]
  rw [sell_r2]
  norm_num

private theorem C_r_le : ∀ p : ℝ, 0 ≤ p → barePrice {0} (fun _ => r) p ≤ 2 := by
  intro p _
  unfold barePrice
  simp only [Finset.prod_singleton]
  have hmem := sellQuantile_mem cont_r (by norm_num [r] : (0 : ℝ) ≤ r 0) p
  have h1 : p * sellQuantile r p ≤ r (sellQuantile r p) := hmem.2
  have h2 := hmem.1.2
  simp only [r] at h1
  linarith

private theorem V_r : baseObjective {0} (fun _ => r) = 2 := by
  unfold baseObjective
  simp only [Finset.sum_singleton, Finset.prod_singleton, one_sub_vcdf concave_r]
  have h1 : EqOn (virtualQuantile r) (fun _ => (1 : ℝ)) (Ioc 0 1) := fun x hx => vq_low hx
  have h2 : EqOn (virtualQuantile r) (fun _ => (0 : ℝ)) (Ioi 1) := fun x hx => vq_high hx
  have hi1 : IntegrableOn (virtualQuantile r) (Ioc 0 1) :=
    (integrableOn_const (by simp [Real.volume_Ioc]) (by simp)).congr_fun h1.symm measurableSet_Ioc
  have hi2 : IntegrableOn (virtualQuantile r) (Ioi 1) :=
    integrableOn_zero.congr_fun h2.symm measurableSet_Ioi
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.2 fun x hx hx' => (not_lt.2 (mem_Ioc.1 hx).2) hx'
  have hI : ∫ x in Ioi (0 : ℝ), virtualQuantile r x = 1 := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
      setIntegral_union hdisj measurableSet_Ioi hi1 hi2, setIntegral_congr_fun measurableSet_Ioc h1,
      setIntegral_congr_fun measurableSet_Ioi h2]
    simp
  rw [hI]
  norm_num [r]

/-- **Price scaling**: `C(r/2, 1) = C(r, 2)/2 = 1`. -/
example : barePrice {0} (fun _ => scaleCurve 2 r) 1 = 1 := by
  have h := barePrice_scale ({0} : Finset ℕ) (fun _ => r) two_pos 1
  rw [mul_one, C_r2] at h
  exact h.trans (by norm_num)

/-- **Objective scaling**: `V(r/2) = V(r)/2 = 1`. -/
example : baseObjective {0} (fun _ => scaleCurve 2 r) = 1 := by
  have h := baseObjective_scale ({0} : Finset ℕ) (rr := fun _ => r) two_pos
    (fun _ _ => concave_r)
  rw [V_r] at h
  exact h.trans (by norm_num)

/-- **Endpoint** of the scaled curve. -/
example : scaleCurve 2 r 0 = 1 / 2 := by norm_num [scaleCurve, r]

/-- **Transfer with `A = 2`**: any normalized bound `c*` must be at least `1`. -/
example (cStar : ℝ)
    (hnorm : ∀ ss : ℕ → ℝ → ℝ, (∀ i ∈ ({0} : Finset ℕ), ValidCurve (ss i)) →
      (∀ p, 1 < p → barePrice {0} ss p ≤ 1) → baseObjective {0} ss ≤ cStar) :
    1 ≤ cStar := by
  have h := objective_le_of_normalized ({0} : Finset ℕ) hnorm (fun _ _ => valid_r) C_r_le
  rw [V_r] at h
  linarith

/-! ### `A = 0` and `A < 0` -/

private noncomputable def z (_ : ℝ) : ℝ := 0

private theorem valid_z : ValidCurve z :=
  ⟨⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ _ => by simp [z]⟩, continuousOn_const,
    le_refl (0 : ℝ), le_refl (0 : ℝ)⟩

private theorem sell_z {p : ℝ} (hp : 0 < p) : sellQuantile z p = 0 :=
  le_antisymm (Real.sSup_le (fun q hq => by
      have h : p * q ≤ z q := hq.2
      simp only [z] at h
      nlinarith [hq.1.1]) le_rfl)
    (sellQuantile_mem continuousOn_const (le_refl (0 : ℝ)) p).1.1

private theorem C_z : ∀ p : ℝ, 0 ≤ p → barePrice {0} (fun _ => z) p ≤ 0 := by
  intro p hp
  unfold barePrice
  simp only [Finset.prod_singleton]
  rcases eq_or_lt_of_le hp with h | h
  · simp [← h]
  · rw [sell_z h]
    norm_num

private theorem V_z : baseObjective {0} (fun _ => z) = 0 := by
  unfold baseObjective
  simp only [Finset.sum_singleton, Finset.prod_singleton, one_sub_vcdf valid_z.1]
  have h0 : EqOn (virtualQuantile z) (fun _ => (0 : ℝ)) (Ioi 0) := fun x hx =>
    virtualQuantile_eq_zero (γ := 0) (fun u _ => by
      have hd : derivWithin (fun _ : ℝ => (0 : ℝ)) (Ioi u) u = 0 := by simp
      unfold rightSlope; exact hd.le) hx
  rw [setIntegral_congr_fun measurableSet_Ioi h0]
  simp [z]

/-- **`A = 0` control**: the transfer gives `V ≤ 0`, matching `V = 0`. -/
example (cStar : ℝ)
    (hnorm : ∀ ss : ℕ → ℝ → ℝ, (∀ i ∈ ({0} : Finset ℕ), ValidCurve (ss i)) →
      (∀ p, 1 < p → barePrice {0} ss p ≤ 1) → baseObjective {0} ss ≤ cStar) :
    baseObjective {0} (fun _ => z) ≤ 0 ∧ baseObjective {0} (fun _ => z) = 0 := by
  have h := objective_le_of_normalized ({0} : Finset ℕ) hnorm (fun _ _ => valid_z) C_z
  rw [zero_mul] at h
  exact ⟨h, V_z⟩

/-- **`A < 0` is impossible**. -/
example : ¬ ∀ p : ℝ, 0 ≤ p → barePrice {0} (fun _ => r) p ≤ -1 := fun h => by
  have := nonneg_of_barePrice_le ({0} : Finset ℕ) (fun _ => r) h
  norm_num at this

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuumCurveScaling

#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.gamma_le
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.lemma13_of_dilation
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.objective_le_of_normalized
