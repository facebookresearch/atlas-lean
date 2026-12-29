/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Measure

/-!
# Overlap of a coordinate box with its translates

The integral of a rectangle indicator is the volume of its intersection with the domain box.
For a translate of the same box this separates into triangular factors. Their slopes measure
the loss of overlap under a small displacement. The positive-overlap displacements determine
all side lengths, but cannot detect the location of the box.
-/

public section

open Set Filter MeasureTheory BoxIntegral
open scoped Topology

namespace BoxTranslationOverlap

variable {ι : Type*} [Fintype ι]

/-- **Tagged Riemann integral of a closed rectangle indicator on a box.**
Let $I$ be an integration box with positive side lengths, and let $R=\prod_i[a_i,b_i]$ be
an axis-aligned closed rectangle in finite real coordinate space. The tagged Riemann integral
of $1_R$ on $I$ is the volume of $\bar I\cap R$, the product of the nonnegative parts of its
overlap widths. A zero-width side or a disjoint coordinate interval contributes zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.1, Exercise
10.1.10, p. 101, in the tagged-box formulation with positive side lengths for $I$. -/
theorem indicator_integral (I : Box ι) (a b : ι → ℝ) :
    HasIntegral I IntegrationParams.Riemann ((Icc a b).indicator fun _ => (1 : ℝ))
      BoxAdditiveMap.volume (∏ i, max (min (I.upper i) (b i) - max (I.lower i) (a i)) 0) := by
  classical
  let R := Icc a b
  have hR : IsClosed R := isClosed_Icc
  have hm : volume (frontier R) = 0 := (convex_Icc a b).addHaar_frontier volume
  have hc : ∀ᵐ x ∂volume, ContinuousAt (R.indicator fun _ => (1 : ℝ)) x := by
    filter_upwards [compl_mem_ae_iff.mpr hm] with x hx
    by_cases h : x ∈ R
    · have hn := mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier h).mpr hx)
      apply (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hn] with y hy using indicator_of_mem hy _
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hR.isOpen_compl.mem_nhds h] with y hy using indicator_of_notMem hy _
  have h := AEContinuous.hasBoxIntegral (I := I) volume (f := R.indicator fun _ => (1 : ℝ))
    (show ∃ C : ℝ, ∀ x ∈ Box.Icc I, ‖R.indicator (fun _ => (1 : ℝ)) x‖ ≤ C from
      ⟨1, fun x _ => by by_cases hx : x ∈ R <;> simp [hx]⟩) hc IntegrationParams.Riemann
  rw [setIntegral_congr_set I.coe_ae_eq_Icc, setIntegral_indicator hR.measurableSet,
    setIntegral_const, smul_eq_mul, mul_one, Box.Icc_def, Icc_inter_Icc, measureReal_def,
    Real.volume_Icc_pi, ENNReal.toReal_prod] at h
  simpa only [R, BoxAdditiveMap.volume, ENNReal.toReal_ofReal', Pi.inf_apply, Pi.sup_apply] using h

/-- **Translation overlap is a product of clipped side lengths.**
For a box $R=\prod_i[l_i,u_i]$ in finite real coordinate space and any vector $h$, the real
Lebesgue volume of $R\cap(R+h)$ is $\prod_i\max(u_i-l_i-|h_i|,0)$.

Source: proved here. -/
theorem overlap_product (l u h : ι → ℝ) :
    volume.real (Icc l u ∩ Icc (l + h) (u + h)) = ∏ i, max (u i - l i - |h i|) 0 := by
  rw [Icc_inter_Icc, measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_ofReal']; congr 1
  change min (u i) (u i + h i) - max (l i) (l i + h i) = _
  rcases le_total 0 (h i) with hn | hn
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg hn]; ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos hn]; ring

/-- **Right derivative of a box's overlap in any translation direction.**
Suppose each side of $R=\prod_i[l_i,u_i]$ has positive width $w_i=u_i-l_i$. For any direction
$v$, the right derivative at zero of $t\mapsto\operatorname{vol}(R\cap(R+tv))$ equals
$-\sum_i |v_i|\prod_{j\ne i}w_j$.

Source: proved here. -/
theorem right_slope [DecidableEq ι] {l u : ι → ℝ} (hw : ∀ i, l i < u i) (v : ι → ℝ) :
    HasDerivWithinAt (fun t : ℝ => volume.real (Icc l u ∩ Icc (l + t • v) (u + t • v)))
      (-(∑ i, |v i| * ∏ j ∈ Finset.univ.erase i, (u j - l j))) (Ici 0) 0 := by
  let w (i : ι) := u i - l i
  let f (i : ι) (t : ℝ) := w i - t * |v i|
  have hpos (i : ι) : 0 < f i 0 := by simpa [f, w] using hw i
  have hf (i : ι) : HasDerivWithinAt (f i) (-|v i|) (Ici 0) 0 := by
    simpa [f] using ((hasDerivAt_id' (0 : ℝ)).mul_const |v i|).const_sub (w i) |>.hasDerivWithinAt
  have ht : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, ∀ i, 0 < f i t := eventually_all.mpr fun i =>
    (hf i).continuousWithinAt.eventually (Ioi_mem_nhds (hpos i))
  have h := HasDerivWithinAt.fun_finsetProd (u := Finset.univ) (fun i _ => hf i)
  have he : (fun t : ℝ => volume.real (Icc l u ∩ Icc (l + t • v) (u + t • v)))
      =ᶠ[𝓝[Ici 0] 0] fun t => ∏ i, f i t := by
    filter_upwards [ht, self_mem_nhdsWithin] with t hp ht0
    rw [overlap_product]; refine Finset.prod_congr rfl fun i _ => ?_
    change max (w i - |t * v i|) 0 = f i t
    rw [abs_mul, abs_of_nonneg ht0, max_eq_left (hp i).le]
  have hzero : volume.real (Icc l u ∩ Icc (l + (0 : ℝ) • v) (u + (0 : ℝ) • v)) =
      ∏ i, f i 0 := by
    rw [overlap_product]; simp [f, w, (sub_pos.mpr (hw _)).le]
  simpa [f, w, Finset.sum_neg_distrib, mul_comm] using h.congr_of_eventuallyEq he hzero

/-- **Equal translation-overlap profiles characterize translates of nondegenerate boxes.**
Two axis-aligned boxes in the same finite real coordinate space with all side lengths positive
have the same overlap volume for every displacement if and only if their corresponding side
lengths agree.

Source: proved here. -/
theorem widths_iff {l u a b : ι → ℝ} (hw : ∀ i, l i < u i)
    (hv : ∀ i, a i < b i) :
    (∀ h, volume.real (Icc l u ∩ Icc (l + h) (u + h)) =
      volume.real (Icc a b ∩ Icc (a + h) (b + h))) ↔ u - l = b - a := by
  classical
  have pos (p q : ι → ℝ) (hp : ∀ j, p j < q j) (i : ι) (r : ℝ) (hr : 0 ≤ r) :
      0 < volume.real (Icc p q ∩ Icc (p + Pi.single i r) (q + Pi.single i r)) ↔ r < q i - p i := by
    rw [overlap_product]
    constructor
    · intro h
      have hn := Finset.prod_ne_zero_iff.mp h.ne' i (Finset.mem_univ i)
      have hh := lt_of_le_of_ne (le_max_right _ _) hn.symm
      simpa [abs_of_nonneg hr] using hh
    · intro h; apply Finset.prod_pos; intro j _; by_cases hj : j = i
      · subst j; simpa [abs_of_nonneg hr] using h
      · simp [Pi.single_eq_of_ne hj, hp j]
  constructor
  · intro he; funext i
    change u i - l i = b i - a i
    rcases lt_trichotomy (u i - l i) (b i - a i) with h | h | h
    · have hh := (pos a b hv i _ (sub_pos.mpr (hw i)).le).mpr h
      rw [← he] at hh
      exact ((pos l u hw i _ (sub_pos.mpr (hw i)).le).mp hh).false.elim
    · exact h
    · have hh := (pos l u hw i _ (sub_pos.mpr (hv i)).le).mpr h
      rw [he] at hh
      exact ((pos a b hv i _ (sub_pos.mpr (hv i)).le).mp hh).false.elim
  · intro h v; rw [overlap_product, overlap_product]
    exact Finset.prod_congr rfl fun i _ => congrArg (fun t : ℝ => max (t - |v i|) 0) (congrFun h i)

end BoxTranslationOverlap
