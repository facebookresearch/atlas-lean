/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kuperberg's variance conjecture for random inner products fails (AIM Mahler duality list, item 17)

Problems from the AIM workshop Mahler's conjecture and duality in convex geometry (notes by J. Kim,
2010), item 17 (G. Kuperberg): for random vectors `X` and `Y` distributed in a symmetric convex body
`K ⊆ ℝⁿ` and in its polar `K°`, is the variance of `⟨X, Y⟩` largest when `K` is an ellipsoid?
Klartag showed that it is not, in sufficiently high dimension.
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import MathlibExt.Analysis.InnerProductSpace.PolarSet
public import MathlibExt.Geometry.Convex.Covering

@[expose] public section

namespace MathlibExt.Geometry.KuperbergInnerProductVarianceAIMConvexGeometryProblem13Wanted

/-!
Source: Problems from the workshop Mahler's conjecture and duality in convex geometry, American
Institute of Mathematics, August 9-13, 2010, notes by J. Kim, item 17 (G. Kuperberg),
https://aimath.org/WWN/mahlerduality/mahlerduality.pdf. UnsolvedMath record UM-20001281
(`AIM-CONVEX_GEOMETRY-0013`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

For a convex body `K` with the origin in its interior, take independent uniform points `X` in `K`
and `Y` in its polar `K° = {y | ∀ x ∈ K, ⟪x, y⟫ ≤ 1}`. For an integrable function `f`,
`E f(X, Y) = (|K| |K°|)⁻¹ ∫_K ∫_{K°} f`. If `K = -K`, the inner product has mean zero, so its
variance equals its second moment `φ(K)`. For an invertible linear map `T`, the corresponding
map on the polar is the inverse transpose, preserving the pairing and the uniform laws under
transport. Thus `φ(TK) = φ(K)`, and every full-dimensional ellipsoid centred at the origin has
the value of the Euclidean unit ball, `n / (n + 2)²`. The conjecture compares `K` with this ball.
The item's weaker integral conjecture, which this refutation does not decide, is the
OpenConjectures entry AIMConvexGeometryProblem13.
-/

open MeasureTheory

/-- For any set `K`, put `K° = {y | ∀ x ∈ K, ⟪x, y⟫ ≤ 1}` and
`M f = (∫ x in K, ∫ y in K°, f x y) / (|K| |K°|)`. This definition gives
`M (fun x y ↦ ⟪x, y⟫²) - (M (fun x y ↦ ⟪x, y⟫))²`. Infinite volumes, division by zero and
integrals of non-integrable functions give zero under the conventions of this formula.

When `K` is a convex body with the origin in its interior, both bodies have positive finite
volume, and the formula is the variance of `⟪X, Y⟫` for independent uniform points `X` in `K`
and `Y` in `K°`. No uniform probability on an arbitrary set is assumed.

Source: [J. Kim, *Problems from the workshop Mahler's conjecture and duality in convex geometry*
(item 17, G. Kuperberg)][kim2010mahler] (not read; unverified). -/
noncomputable def innerProductVariance {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  let m := volume.real K * volume.real (MetaMathlibExt.polarSet K)
  (∫ x in K, ∫ y in MetaMathlibExt.polarSet K, inner ℝ x y ^ 2) / m -
    ((∫ x in K, ∫ y in MetaMathlibExt.polarSet K, inner ℝ x y) / m) ^ 2

/-- Kuperberg's conjecture: for every origin-symmetric convex body `K ⊆ ℝⁿ`, the inner product
variance is at most its value for the closed Euclidean unit ball. Every full-dimensional
ellipsoid centred at the origin gives the same value as that ball, `n / (n + 2)²`.

Source: [J. Kim, *Problems from the workshop Mahler's conjecture and duality in convex geometry*
(item 17, G. Kuperberg)][kim2010mahler] (not read; unverified). -/
def innerProductVarianceMaximalForEllipsoids : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), ConvexCovering.IsConvexBody K →
    (∀ x ∈ K, -x ∈ K) →
      innerProductVariance K ≤
        innerProductVariance (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)


open MetaMathlibExt Set
open scoped Pointwise

/-! ### The cut cube

The first coordinate has weight `n` in the cut. We estimate the thickness of the body and its
polar in this same direction, without computing either volume. -/

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

variable {n : ℕ}

private def cutCube (n : ℕ) : Set (Space n) :=
  {x | (∀ i, |x i| ≤ 1) ∧ (∑ i : Fin n, |x i.succ|) + n * |x 0| ≤ 15 / 16 * n}

private lemma boxBound {x : Space n} (hx : ∀ i, |x i| ≤ 4) :
    x ∈ Metric.closedBall (0 : Space n) (4 * (n + 1 : ℝ)) := by
  rw [EuclideanSpace.closedBall_zero_eq _ (by positivity)]
  change ∑ i, x i ^ 2 ≤ _
  refine (Finset.sum_le_card_nsmul _ _ ((4 : ℝ) ^ 2) fun i _ ↦
    sq_le_sq.mpr ((hx i).trans (le_abs_self _))).trans ?_
  simp; nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma cutCube_small {x : Space n} (hx : ‖x‖ ≤ 1 / 4) : x ∈ cutCube n := by
  have h (i : Fin (n + 1)) : |x i| ≤ 1 / 4 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
  refine ⟨fun i ↦ (h i).trans (by norm_num), ?_⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h (Fin.succ (n := n) i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith [mul_le_mul_of_nonneg_left (h 0) (Nat.cast_nonneg (α := ℝ) n)]

private lemma cutCube_body (n : ℕ) : ConvexCovering.IsConvexBody (cutCube n) := by
  refine ⟨?_, ?_, ⟨0, ?_⟩⟩
  · apply (isCompact_closedBall (0 : Space n) (4 * (n + 1 : ℝ))).of_isClosed_subset
    · unfold cutCube
      rw [ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
    · exact fun x hx ↦ boxBound fun i ↦ (hx.1 i).trans (by norm_num)
  · intro x hx y hy a b ha hb hab
    have coord (i : Fin (n + 1)) : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
      simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x i) (b * y i)
    refine ⟨fun i ↦ (coord i).trans ?_, ?_⟩
    · nlinarith [hx.1 i, hy.1 i]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ coord (Fin.succ (n := n) i))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
    linarith only [h, mul_le_mul_of_nonneg_left (coord 0) (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb,
      congrArg (fun t : ℝ ↦ t * (15 / 16 * n)) hab]
  · exact interior_maximal (t := Metric.ball (0 : Space n) (1 / 4))
      (fun x hx ↦ cutCube_small (mem_ball_zero_iff.mp hx).le) Metric.isOpen_ball
      (Metric.mem_ball_self (by norm_num))

private lemma cutCube_neg {x : Space n} (hx : x ∈ cutCube n) : -x ∈ cutCube n := by
  simpa [cutCube] using hx

private lemma polar_compact (n : ℕ) : IsCompact (polarSet (cutCube n)) := by
  apply (isCompact_closedBall (0 : Space n) (4 * (n + 1 : ℝ))).of_isClosed_subset
  · simp only [polarSet, ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const
  intro y hy
  apply boxBound
  intro i
  have h (a : ℝ) (ha : |a| ≤ 1 / 4) : a * y i ≤ 1 := by
    simpa [EuclideanSpace.inner_single_left] using hy (EuclideanSpace.single i a)
      (cutCube_small (by simpa [EuclideanSpace.single, PiLp.norm_single] using ha))
  rw [abs_le]
  constructor <;> linarith [h (1 / 4) (by norm_num), h (-1 / 4) (by norm_num)]

private lemma polar_volume_pos (n : ℕ) : 0 < volume.real (polarSet (cutCube n)) := by
  let r : ℝ := 4 * (n + 1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have h : Metric.ball (0 : Space n) r⁻¹ ⊆ polarSet (cutCube n) := by
    intro y hy x hx
    have h₁ : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp (boxBound fun i ↦
      (hx.1 i).trans (by norm_num))
    exact (real_inner_le_norm x y).trans ((mul_le_mul h₁ (mem_ball_zero_iff.mp hy).le
      (norm_nonneg y) hr.le).trans (mul_inv_cancel₀ hr.ne').le)
  exact ENNReal.toReal_pos (ne_of_gt ((Metric.measure_ball_pos volume _ (inv_pos.mpr hr)).trans_le
    (measure_mono h))) (polar_compact n).measure_lt_top.ne

/-! ### Estimates by translation

For a nonnegative cost function `f`, the volume on which the cost is large is controlled by
its integral. If at low cost we may translate away from the central slab, the second moment
cannot be too small. -/

private lemma mass_bound {S T : Set (Space n)} (hs : IsCompact S) (ht : MeasurableSet T)
    (hst : T ⊆ S) {f : Space n → ℝ} (hf : Continuous f) (hp : ∀ x ∈ S, 0 ≤ f x)
    {c : ℝ} (hc : ∀ x ∈ T, c ≤ f x) : c * volume.real T ≤ ∫ x in S, f x := by
  have hi := hf.continuousOn.integrableOn_compact (μ := volume) hs
  exact (setIntegral_ge_of_const_le_real ht (measure_ne_top_of_subset hst hs.measure_lt_top.ne)
    hc (hi.mono_set hst)).trans (setIntegral_mono_set hi
      ((ae_restrict_mem hs.measurableSet).mono fun x hx ↦ hp x hx)
      (Filter.Eventually.of_forall fun _ hx ↦ hst hx))

/-- In Euclidean space, if $U$ and $T$ have finite volume and $U$ together with two translates
of $T$ covers $S$, then the volume of $S$ is at most the volume of $U$ plus twice that of $T$. -/
private lemma volume_cover {S U T : Set (Space n)} (hu : volume U ≠ ⊤) (ht : volume T ≠ ⊤)
    (v w : Space n) (h : S ⊆ U ∪ ((fun x ↦ x + v) ⁻¹' T ∪ (fun x ↦ x + w) ⁻¹' T)) :
    volume.real S ≤ volume.real U + 2 * volume.real T := by
  have hm := (measure_mono (μ := volume) h).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))
  rw [measure_preimage_add_right, measure_preimage_add_right] at hm
  simpa only [measureReal_def, ENNReal.toReal_add hu (ENNReal.add_ne_top.mpr ⟨ht, ht⟩),
    ENNReal.toReal_add ht ht, two_mul] using ENNReal.toReal_mono (by finiteness) hm

/-- Let $S$ be compact in Euclidean space, $a,c>0$, and $f$ continuous, nonnegative on $S$,
with $\int_S f \le (1-p)c|S|$. If at each point of $S$ with $f\le c$ the first coordinate can
be replaced by any value in $[-4a,4a]$ without leaving $S$, then
$\int_S x_0^2\,dx \ge a^2 p |S|/2$. -/
private lemma shift_moment {S : Set (Space n)} (hs : IsCompact S)
    {a c p : ℝ} (ha : 0 < a) (hc : 0 < c) {f : Space n → ℝ} (hf : Continuous f)
    (hp : ∀ x ∈ S, 0 ≤ f x) (hcost : (∫ x in S, f x) ≤ (1 - p) * c * volume.real S)
    (hshift : ∀ x ∈ S, f x ≤ c → ∀ w : Space n, |w 0| ≤ 4 * a →
      (∀ i : Fin n, w i.succ = x i.succ) → w ∈ S) :
    a ^ 2 * p / 2 * volume.real S ≤ ∫ x in S, x 0 ^ 2 := by
  let T := S ∩ {x | a ≤ |x 0|}
  let U := S ∩ {x | c ≤ f x}
  let v : Space n := EuclideanSpace.single 0 (2 * a)
  have ht : MeasurableSet T := hs.measurableSet.inter (isClosed_le continuous_const
    (by fun_prop : Continuous (fun x : Space n ↦ |x 0|))).measurableSet
  have hu : MeasurableSet U :=
    hs.measurableSet.inter (isClosed_le continuous_const hf).measurableSet
  have hb := mass_bound hs hu inter_subset_left hf hp (c := c) fun _ hx ↦ hx.2
  have hU : volume.real U ≤ (1 - p) * volume.real S := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hb, hcost]
  have sub : S ⊆ U ∪ (T ∪ (fun x ↦ x + v) ⁻¹' T) := by
    intro x hx
    by_cases h : c ≤ f x
    · exact Or.inl ⟨hx, h⟩
    by_cases h' : a ≤ |x 0|
    · exact Or.inr (Or.inl ⟨hx, h'⟩)
    have hsmall := abs_lt.mp (lt_of_not_ge h')
    have hv : (x + v) 0 = x 0 + 2 * a := by simp [v, EuclideanSpace.single]
    refine Or.inr (Or.inr ⟨hshift x hx (le_of_not_ge h) (x + v) ?_
      (fun i ↦ by simp [v, EuclideanSpace.single]), ?_⟩)
    · rw [hv, abs_le]; constructor <;> linarith
    · exact le_trans (by linarith) (le_abs_self ((x + v) 0))
  have hcvr := volume_cover (S := S) (U := U) (T := T)
    (measure_ne_top_of_subset inter_subset_left hs.measure_lt_top.ne)
    (measure_ne_top_of_subset inter_subset_left hs.measure_lt_top.ne) 0 v (by simpa using sub)
  have hT : p * volume.real S ≤ 2 * volume.real T := by linarith only [hU, hcvr]
  have hq := mass_bound hs ht inter_subset_left (f := fun x ↦ x 0 ^ 2) (by fun_prop)
    (fun _ _ ↦ sq_nonneg _) (c := a ^ 2) fun x hx ↦ by
      simpa using pow_le_pow_left₀ ha.le (show a ≤ |x 0| from hx.2) 2
  linarith only [hq, mul_le_mul_of_nonneg_left hT (sq_nonneg a)]

/-! ### Thickness of the cut cube -/

private lemma cutCube_decrease {x y : Space n} (hx : x ∈ cutCube n)
    (h : ∀ i, |y i| ≤ |x i|) : y ∈ cutCube n := by
  refine ⟨fun i ↦ (h i).trans (hx.1 i), le_trans ?_ hx.2⟩
  exact add_le_add (Finset.sum_le_sum fun i _ ↦ h i.succ)
    (mul_le_mul_of_nonneg_left (h 0) (Nat.cast_nonneg _))

-- Three translates of the central half-slab cover the body.
private lemma coordinate_cost (i : Fin (n + 1)) :
    (∫ x in cutCube n, |x i|) ≤ 5 / 6 * volume.real (cutCube n) := by
  have hs := (cutCube_body n).1
  let T := cutCube n ∩ {x | |x i| ≤ 1 / 2}
  let A (r : ℝ) := (fun x ↦ x + EuclideanSpace.single i r) ⁻¹' T
  have hmove (x : Space n) (hx : x ∈ cutCube n) (r : ℝ) (h : 1 / 2 ≤ |x i|)
      (hr : |x i + r| ≤ 1 / 2) : x ∈ A r := by
    refine ⟨cutCube_decrease hx ?_, ?_⟩
    · intro j
      by_cases e : j = i
      · subst j; simpa [EuclideanSpace.single, PiLp.single_apply] using hr.trans h
      · simp [EuclideanSpace.single, e]
    · simpa [EuclideanSpace.single, PiLp.single_apply] using hr
  have sub : cutCube n ⊆ T ∪ (A (1 / 2) ∪ A (-1 / 2)) := by
    intro x hx
    by_cases h : |x i| ≤ 1 / 2
    · exact Or.inl ⟨hx, h⟩
    have hi := abs_le.mp (hx.1 i)
    rcases le_total (x i) 0 with hn | hn
    · exact Or.inr (Or.inl (hmove x hx _ (le_of_not_ge h) (abs_le.mpr ⟨by linarith, by linarith⟩)))
    · exact Or.inr (Or.inr (hmove x hx _ (le_of_not_ge h) (abs_le.mpr ⟨by linarith, by linarith⟩)))
  have ht : volume T ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hs.measure_lt_top.ne
  have h₃ := volume_cover ht ht (EuclideanSpace.single i (1 / 2))
    (EuclideanSpace.single i (-1 / 2)) sub
  have hct : Continuous (fun x : Space n ↦ |x i|) := by fun_prop
  have h₄ := mass_bound hs (T := T) (hs.measurableSet.inter
    (isClosed_le hct continuous_const).measurableSet) inter_subset_left
    (f := fun x ↦ 1 - |x i|) (by fun_prop) (fun x hx ↦ sub_nonneg.mpr (hx.1 i))
    (c := 1 / 2) fun x hx ↦ by linarith [show |x i| ≤ 1 / 2 from hx.2]
  rw [integral_sub (continuous_const.continuousOn.integrableOn_compact hs)
    (hct.continuousOn.integrableOn_compact hs),
    setIntegral_const, smul_eq_mul] at h₄
  linarith only [h₃, h₄]

private lemma cube_moment (hn : 0 < (n : ℝ)) :
    (1 / 64) ^ 2 * (1 / 21) / 2 * volume.real (cutCube n) ≤ ∫ x in cutCube n, x 0 ^ 2 := by
  have hs := (cutCube_body n).1
  apply shift_moment hs (a := 1 / 64) (p := 1 / 21) (c := 7 / 8 * n) (by norm_num)
    (by positivity) (f := fun x ↦ ∑ i : Fin n, |x i.succ|) (by fun_prop)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · rw [integral_finsetSum _ (fun (i : Fin n) _ ↦
      (show Continuous (fun x : Space n ↦ |x i.succ|) by fun_prop).continuousOn.integrableOn_compact
        hs)]
    refine (Finset.sum_le_sum fun i _ ↦ coordinate_cost i.succ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  intro x hx hcost w hw he
  refine ⟨Fin.cases (hw.trans (by norm_num)) (fun i ↦ by rw [he]; exact hx.1 _), ?_⟩
  simp only [he]
  linarith only [hcost, mul_le_mul_of_nonneg_left hw hn.le]

/-! ### Packing translates of slabs in a dilate of the polar -/

private noncomputable def width (n : ℕ) : ℝ := 1 / (8192 * n)

private lemma polar_dilate (hn : 1 ≤ (n : ℝ)) :
    volume.real ((1 + (n : ℝ)⁻¹) • polarSet (cutCube n)) ≤
      6 * volume.real (polarSet (cutCube n)) := by
  have h : 0 ≤ 1 + (n : ℝ)⁻¹ := by positivity
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume h,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h _), finrank_euclideanSpace_fin,
    pow_succ, measureReal_def]
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  have hi : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have he : (1 + (n : ℝ)⁻¹) ^ n ≤ 3 := Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le
  nlinarith

private lemma polar_slab (hn : 1 ≤ (n : ℝ)) (i : Fin (n + 1)) :
    volume.real (polarSet (cutCube n) ∩ {y | |y i| ≤ width n}) ≤
      6 / 256 * volume.real (polarSet (cutCube n)) := by
  let S := polarSet (cutCube n)
  let T := S ∩ {y | |y i| ≤ width n}
  let r : ℝ := 1 + (n : ℝ)⁻¹
  let d (k : Fin 256) := 3 * k.val * width n
  let A (k : Fin 256) := (fun y ↦ y + EuclideanSpace.single i (d k)) ⁻¹' T
  have hn' : 0 < (n : ℝ) := by linarith
  have hw : 0 < width n := by unfold width; positivity
  have hr : 0 < r := by unfold r; positivity
  have hT : MeasurableSet T := (polar_compact n).measurableSet.inter
    (isClosed_le (by fun_prop : Continuous (fun x : Space n ↦ |x i|))
      continuous_const).measurableSet
  have hd (j k : Fin 256) (hjk : j < k) : Disjoint (A j) (A k) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hz
    have hv (l : Fin 256) (h : y ∈ A l) : |y i + d l| ≤ width n := by
      simpa [EuclideanSpace.single, PiLp.single_apply] using
        (show |(y + EuclideanSpace.single i (d l)) i| ≤ width n from h.2)
    have hgap : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val + 1 ≤ k.val from hjk)
    have hy' := abs_le.mp (hv j hy)
    have hz' := abs_le.mp (hv k hz)
    unfold d at hy' hz'
    linarith [mul_le_mul_of_nonneg_right hgap hw.le]
  have sub : (⋃ k, A k) ⊆ r • S := by
    intro y hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩
    intro x hx
    have hy' : inner ℝ x (y + EuclideanSpace.single i (d k)) ≤ 1 := hk.1 x hx
    rw [inner_add_right, EuclideanSpace.inner_single_right] at hy'
    simp only [conj_trivial] at hy'
    have hk' : (k.val : ℝ) ≤ 256 := by exact_mod_cast k.isLt.le
    have hd₁ : 0 ≤ d k := by unfold d; positivity
    have hd₂ : d k ≤ (n : ℝ)⁻¹ := by
      unfold d width
      field_simp
      linarith
    rw [real_inner_smul_right, inv_mul_le_iff₀ hr, mul_one]
    unfold r
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hx.1 i)).1 hd₁]
  have hf : volume (r • S) ≠ ⊤ := ((polar_compact n).smul r).measure_lt_top.ne
  have h := (measureReal_mono sub hf).trans (polar_dilate hn)
  have hm (k : Fin 256) : MeasurableSet (A k) := hT.preimage (by fun_prop)
  have hv (k : Fin 256) : volume.real (A k) = volume.real T :=
    (measurePreserving_add_right _ _).measureReal_preimage hT.nullMeasurableSet
  rw [measureReal_iUnion_fintype (fun j k hjk ↦ (lt_or_gt_of_ne hjk).elim (hd j k)
    (fun hkj ↦ (hd k j hkj).symm)) hm (fun k ↦ measure_ne_top_of_subset
      ((subset_iUnion A k).trans sub) hf)] at h
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  change volume.real T ≤ _
  linarith only [h]

/-! ### Thickness of the polar

A small total shortfall from `width n` means the normal coordinates have enough weight to
absorb any small change of the first coordinate. -/

private lemma shortfall_integral (hn : 1 ≤ (n : ℝ)) (i : Fin (n + 1)) :
    (∫ y in polarSet (cutCube n), max 0 (width n - |y i|)) ≤
      6 / 256 * volume.real (polarSet (cutCube n)) * width n := by
  have hs := polar_compact n
  have hw : 0 ≤ width n := by unfold width; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (polar_slab hn i) hw)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs.measurableSet inter_subset_left,
    mul_comm]
  · refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono inter_subset_left) hs.measure_lt_top) fun y _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le hw (sub_le_self _ (abs_nonneg _))
  · exact fun y hy ↦ max_eq_left (sub_nonpos.mpr (le_of_not_ge fun h ↦ hy.2 ⟨hy.1, h⟩))

private lemma split_inner (x y : Space n) :
    inner ℝ x y = x 0 * y 0 + ∑ i : Fin n, x i.succ * y i.succ := by
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_succ]

private lemma polar_replace (hn : 0 < (n : ℝ)) {y w : Space n} (hy : y ∈ polarSet (cutCube n))
    (hcost : (∑ i : Fin n, max 0 (width n - |y i.succ|)) ≤ width n * n / 32)
    (hw : |w 0| ≤ 1 / 262144) (he : ∀ i : Fin n, w i.succ = y i.succ) :
    w ∈ polarSet (cutCube n) := by
  intro x hx
  let u (i : Fin n) := |x 0| * (1 - |x i.succ|)
  let z : Space n := WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i : Fin n ↦
    x i.succ + if 0 ≤ y i.succ then u i else -u i)
  have hz₀ : z 0 = 0 := by simp [z]
  have hzi (i : Fin n) : z i.succ = x i.succ + if 0 ≤ y i.succ then u i else -u i := by
    simp [z]
  have hu (i : Fin n) : 0 ≤ u i := mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hx.1 _))
  have hzu (i : Fin n) : |z i.succ| ≤ |x i.succ| + u i := by
    rw [hzi]
    apply (abs_add_le _ _).trans
    split <;> simp [abs_of_nonneg (hu i)]
  have hz : z ∈ cutCube n := by
    constructor
    · intro i
      refine Fin.cases (by simp [hz₀]) (fun j ↦ (hzu j).trans ?_) i
      unfold u
      nlinarith [hx.1 0, hx.1 j.succ]
    · rw [hz₀, abs_zero, mul_zero, add_zero]
      have hle (i : Fin n) : u i ≤ |x 0| :=
        mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (abs_nonneg _))
      refine le_trans ?_ hx.2
      simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ)
        (fun i _ ↦ (hzu i).trans (add_le_add le_rfl (hle i)))
  have hgain (i : Fin n) :
      x i.succ * y i.succ + |x 0| * (width n - width n * |x i.succ| -
        max 0 (width n - |y i.succ|)) ≤ z i.succ * y i.succ := by
    have hsign : (if 0 ≤ y i.succ then y i.succ else -y i.succ) = |y i.succ| := by
      rw [abs_eq_max_neg, max_comm, max_def]; simp only [neg_le_self_iff]
    rw [hzi, add_mul, ite_mul, neg_mul, ← mul_neg, ← mul_ite, hsign]
    apply add_le_add le_rfl
    unfold u
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := le_max_right (0 : ℝ) (width n - |y i.succ|)
    have h' := le_max_left (0 : ℝ) (width n - |y i.succ|)
    nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hx.1 i.succ)),
      mul_nonneg (abs_nonneg (x i.succ)) h']
  have hg := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hgain i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hg
  have hwidth : width n * n = 1 / 8192 := by unfold width; field_simp
  have htail : (∑ i : Fin n, |x i.succ|) ≤ 15 / 16 * n :=
    (le_add_of_nonneg_right (mul_nonneg hn.le (abs_nonneg _))).trans hx.2
  have hbudget : (1 : ℝ) / 262144 ≤ n * width n - width n * (∑ i : Fin n, |x i.succ|) -
      (∑ i : Fin n, max 0 (width n - |y i.succ|)) := by
    linarith only [hwidth, hcost, mul_le_mul_of_nonneg_left htail
      (show 0 ≤ width n by unfold width; positivity)]
  have hz' := hy z hz
  rw [split_inner, hz₀, zero_mul, zero_add] at hz'
  rw [split_inner]
  simp only [he]
  have hfirst := le_abs_self (x 0 * w 0)
  rw [abs_mul] at hfirst
  have hfirst := hfirst.trans (mul_le_mul_of_nonneg_left (hw.trans hbudget) (abs_nonneg _))
  linarith only [hz', hg, hfirst]

private lemma polar_moment (hn : 1 ≤ (n : ℝ)) :
    (1 / 1048576) ^ 2 * (1 / 4) / 2 * volume.real (polarSet (cutCube n)) ≤
      ∫ y in polarSet (cutCube n), y 0 ^ 2 := by
  have hn' : 0 < (n : ℝ) := by linarith
  have hw : 0 < width n := by unfold width; positivity
  apply shift_moment (polar_compact n) (a := 1 / 1048576) (p := 1 / 4) (c := width n * n / 32)
    (by norm_num) (by positivity) (f := fun y ↦ ∑ i : Fin n, max 0 (width n - |y i.succ|))
    (by fun_prop) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  · rw [integral_finsetSum _ (fun (i : Fin n) _ ↦ (show Continuous
      (fun y : Space n ↦ max 0 (width n - |y i.succ|)) by
        fun_prop).continuousOn.integrableOn_compact
        (polar_compact n))]
    refine (Finset.sum_le_sum fun i _ ↦ shortfall_integral hn i.succ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  intro y hy hcost w hw he
  exact polar_replace hn' hy hcost (hw.trans (by norm_num)) he

/-! ### Comparing second moments by reflection -/

private lemma iso_integral {S : Set (Space n)} (e : Space n ≃ₗᵢ[ℝ] Space n)
    (he : ∀ x, e x ∈ S ↔ x ∈ S) (f : Space n → ℝ) :
    (∫ x in S, f (e x)) = ∫ x in S, f x := by
  have h := e.measurePreserving.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding f S
  rwa [show e ⁻¹' S = S from Set.ext he] at h

private lemma moment_integrable {K D : Set (Space n)} (hk : IsCompact K) (hd : IsCompact D) :
    IntegrableOn (fun x ↦ ∫ y in D, inner ℝ x y ^ 2) K volume := by
  have h : Integrable (fun z : Space n × Space n ↦ inner ℝ z.1 z.2 ^ 2)
      ((volume.restrict K).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict]
    exact (show Continuous (fun z : Space n × Space n ↦ inner ℝ z.1 z.2 ^ 2) by
      fun_prop).continuousOn.integrableOn_compact (hk.prod hd)
  exact h.integral_prod_left

private lemma cutCube_mean (n : ℕ) :
    (∫ x in cutCube n, ∫ y in polarSet (cutCube n), inner ℝ x y) = 0 := by
  have hn (x : Space n) : -x ∈ cutCube n ↔ x ∈ cutCube n :=
    ⟨fun hx ↦ by simpa using cutCube_neg hx, cutCube_neg⟩
  have h := iso_integral (S := cutCube n) (LinearIsometryEquiv.neg ℝ) hn
    (fun x ↦ ∫ y in polarSet (cutCube n), inner ℝ x y)
  simp only [LinearIsometryEquiv.coe_neg, inner_neg_left, integral_neg] at h
  linarith

private lemma reflection_bound (x : Space n) :
    x 0 ^ 2 * (∫ y in polarSet (cutCube n), y 0 ^ 2) ≤
      ∫ y in polarSet (cutCube n), inner ℝ x y ^ 2 := by
  let D := polarSet (cutCube n)
  let e : Space n := EuclideanSpace.single 0 1
  let R := (Submodule.span ℝ {e}).reflection
  have hr (y : Space n) : R y = 2 • (y 0 • e) - y := by
    unfold R
    rw [Submodule.reflection_singleton_apply]
    simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.norm_single]
  have hK (y : Space n) (hy : y ∈ cutCube n) : R y ∈ cutCube n := by
    apply cutCube_decrease hy
    intro i
    rw [hr, two_smul]
    by_cases hi : i = 0
    · subst i; simp [e, EuclideanSpace.single]
    · simp [e, EuclideanSpace.single, hi]
  have hD (y : Space n) (hy : y ∈ D) : R y ∈ D := by
    intro z hz
    rw [← R.inner_map_map z (R y)]
    exact (show R (R y) = y from Submodule.reflection_reflection _ _).symm ▸ hy (R z) (hK z hz)
  have hR (y : Space n) : R y ∈ D ↔ y ∈ D := by
    refine ⟨fun h ↦ ?_, hD y⟩
    simpa [R] using hD (R y) h
  have hd : IsCompact D := polar_compact n
  let f (y : Space n) := inner ℝ x y ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have h := iso_integral R hR f
  have hle : (∫ y in D, 2 * (x 0 ^ 2 * y 0 ^ 2)) ≤ ∫ y in D, f (R y) + f y := by
    refine integral_mono ((show Continuous (fun y : Space n ↦ 2 * (x 0 ^ 2 * y 0 ^ 2)) by
      fun_prop).continuousOn.integrableOn_compact hd)
        (((hf.comp R.continuous).add hf).continuousOn.integrableOn_compact hd) ?_
    intro y
    change 2 * (x 0 ^ 2 * y 0 ^ 2) ≤ inner ℝ x (R y) ^ 2 + inner ℝ x y ^ 2
    rw [hr, two_smul, inner_sub_right, inner_add_right, real_inner_smul_right,
      show inner ℝ x e = x 0 by simp [e, EuclideanSpace.inner_single_right]]
    nlinarith only [sq_nonneg (inner ℝ x y - x 0 * y 0)]
  have hfr : Continuous (fun y ↦ f (R y)) := hf.comp R.continuous
  rw [integral_const_mul, integral_const_mul, integral_add
    (hfr.continuousOn.integrableOn_compact hd) (hf.continuousOn.integrableOn_compact hd), h] at hle
  change x 0 ^ 2 * (∫ y in D, y 0 ^ 2) ≤ ∫ y in D, f y
  linarith only [hle]

private lemma cutCube_lower (hn : 1 ≤ (n : ℝ)) :
    ((1 / 64) ^ 2 * (1 / 21) / 2) * ((1 / 1048576) ^ 2 * (1 / 4) / 2) ≤
      innerProductVariance (cutCube n) := by
  have hk := (cutCube_body n).1
  have hd := polar_compact n
  have hpos : 0 < volume.real (cutCube n) := ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume (cutCube_body n).2.2).ne' hk.measure_lt_top.ne
  have hdpos := polar_volume_pos n
  simp only [innerProductVariance, cutCube_mean, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero]
  rw [le_div_iff₀ (mul_pos hpos hdpos), mul_mul_mul_comm]
  refine (mul_le_mul (cube_moment (by linarith : 0 < (n : ℝ))) (polar_moment hn)
    (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)).trans ?_
  rw [← integral_mul_const]
  exact integral_mono ((show Continuous (fun x : Space n ↦ x 0 ^ 2 *
      (∫ y in polarSet (cutCube n), y 0 ^ 2)) by fun_prop).continuousOn.integrableOn_compact hk)
    (moment_integrable hk hd) reflection_bound

private lemma ball_section {x : Space n} (hx : x ∈ Metric.closedBall (0 : Space n) 1) :
    (∫ y in Metric.closedBall (0 : Space n) 1, inner ℝ x y ^ 2) ≤
      volume.real (Metric.closedBall (0 : Space n) 1) / (n + 1 : ℝ) := by
  let B := Metric.closedBall (0 : Space n) 1
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hb : IsCompact B := isCompact_closedBall _ _
  have rot (i : Fin (n + 1)) :
      (∫ y in B, inner ℝ (‖x‖ • b i) y ^ 2) = ∫ y in B, inner ℝ x y ^ 2 := by
    let R := (Submodule.span ℝ {x - ‖x‖ • b i})ᗮ.reflection
    have hR : R x = ‖x‖ • b i := Submodule.reflection_sub (by simp [norm_smul])
    have he (y : Space n) : R y ∈ B ↔ y ∈ B := by simp [B]
    have h := iso_integral R he (fun y ↦ inner ℝ (‖x‖ • b i) y ^ 2)
    simpa only [← hR, R.inner_map_map] using h.symm
  have hi (i : Fin (n + 1)) : Continuous (fun y ↦ inner ℝ (‖x‖ • b i) y ^ 2) := by fun_prop
  have h : (∫ y in B, ∑ i, inner ℝ (‖x‖ • b i) y ^ 2) ≤ ∫ _y in B, (1 : ℝ) := by
    refine setIntegral_mono_on
      ((continuous_finsetSum _ fun i _ ↦ hi i).continuousOn.integrableOn_compact hb)
      (continuous_const.continuousOn.integrableOn_compact hb) hb.measurableSet ?_
    intro y hy
    simp only [real_inner_smul_left, mul_pow, ← Finset.mul_sum, b.sum_sq_inner_right]
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) ((mul_le_of_le_one_right (norm_nonneg x)
      (mem_closedBall_zero_iff.mp hy)).trans (mem_closedBall_zero_iff.mp hx))
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).continuousOn.integrableOn_compact hb),
    setIntegral_const] at h
  simp only [rot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, smul_eq_mul, mul_one] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

private lemma ball_upper (n : ℕ) :
    innerProductVariance (Metric.closedBall (0 : Space n) 1) ≤ 1 / (n + 1 : ℝ) := by
  let B := Metric.closedBall (0 : Space n) 1
  have hb : IsCompact B := isCompact_closedBall _ _
  have hv : 0 < volume.real B := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume _ (by norm_num : (0 : ℝ) < 1)).ne' hb.measure_lt_top.ne
  have h : (∫ x in B, ∫ y in B, inner ℝ x y ^ 2) ≤ ∫ _x in B, volume.real B / (n + 1 : ℝ) :=
    setIntegral_mono_on (moment_integrable hb hb)
      (continuous_const.continuousOn.integrableOn_compact hb)
      hb.measurableSet fun _ hx ↦ ball_section hx
  rw [setIntegral_const, smul_eq_mul] at h
  simp only [innerProductVariance, polarSet_closedUnitBall]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  rw [div_le_iff₀ (mul_pos hv hv)]
  exact h.trans_eq (by ring)

/--
**Refutation of Kuperberg's conjecture.** In some dimension there is an origin-symmetric convex
body for which the variance of the inner product of independent uniform points of the body and
its polar exceeds the corresponding variance for the closed Euclidean unit ball.

Source: [J. Kim, *Problems from the workshop Mahler's conjecture and duality in convex geometry*
(item 17, G. Kuperberg)][kim2010mahler] (not read; unverified); [B. Klartag, *Isotropic constants
and Mahler volumes* (§1, equation (8) and Proposition 1.5; §5)][klartag2018isotropic]
(not read; unverified). The proof below uses a direct packing argument.
-/
theorem innerProductVarianceMaximalForEllipsoids_refuted :
    ¬ innerProductVarianceMaximalForEllipsoids := by
  let c : ℝ := ((1 / 64) ^ 2 * (1 / 21) / 2) * ((1 / 1048576) ^ 2 * (1 / 4) / 2)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / c + 1)
  have hn' : 1 ≤ (n : ℝ) := by linarith [one_div_pos.mpr hc]
  have hlt : 1 / (n + 1 : ℝ) < c := by
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ hc).mp (by linarith)
  intro h
  exact (not_lt_of_ge ((cutCube_lower hn').trans ((h (n + 1) (cutCube n) (cutCube_body n)
    (fun _ hx ↦ cutCube_neg hx)).trans (ball_upper n)))) hlt

end MathlibExt.Geometry.KuperbergInnerProductVarianceAIMConvexGeometryProblem13Wanted
