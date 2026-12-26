/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Fefferman’s ball multiplier theorem

At the endpoint, Fourier inversion detects the jump of the symbol. For interior exponents,
signed sums transfer a hypothetical ball bound to tangent half-spaces. Planar strips pack into
arbitrarily small area, while their longitudinal translates separate. The tests factor in shear
coordinates; fixed transverse factors give the same contradiction in every higher dimension.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology RealInnerProductSpace

namespace MathlibExt.Analysis.HarmonicAnalysis.BallMultiplierWanted

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem continuous_inverse {n : ℕ} {g : Space n → ℂ} (hg : Integrable g) :
    Continuous (𝓕⁻ g) := by
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hg
  simpa only [← Real.fourierInv_eq_fourier_neg, Function.comp_def] using hc.comp continuous_neg

private theorem schwartz_cutoff (n : ℕ) :
    ∃ f : SchwartzMap (Space n) ℂ, ∀ x ∈ Metric.ball (0 : Space n) 1,
      𝓕 (f : Space n → ℂ) x = 1 := by
  let b : ContDiffBump (0 : Space n) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : SchwartzMap (Space n) ℂ := (b.hasCompactSupport.comp_left (g := Complex.ofRealCLM)
    (by simp)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨𝓕⁻ χ, fun x hx ↦ ?_⟩
  rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]
  change (b x : ℂ) = 1
  rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), Complex.ofReal_one]

private theorem ball_kernel_not_integrable {n : ℕ} (v : Space n) (hv : ‖v‖ = 1) :
    ¬ Integrable (𝓕⁻ ((Metric.ball (0 : Space n) 1).indicator (fun _ ↦ (1 : ℂ)))) := by
  let B := Metric.ball (0 : Space n) 1
  let m := B.indicator (fun _ ↦ (1 : ℂ))
  intro h
  have hm : Integrable m := by
    apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
    exact integrableOn_const (measure_ball_lt_top (x := (0 : Space n)) (r := 1)).ne
  have hF : Integrable (𝓕 m) := by
    change Integrable (𝓕⁻ m) at h
    simpa only [Function.comp_def, Real.fourierInv_eq_fourier_neg, neg_neg] using h.comp_neg
  let G : ℝ → ℂ := fun t ↦ (𝓕⁻ (𝓕 m)) (t • v)
  have hG : Continuous G := (continuous_inverse hF).comp (continuous_id.smul continuous_const)
  have hin : Ioo (0 : ℝ) 1 ⊆ {t | G t = 1} := by
    intro t ht
    have hx : t • v ∈ B := by
      simpa [B, Metric.mem_ball, dist_zero_right, norm_smul, hv, abs_of_pos ht.1] using ht.2
    have he : m =ᶠ[𝓝 (t • v)] (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with x hxb using indicator_of_mem hxb _
    have hc : ContinuousAt m (t • v) := continuousAt_const.congr_of_eventuallyEq he
    exact (hm.fourierInv_fourier_eq hF hc).trans (indicator_of_mem hx _)
  have hout : Ioi (1 : ℝ) ⊆ {t | G t = 0} := by
    intro t ht
    have hnorm : 1 < ‖t • v‖ := by
      simpa [norm_smul, hv, abs_of_pos (zero_lt_one.trans ht)] using ht
    have he : m =ᶠ[𝓝 (t • v)] (fun _ ↦ (0 : ℂ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm] with x hx
      exact indicator_of_notMem (by simpa [B, Metric.mem_ball, dist_zero_right] using hx.le) _
    have hc : ContinuousAt m (t • v) := continuousAt_const.congr_of_eventuallyEq he
    exact (hm.fourierInv_fourier_eq hF hc).trans he.eq_of_nhds
  have hi := closure_minimal hin (isClosed_eq hG continuous_const)
  have ho := closure_minimal hout (isClosed_eq hG continuous_const)
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hi
  rw [closure_Ioi] at ho
  have h1 : G 1 = 1 := hi ⟨zero_le_one, le_rfl⟩
  have h0 : G 1 = 0 := ho le_rfl
  exact one_ne_zero (h1.symm.trans h0)

private theorem unbounded_at_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (𝓕⁻ ((Metric.ball (0 : Space n) 1).indicator (𝓕 (f : Space n → ℂ)))) 1 volume ≤
        C * eLpNorm (f : Space n → ℂ) 1 volume := by
  rintro ⟨C, hC, h⟩
  obtain ⟨f, hf⟩ := schwartz_cutoff n
  let m := (Metric.ball (0 : Space n) 1).indicator (fun _ ↦ (1 : ℂ))
  have he : (Metric.ball (0 : Space n) 1).indicator (𝓕 (f : Space n → ℂ)) = m := by
    ext x
    by_cases hx : x ∈ Metric.ball (0 : Space n) 1 <;> simp [hx, m, hf]
  have hb := h f
  rw [he] at hb
  have hlt := hb.trans_lt (ENNReal.mul_lt_top hC.lt_top (f.eLpNorm_lt_top 1))
  have hi : Integrable (𝓕⁻ m) := by
    exact memLp_one_iff_integrable.mp ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hlt)
  exact ball_kernel_not_integrable (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))
    (by simp) hi

-- The strict inward half-space also gives the correct limit on the tangent hyperplane.
private theorem eventually_tangent_ball {n : ℕ} (ξ v : Space n) (hv : ‖v‖ = 1) :
    ∀ᶠ r : ℝ in atTop, (‖ξ + r • v‖ < r ↔ ⟪ξ, v⟫ < 0) := by
  have hs {r : ℝ} (hr : 0 < r) : ‖ξ + r • v‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * r * ⟪ξ, v⟫ + r ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hv, Real.norm_eq_abs, abs_of_pos hr]
    ring
  by_cases h : ⟪ξ, v⟫ < 0
  · have hd : 0 < - (2 * ⟪ξ, v⟫) := by linarith
    filter_upwards [eventually_gt_atTop (‖ξ‖ ^ 2 / -(2 * ⟪ξ, v⟫)),
      eventually_gt_atTop (0 : ℝ)] with r hr hr0
    have hlt := (div_lt_iff₀ hd).mp hr
    rw [← sq_lt_sq₀ (norm_nonneg _) hr0.le, hs hr0]
    exact iff_of_true (by linarith only [show ‖ξ‖ ^ 2 < r * -(2 * ⟪ξ, v⟫) from hlt]) h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, hs hr]
    exact iff_of_false (by nlinarith [mul_nonneg hr.le (le_of_not_gt h), sq_nonneg ‖ξ‖]) h

/-! ## A finite planar sprouting construction

A digit `i` sends a height `z` at abscissa `x` to `(i * (x - t) + z) / q`.
Thus each word maps the horizontal unit strip to a strip between parallel affine graphs.
At an abscissa close to a pivot, all its children fit in one short interval. The other
sprouting steps do not increase the measure of the union. To the right of all pivots the
children are disjoint, provided subsequent pivots are ordered.
-/

private def child {q : ℕ} (u : ℝ) (i : Fin q) (S : Set ℝ) : Set ℝ :=
  (fun y : ℝ ↦ (q : ℝ) * y - (i : ℝ) * u) ⁻¹' S

private def slice (q : ℕ) (x : ℝ) : List ℝ → Set ℝ
  | [] => Ico 0 1
  | t :: ts => ⋃ i : Fin q, child (x - t) i (slice q x ts)

private theorem measure_child_sum {q : ℕ} (hq : 0 < q) (u : ℝ) (S : Set ℝ) :
    ∑' i : Fin q, volume (child u i S) = volume S := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hm (i : Fin q) : volume (child u i S) = (q : ℝ≥0∞)⁻¹ * volume S := by
    have he : child u i S = (fun y : ℝ ↦ (q : ℝ) * y) ⁻¹'
        ((fun z : ℝ ↦ z + -((i : ℝ) * u)) ⁻¹' S) := by ext; simp [child, sub_eq_add_neg]
    rw [he, Real.volume_preimage_mul_left hqr.ne', measure_preimage_add_right]
    simp [abs_of_pos (inv_pos.mpr hqr), ENNReal.ofReal_inv_of_pos hqr]
  simp_rw [hm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hq.ne') (by simp), one_mul]

private theorem measure_slice_cons_le {q : ℕ} (hq : 0 < q) (x t : ℝ) (ts : List ℝ) :
    volume (slice q x (t :: ts)) ≤ volume (slice q x ts) :=
  (measure_iUnion_le _).trans_eq (measure_child_sum hq _ _)

private theorem abs_child {q : ℕ} (hq : 0 < q) {u y : ℝ} (i : Fin q)
    (h : |(q : ℝ) * y - (i : ℝ) * u| ≤ 1) :
    (q : ℝ) * |y| ≤ 1 + (i : ℝ) * |u| := by
  rw [← abs_of_pos (show 0 < (q : ℝ) by exact_mod_cast hq), ← abs_mul]
  calc |(q : ℝ) * y| = |((q : ℝ) * y - (i : ℝ) * u) + (i : ℝ) * u| := by rw [sub_add_cancel]
    _ ≤ _ := by
      refine (abs_add_le _ _).trans (add_le_add h ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i.val)]

private theorem slice_bounded {q : ℕ} (hq : 0 < q) {x : ℝ} {ts : List ℝ}
    (hθ : ∀ t ∈ ts, |x - t| ≤ 1) {y : ℝ} (hy : y ∈ slice q x ts) : |y| ≤ 1 := by
  induction ts generalizing y with
  | nil =>
    change y ∈ Ico 0 1 at hy
    simpa [abs_of_nonneg hy.1] using hy.2.le
  | cons t ts ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have h := abs_child hq i (ih (fun r hr ↦ hθ r (List.mem_cons_of_mem _ hr)) hi)
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hi' : (i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hθ' := mul_le_mul_of_nonneg_left (hθ t List.mem_cons_self) (Nat.cast_nonneg i.val)
    exact (mul_le_mul_iff_right₀ hq').mp (by linarith)

private theorem measure_slice_small {q : ℕ} (hq : 0 < q) {x t ε : ℝ} {ts : List ℝ}
    (hθ : ∀ r ∈ ts, |x - r| ≤ 1) (ht : t ∈ ts) (hε : |x - t| ≤ ε) :
    volume (slice q x ts) ≤ ENNReal.ofReal (2 * (ε + (q : ℝ)⁻¹)) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  induction ts with
  | nil => simp at ht
  | cons a ts ih =>
    have htail (r) (hr : r ∈ ts) := hθ r (List.mem_cons_of_mem _ hr)
    rcases List.mem_cons.mp ht with rfl | ht
    · let d := ε + (q : ℝ)⁻¹
      have hcover : slice q x (t :: ts) ⊆ Icc (-d) d := by
        intro y hy
        obtain ⟨i, hi⟩ := mem_iUnion.mp hy
        have hz := abs_child hq i (slice_bounded hq htail hi)
        have hiq : (i : ℝ) ≤ (q : ℝ) := by exact_mod_cast i.isLt.le
        have hiε := mul_le_mul hε hiq (Nat.cast_nonneg i.val) ((abs_nonneg _).trans hε)
        have hdiv := (le_div_iff₀ hqr).mpr (show |y| * q ≤ 1 + ε * q by nlinarith)
        exact abs_le.mp (hdiv.trans_eq (by dsimp [d]; field_simp; ring))
      exact (measure_mono hcover).trans_eq (by rw [Real.volume_Icc]; congr 1; dsimp [d]; ring)
    · exact (measure_slice_cons_le hq x a ts).trans (ih htail ht)

private theorem slice_far_subset {q : ℕ} (hq : 0 < q) {x M : ℝ} {ts : List ℝ}
    (hM : 1 ≤ M) (hθ : ∀ t ∈ ts, 0 ≤ x - t ∧ x - t ≤ M) :
    slice q x ts ⊆ Ico 0 M := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  induction ts with
  | nil => exact fun y hy ↦ ⟨hy.1, hy.2.trans_le hM⟩
  | cons t ts ih =>
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨hz, hz'⟩ := ih (fun r hr ↦ hθ r (List.mem_cons_of_mem _ hr)) hi
    change 0 ≤ (q : ℝ) * y - (i : ℝ) * (x - t) at hz
    change (q : ℝ) * y - (i : ℝ) * (x - t) < M at hz'
    obtain ⟨hu, hu'⟩ := hθ t List.mem_cons_self
    have hstep : (i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    constructor
    · exact nonneg_of_mul_nonneg_right (by linarith [mul_nonneg (Nat.cast_nonneg i.val) hu]) hqr
    · have hub := mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg i.val)
      have hMb := mul_le_mul_of_nonneg_right hstep (zero_le_one.trans hM)
      exact (mul_lt_mul_iff_right₀ hqr).mp (by nlinarith)

private theorem separated_children {q : ℕ} {u : ℝ} (hu : 0 ≤ u) {S : Set ℝ}
    (hs : S ⊆ Ico 0 u) : Pairwise fun i j : Fin q ↦ Disjoint (child u i S) (child u j S) := by
  have ordered {i j : Fin q} (hij : i < j) : Disjoint (child u i S) (child u j S) := by
    refine Set.disjoint_left.mpr fun y hi hj ↦ ?_
    have hi' := (hs hi).2
    have hj' := (hs hj).1
    change (q : ℝ) * y - (i : ℝ) * u < u at hi'
    change 0 ≤ (q : ℝ) * y - (j : ℝ) * u at hj'
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from hij)
    nlinarith [mul_le_mul_of_nonneg_right hij' hu]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered h
  · exact (ordered h).symm

private theorem slice_measurable (q : ℕ) (x : ℝ) (ts : List ℝ) :
    MeasurableSet (slice q x ts) := by
  induction ts with
  | nil => exact measurableSet_Ico
  | cons t ts ih => exact MeasurableSet.iUnion fun i ↦ ih.preimage (by fun_prop)

private theorem measure_slice_far {q : ℕ} (hq : 0 < q) {x : ℝ} {ts : List ℝ}
    (hs : ts.Pairwise (· ≤ ·)) (hx : ∀ t ∈ ts, 1 ≤ x - t) : volume (slice q x ts) = 1 := by
  induction ts with
  | nil => simp [slice, Real.volume_Ico]
  | cons t ts ih =>
    obtain ⟨hle, hs⟩ := List.pairwise_cons.mp hs
    have ht := hx t List.mem_cons_self
    have hx' (r) (hr : r ∈ ts) := hx r (List.mem_cons_of_mem _ hr)
    have hsub := slice_far_subset hq ht (ts := ts) fun r hr ↦
      ⟨zero_le_one.trans (hx' r hr), sub_le_sub_left (hle r hr) x⟩
    unfold slice
    rw [measure_iUnion (separated_children (zero_le_one.trans ht) hsub)
      (fun i ↦ (slice_measurable q x ts).preimage (by fun_prop)), measure_child_sum hq, ih hs hx']

-- The leaves are genuine parallelograms, with common width and explicitly indexed slopes.
private theorem slice_as_strips {q : ℕ} (hq : 0 < q) (ts : List ℝ) :
    ∃ (ι : Type) (inst : Fintype ι) (s b : ι → ℝ),
      @Fintype.card ι inst = q ^ ts.length ∧ (∀ j, s j ∈ Ico 0 1) ∧ ∀ x y : ℝ,
      y ∈ slice q x ts ↔ ∃ j : ι, y ∈ Ico (s j * x + b j)
        (s j * x + b j + ((q : ℝ)⁻¹) ^ ts.length) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  induction ts with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ ↦ 0, fun _ ↦ 0, by simp, fun _ ↦ by simp, ?_⟩
    intro x y
    simp [slice]
  | cons t ts ih =>
    obtain ⟨ι, inst, s, b, hcard, hs, hslice⟩ := ih
    let _ : Fintype ι := inst
    refine ⟨Fin q × ι, inferInstance, fun j ↦ ((j.1 : ℝ) + s j.2) / q,
      fun j ↦ (b j.2 - (j.1 : ℝ) * t) / q, ?_, ?_, ?_⟩
    · simp [List.length_cons, pow_succ, Fintype.card_prod, hcard, Nat.mul_comm]
    · rintro ⟨i, j⟩
      have hi : (i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
      exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg i.val) (hs j).1) hqr.le,
        (div_lt_iff₀ hqr).mpr (by linarith [(hs j).2])⟩
    · intro x y
      have he (i : Fin q) (j : ι) :
          (q : ℝ) * y - (i : ℝ) * (x - t) ∈
              Ico (s j * x + b j) (s j * x + b j + ((q : ℝ)⁻¹) ^ ts.length) ↔
          y ∈ Ico ((((i : ℝ) + s j) * x + b j - i * t) / q)
            ((((i : ℝ) + s j) * x + b j - i * t + ((q : ℝ)⁻¹) ^ ts.length) / q) := by
        rw [mem_Ico, mem_Ico, div_le_iff₀ hqr, lt_div_iff₀ hqr]
        constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
      have hlow (i : Fin q) (j : ι) :
          (((i : ℝ) + s j) / q) * x + (b j - i * t) / q =
            (((i : ℝ) + s j) * x + b j - i * t) / q := by ring
      simp only [slice, mem_iUnion, child, mem_preimage, hslice, he,
        Prod.exists, List.length_cons, pow_succ, hlow, ← div_eq_mul_inv, ← add_div]

private noncomputable def pivots (q : ℕ) : List ℝ :=
  List.ofFn fun i : Fin (q + 1) ↦ (i : ℝ) / q

private theorem pivot_mem {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : t ∈ pivots q) : t ∈ Icc 0 1 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hi : (i : ℝ) ≤ q := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) hqr.le, (div_le_iff₀ hqr).mpr (by simpa using hi)⟩

private theorem grid_estimates {q : ℕ} (hq : 0 < q) :
    (∀ x ∈ Icc (0 : ℝ) 1, volume (slice q x (pivots q)) ≤ ENNReal.ofReal (4 / q)) ∧
    ∀ x ∈ Icc (2 : ℝ) 3, volume (slice q x (pivots q)) = 1 := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  constructor
  · intro x hx
    let j := ⌊x * q⌋₊
    have hl : (j : ℝ) ≤ x * q := Nat.floor_le (mul_nonneg hx.1 hqr.le)
    have hu : x * q < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj : j ≤ q := by
      have hxq := mul_le_mul_of_nonneg_right hx.2 hqr.le
      exact_mod_cast hl.trans (by simpa using hxq : x * q ≤ q)
    have ht : (j : ℝ) / q ∈ pivots q :=
      List.mem_ofFn.mpr ⟨(⟨j, by omega⟩ : Fin (q + 1)), rfl⟩
    have hε : |x - (j : ℝ) / q| ≤ (q : ℝ)⁻¹ := by
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hqr).mpr hl))]
      apply (mul_le_mul_iff_left₀ hqr).mp
      rw [sub_mul, div_mul_cancel₀ _ hqr.ne', inv_mul_cancel₀ hqr.ne']
      linarith
    have hθ (r) (hr : r ∈ pivots q) : |x - r| ≤ 1 := by
      obtain ⟨hr0, hr1⟩ := pivot_mem hq hr
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    convert measure_slice_small hq hθ ht hε using 2
    ring
  · intro x hx
    apply measure_slice_far hq
    · apply List.pairwise_ofFn.mpr
      intro i j hij
      exact div_le_div_of_nonneg_right (by exact_mod_cast hij.le) hqr.le
    · intro t ht
      linarith [(pivot_mem hq ht).2, hx.1]

private def slab (q : ℕ) (ts : List ℝ) (S : Set ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ S ∧ z.2 ∈ slice q z.1 ts}

private theorem area_slab (q : ℕ) (ts : List ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    volume (slab q ts S) = ∫⁻ x in S, volume (slice q x ts) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ∈ slice q p.1 ts} := by
    induction ts with
    | nil => exact measurableSet_Ico.preimage measurable_snd
    | cons t ts ih =>
      have he : {p : ℝ × ℝ | p.2 ∈ slice q p.1 (t :: ts)} = ⋃ i : Fin q,
          (fun p : ℝ × ℝ ↦ (p.1, (q : ℝ) * p.2 - i * (p.1 - t))) ⁻¹'
            {p : ℝ × ℝ | p.2 ∈ slice q p.1 ts} := by ext; simp [slice, child]
      rw [he]
      exact MeasurableSet.iUnion fun _ ↦ ih.preimage (by fun_prop)
  have hslab : MeasurableSet (slab q ts S) := (hS.preimage measurable_fst).inter hm
  rw [Measure.volume_eq_prod, Measure.prod_apply hslab, ← lintegral_indicator hS]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    congr 1
    ext y
    simp [slab, hx]
  · rw [indicator_of_notMem hx]
    simp [slab, hx]

private theorem finite_tree_area {q : ℕ} (hq : 0 < q) :
    volume (slab q (pivots q) (Icc 0 1)) ≤ ENNReal.ofReal (4 / q) ∧
      volume (slab q (pivots q) (Icc 2 3)) = 1 := by
  obtain ⟨hnear, hfar⟩ := grid_estimates hq
  constructor
  · rw [area_slab _ _ measurableSet_Icc]
    calc _ ≤ ∫⁻ _ : ℝ in Icc 0 1, ENNReal.ofReal (4 / q) :=
           setLIntegral_mono' measurableSet_Icc hnear
         _ = _ := by simp [Real.volume_Icc]
  · rw [area_slab _ _ measurableSet_Icc]
    calc _ = ∫⁻ _ : ℝ in Icc 2 3, (1 : ℝ≥0∞) :=
           setLIntegral_congr_fun measurableSet_Icc hfar
         _ = 1 := by norm_num [Real.volume_Icc]

/-! ## The half-line multiplier away from the support

Exponential damping of the frequency half-line gives a Cauchy kernel. For spatially
separated intervals it is uniformly bounded as the damping vanishes, so both limits are
ordinary dominated convergence, with no principal value.
-/

open Complex Real

private noncomputable def phase (a x : ℝ) : ℂ := a + ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I

private noncomputable def damp (a x : ℝ) : ℝ → ℂ :=
  (Iic (0 : ℝ)).indicator fun s ↦ Complex.exp (phase a x * s)

private theorem integrable_damp {a : ℝ} (ha : 0 < a) (x : ℝ) : Integrable (damp a x) := by
  apply (integrable_indicator_iff measurableSet_Iic).2
  apply integrableOn_exp_mul_complex_Iic
  simpa [phase] using ha

private theorem fourier_damp {a : ℝ} (ha : 0 < a) (x t : ℝ) :
    𝓕 (damp a x) t = (phase a (x - t))⁻¹ := by
  calc
    _ = ∫ s in Iic (0 : ℝ), Complex.exp (phase a (x - t) * s) := by
      rw [Real.fourier_eq, ← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Iic (0 : ℝ)
      · simp only [damp, hs, indicator_of_mem, RCLike.inner_apply, conj_trivial, Circle.smul_def,
          Real.fourierChar_apply, smul_eq_mul, ← Complex.exp_add]
        congr 1
        unfold phase
        push_cast
        ring
      · simp [damp, hs]
    _ = _ := by
      rw [integral_exp_mul_complex_Iic (by simpa [phase] using ha)]
      simp

private theorem fourier_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f g : E → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x * g x) = ∫ y, f y * 𝓕 g y := by
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext x y
    exact real_inner_comm x y
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (μ := (volume : Measure E)) (ν := (volume : Measure E)) (L := innerₗ E)
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar continuous_inner hf hg
  rw [hflip] at h
  simpa only [Real.fourier_eq, ContinuousLinearMap.mul_apply', VectorFourier.fourierIntegral,
    innerₗ_apply_apply] using h

private theorem abel_pair {a : ℝ} (ha : 0 < a) (x : ℝ) (f : SchwartzMap ℝ ℂ) :
    (∫ s, damp a x s * 𝓕 (f : ℝ → ℂ) s) = ∫ t, (phase a (x - t))⁻¹ * f t := by
  rw [← fourier_pair (integrable_damp ha x) f.integrable]
  simp_rw [fourier_damp ha]

private theorem damp_norm_le {a : ℝ} (ha : 0 ≤ a) (x s : ℝ) : ‖damp a x s‖ ≤ 1 := by
  by_cases hs : s ≤ 0
  · rw [damp, indicator_of_mem (show s ∈ Iic (0 : ℝ) from hs), Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    simpa [phase, Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos ha hs
  · simp [damp, hs]

private theorem halfline_off_support (f : SchwartzMap ℝ ℂ)
    (hf : Function.support (f : ℝ → ℂ) ⊆ Icc 0 1) {x : ℝ} (hx : 2 ≤ x) :
    𝓕⁻ ((Iic (0 : ℝ)).indicator (𝓕 (f : ℝ → ℂ))) x =
      ∫ t, (phase 0 (x - t))⁻¹ * f t := by
  let a (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have hlim : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hF : Integrable (𝓕 (f : ℝ → ℂ)) := (𝓕 f).integrable
  have hfreq : Tendsto (fun k ↦ ∫ s, damp (a k) x s * 𝓕 (f : ℝ → ℂ) s) atTop
      (𝓝 (∫ s, damp 0 x s * 𝓕 (f : ℝ → ℂ) s)) := by
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖𝓕 (f : ℝ → ℂ) s‖)
      (fun k ↦ (integrable_damp (ha k) x).1.fun_mul hF.1) hF.norm ?_ ?_
    · exact fun k ↦ .of_forall fun s ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (damp_norm_le (ha k).le _ _)
    · refine .of_forall fun s ↦ ?_
      by_cases hs : s ≤ 0
      · simp only [damp, mem_Iic, hs, indicator_of_mem]
        exact (show Continuous (fun r : ℝ ↦ Complex.exp (phase r x * s) * 𝓕 (f : ℝ → ℂ) s)
          by unfold phase; fun_prop).continuousAt.tendsto.comp hlim
      · simp [damp, hs]
  have hphys : Tendsto (fun k ↦ ∫ t, (phase (a k) (x - t))⁻¹ * f t) atTop
      (𝓝 (∫ t, (phase 0 (x - t))⁻¹ * f t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
      (fun k ↦ ?_) f.integrable.norm ?_ ?_
    · exact ((show Measurable (fun t : ℝ ↦ (phase (a k) (x - t))⁻¹) by
        unfold phase; fun_prop).mul f.continuous.measurable).aestronglyMeasurable
    · refine fun k ↦ .of_forall fun t ↦ ?_
      by_cases ht : f t = 0
      · simp [ht]
      have hxt : 1 ≤ x - t := by linarith [(hf ht).2]
      have hnorm : 1 ≤ ‖phase (a k) (x - t)‖ := by
        have hi : (phase (a k) (x - t)).im = 2 * Real.pi * (x - t) := by simp [phase]
        have hp : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        have him : 1 ≤ (phase (a k) (x - t)).im := by
          rw [hi]
          exact one_le_mul_of_one_le_of_one_le hp hxt
        exact him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      rw [norm_mul, norm_inv]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hnorm)
    · refine .of_forall fun t ↦ ?_
      by_cases ht : f t = 0
      · simp [ht]
      have hxt : 0 < x - t := by linarith [(hf ht).2]
      have hne : phase 0 (x - t) ≠ 0 := by
        rw [phase, Complex.ofReal_zero, zero_add]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
          (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hxt.ne')) Complex.I_ne_zero
      exact (((show Continuous (fun a : ℝ ↦ phase a (x - t)) by unfold phase; fun_prop).tendsto
        0).comp hlim |>.inv₀ hne).mul_const _
  simp_rw [abel_pair (ha _) x f] at hfreq
  have he := tendsto_nhds_unique hfreq hphys
  rw [← he, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  by_cases hs : s ≤ 0
  · simp only [damp, mem_Iic, hs, indicator_of_mem, phase, Complex.ofReal_zero, zero_add,
      RCLike.inner_apply, conj_trivial, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  · simp [damp, hs]

private theorem halfline_shift_value (f : SchwartzMap ℝ ℂ) (r : ℝ → ℝ) (hr : Integrable r)
    (hfr : ∀ t, f t = (r t : ℂ)) (hr₀ : ∀ t, 0 ≤ r t)
    (hf : Function.support (f : ℝ → ℂ) ⊆ Icc 0 1) {x : ℝ} (hx : x ∈ Icc 2 3) :
    ∃ a : ℝ, (∫ t, r t) / (6 * Real.pi) ≤ a ∧
      𝓕⁻ ((Iic (0 : ℝ)).indicator (𝓕 (f : ℝ → ℂ))) x = -Complex.I * (a : ℂ) := by
  let w (t : ℝ) : ℝ := r t / (2 * Real.pi * (x - t))
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hs (t : ℝ) (ht : r t ≠ 0) : t ∈ Icc (0 : ℝ) 1 := by
    apply hf
    simpa only [Function.mem_support, hfr, Complex.ofReal_ne_zero] using ht
  have hbounds (t : ℝ) : r t / (6 * Real.pi) ≤ w t ∧ |w t| ≤ r t := by
    by_cases ht : r t = 0
    · simp [w, ht]
    obtain ⟨ht0, ht1⟩ := hs t ht
    have hxt : 1 ≤ x - t := by linarith [hx.1]
    have hd := one_le_mul_of_one_le_of_one_le hp hxt
    have hu : 2 * Real.pi * (x - t) ≤ 6 * Real.pi := by
      have := mul_le_mul_of_nonneg_left (show x - t ≤ 3 by linarith [hx.2]) (by positivity :
        0 ≤ 2 * Real.pi)
      linarith
    refine ⟨div_le_div_of_nonneg_left (hr₀ t) (zero_lt_one.trans_le hd) hu, ?_⟩
    rw [abs_of_nonneg (div_nonneg (hr₀ t) (zero_le_one.trans hd))]
    exact div_le_self (hr₀ t) hd
  have hmeas : AEStronglyMeasurable w volume := by
    change AEStronglyMeasurable (fun t ↦ r t / (2 * Real.pi * (x - t))) volume
    simp only [div_eq_mul_inv]
    exact hr.1.fun_mul (show Measurable (fun t : ℝ ↦ (2 * Real.pi * (x - t))⁻¹) by
      fun_prop).aestronglyMeasurable
  have hw : Integrable w := hr.mono' hmeas
    (.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using (hbounds t).2)
  have hm : (∫ t, r t) / (6 * Real.pi) ≤ ∫ t, w t := by
    rw [← integral_div]
    exact integral_mono (hr.div_const _) hw fun t ↦ (hbounds t).1
  have he (t : ℝ) : (phase 0 (x - t))⁻¹ * f t = -Complex.I * (w t : ℂ) := by
    rw [hfr t]
    simp only [phase, w, Complex.ofReal_zero, zero_add]
    generalize 2 * Real.pi * (x - t) = d
    rw [mul_inv_rev, Complex.inv_I, Complex.ofReal_div, div_eq_mul_inv]
    ring
  have hval : 𝓕⁻ ((Iic (0 : ℝ)).indicator (𝓕 (f : ℝ → ℂ))) x =
      -Complex.I * ((∫ t, w t : ℝ) : ℂ) := calc
    _ = _ := halfline_off_support f hf hx.1
    _ = ∫ t, -Complex.I * (w t : ℂ) := integral_congr_ae (.of_forall he)
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (-Complex.I * ·) (Complex.ofRealCLM.integral_comp_comm hw)
  refine ⟨∫ t, w t, hm, hval⟩

private theorem inverse_pair {n : ℕ} {f g : Space n → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕⁻ f x * g x) = ∫ y, f y * 𝓕⁻ g y := by
  have hflip : (-(innerₗ (Space n))).flip = -(innerₗ (Space n)) := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n)))
    (L := -(innerₗ (Space n))) (ContinuousLinearMap.mul ℂ ℂ)
    Real.continuous_fourierChar (continuous_neg.comp continuous_inner) hf hg
  rw [hflip] at h
  simpa only [Real.fourierInv_eq, ContinuousLinearMap.mul_apply', VectorFourier.fourierIntegral,
    LinearMap.neg_apply, Pi.neg_apply, innerₗ_apply_apply, neg_neg] using h

private theorem ball_pair_symmetric {n : ℕ} (r : ℝ) (f g : SchwartzMap (Space n) ℂ) :
    let B := Metric.ball (0 : Space n) r
    (∫ x, 𝓕⁻ (B.indicator (𝓕 (f : Space n → ℂ))) x * g x) =
      ∫ x, 𝓕⁻ (B.indicator (𝓕 (g : Space n → ℂ))) x * f x := by
  dsimp only
  let B := Metric.ball (0 : Space n) r
  have hB (h : SchwartzMap (Space n) ℂ) : Integrable (B.indicator (𝓕 (h : Space n → ℂ))) :=
    (𝓕 h).integrable.indicator Metric.isOpen_ball.measurableSet
  rw [inverse_pair (hB f) g.integrable, inverse_pair (hB g) f.integrable]
  let F (x : Space n) := B.indicator (𝓕 (g : Space n → ℂ)) x * 𝓕⁻ (f : Space n → ℂ) x
  have hneg : (∫ x, F (-x)) = ∫ x, F x := by
    exact integral_neg_eq_self F (volume : Measure (Space n))
  rw [← hneg]
  apply integral_congr_ae
  refine .of_forall fun x ↦ ?_
  have hn : -x ∈ B ↔ x ∈ B := by simp [B, Metric.mem_ball, dist_zero_right]
  by_cases hx : x ∈ B
  · simp [F, hx, hn.mpr hx, Real.fourierInv_eq_fourier_neg, mul_comm]
  · simp [F, hx, mt hn.mp hx]

/-! ## Bilinear estimates and spatial support -/

private theorem integral_mul_bound {n : ℕ} {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1]
    {f g : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    ‖∫ x, f x * g x‖ₑ ≤ eLpNorm f p volume * eLpNorm g q volume := by
  have hm := hf.fun_mul hg
  calc
    _ ≤ ∫⁻ x, ‖f x * g x‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun x ↦ f x * g x) 1 volume := (eLpNorm_one_eq_lintegral_eNorm hm).symm
    _ ≤ _ := by
      simpa only [ENNReal.coe_one, one_mul] using
        (eLpNorm_le_eLpNorm_mul_eLpNorm (μ := volume) (p := p) (q := q) (r := 1)
          (fun a b : ℂ ↦ a * b) 1 continuous_mul hf hg
          (.of_forall fun x ↦ by rw [nnNorm_mul, one_mul]))

private abbrev BallBound (n : ℕ) (p C : ℝ≥0∞) := ∀ f : SchwartzMap (Space n) ℂ,
  eLpNorm (𝓕⁻ ((Metric.ball (0 : Space n) 1).indicator (𝓕 (f : Space n → ℂ)))) p volume ≤
    C * eLpNorm (f : Space n → ℂ) p volume

private noncomputable def pairing {n : ℕ} (S : Set (Space n))
    (f g : SchwartzMap (Space n) ℂ) : ℂ := ∫ x, S.indicator (𝓕 (f : Space n → ℂ)) x *
      𝓕⁻ (g : Space n → ℂ) x

private theorem supported_norm_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {r : ℝ≥0∞} (hr : r ≤ 2) {S : Set E} (hS : MeasurableSet S) {f : E → ℂ}
    (hf : AEStronglyMeasurable f μ) (hs : Function.support f ⊆ S) :
    eLpNorm f r μ ≤ eLpNorm f 2 μ * μ S ^ (1 / r.toReal - 1 / 2 : ℝ) := by
  have hres (t : ℝ≥0∞) : eLpNorm f t (μ.restrict S) = eLpNorm f t μ := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, indicator_eq_self.2 hs]
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict S) hr hf.restrict
  simpa only [hres, Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div] using he

private theorem fourier_expand {n : ℕ} {r : ℝ} (hr : 0 < r) (f : Space n → ℂ) (x : Space n) :
    𝓕 (fun y ↦ f (r⁻¹ • y)) x = r ^ n • 𝓕 f (r • x) := by
  simp only [Real.fourier_eq]
  let F (y : Space n) := Real.fourierChar (-⟪y, r • x⟫) • f y
  have he (y : Space n) : Real.fourierChar (-⟪y, x⟫) • f (r⁻¹ • y) = F (r⁻¹ • y) := by
    simp [F, real_inner_smul_left, real_inner_smul_right, hr.ne']
  simp_rw [he]
  simpa only [finrank_euclideanSpace_fin] using
    Measure.integral_comp_inv_smul_of_nonneg volume F hr.le

private noncomputable def projBall {n : ℕ} (r : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  𝓕⁻ ((Metric.ball (0 : Space n) r).indicator (𝓕 f))

private theorem projBall_expand {n : ℕ} {r : ℝ} (hr : 0 < r) (f : Space n → ℂ) (x : Space n) :
    projBall 1 (fun y ↦ f (r⁻¹ • y)) x = projBall r f (r⁻¹ • x) := by
  let G := (Metric.ball (0 : Space n) r).indicator (𝓕 f)
  have he (y : Space n) : (Metric.ball (0 : Space n) 1).indicator
      (𝓕 (fun z ↦ f (r⁻¹ • z))) y = r ^ n • G (r • y) := by
    have he' : r • y ∈ Metric.ball (0 : Space n) r ↔ y ∈ Metric.ball (0 : Space n) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nth_rw 2 [← mul_one r]
      exact mul_lt_mul_iff_right₀ hr
    by_cases h : y ∈ Metric.ball (0 : Space n) 1
    · simp only [G, indicator_of_mem h, fourier_expand hr, indicator_of_mem (he'.mpr h)]
    · simp [h, G, mt he'.mp h]
  unfold projBall
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  simp_rw [he, smul_comm (Real.fourierChar _) (r ^ n), integral_smul]
  let H (y : Space n) := Real.fourierChar ⟪y, r⁻¹ • x⟫ • G y
  have hx (y : Space n) : Real.fourierChar ⟪y, x⟫ • G (r • y) = H (r • y) := by
    simp [H, real_inner_smul_left, real_inner_smul_right, hr.ne']
  simp_rw [hx]
  rw [Measure.integral_comp_smul_of_nonneg volume H r (hR := hr.le), finrank_euclideanSpace_fin,
    smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]

private theorem norm_expand {n : ℕ} {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞)
    {f : Space n → ℂ} (hf : Continuous f) :
    eLpNorm (fun y ↦ f (r⁻¹ • y)) p volume =
      ENNReal.ofReal (r ^ n) ^ (1 / p).toReal * eLpNorm f p volume := by
  have hm : (volume : Measure (Space n)).map (r⁻¹ • ·) = ENNReal.ofReal (r ^ n) • volume := by
    rw [Measure.map_addHaar_smul _ (inv_ne_zero hr.ne'), finrank_euclideanSpace_fin, inv_pow,
      inv_inv, abs_of_pos (pow_pos hr n)]
  change eLpNorm (f ∘ (r⁻¹ • ·)) p volume = _
  rw [← eLpNorm_map_measure hf.aestronglyMeasurable (by fun_prop), hm,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne']
  rfl

private theorem ball_bound_radius {n : ℕ} {p C : ℝ≥0∞} (h : BallBound n p C)
    {r : ℝ} (hr : 0 < r) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (projBall r f) p volume ≤ C * eLpNorm (f : Space n → ℂ) p volume := by
  let A := (LinearEquiv.smulOfNeZero ℝ (Space n) r⁻¹ (inv_ne_zero hr.ne')).toContinuousLinearEquiv
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have hb : eLpNorm (projBall 1 fun y ↦ f (r⁻¹ • y)) p volume ≤
      C * eLpNorm (fun y ↦ f (r⁻¹ • y)) p volume := h g
  have hc : Continuous (projBall r f) :=
    continuous_inverse ((𝓕 f).integrable.indicator Metric.isOpen_ball.measurableSet)
  rw [show projBall 1 (fun y ↦ f (r⁻¹ • y)) = _ from funext (projBall_expand hr f),
    norm_expand hr p hc, norm_expand hr p f.continuous, mul_left_comm C] at hb
  exact (ENNReal.mul_le_mul_iff_right (by positivity)
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)).mp hb

private theorem radius_pair_bound {n : ℕ} {p q C : ℝ≥0∞} [ENNReal.HolderTriple p q 1]
    (h : BallBound n p C) {r : ℝ} (hr : 0 < r) (f g : SchwartzMap (Space n) ℂ) :
    ‖pairing (Metric.ball 0 r) f g‖ₑ ≤
      C * eLpNorm (f : Space n → ℂ) p volume * eLpNorm (g : Space n → ℂ) q volume := by
  have hi : Integrable ((Metric.ball (0 : Space n) r).indicator (𝓕 (f : Space n → ℂ))) :=
    (𝓕 f).integrable.indicator Metric.isOpen_ball.measurableSet
  rw [pairing, ← inverse_pair hi g.integrable]
  exact (integral_mul_bound (p := p) (q := q) (continuous_inverse hi).aestronglyMeasurable
    g.continuous.aestronglyMeasurable).trans
      (mul_le_mul_of_nonneg_right (ball_bound_radius h hr f) (by positivity))

private noncomputable def modIn {n : ℕ} (a : Space n) (f : SchwartzMap (Space n) ℂ) :=
  𝓕⁻ ((𝓕 f).compSubConstCLM ℂ a)

private noncomputable def modOut {n : ℕ} (a : Space n) (g : SchwartzMap (Space n) ℂ) :=
  𝓕 ((𝓕⁻ g).compSubConstCLM ℂ a)

private theorem norm_modOut {n : ℕ} (a : Space n) (g : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖modOut a g x‖ = ‖g x‖ := by
  let G := 𝓕⁻ g
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ (Space n)) (G : Space n → ℂ) (-a)) x
  change 𝓕 ((G : Space n → ℂ) ∘ (· + -a)) x = _ at h
  change ‖𝓕 ((G : Space n → ℂ) ∘ (· + -a)) x‖ = _
  rw [h, Circle.norm_smul]
  change ‖(𝓕 (𝓕⁻ g)) x‖ = _
  rw [FourierInvPair.fourier_fourierInv_eq]

private theorem norm_modIn {n : ℕ} (a : Space n) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    ‖modIn a f x‖ = ‖f x‖ := by
  let F := 𝓕 f
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ (Space n)) (F : Space n → ℂ) (-a)) (-x)
  change 𝓕 ((F : Space n → ℂ) ∘ (· + -a)) (-x) = _ at h
  unfold modIn
  rw [SchwartzMap.fourierInv_coe]
  change ‖𝓕⁻ ((F : Space n → ℂ) ∘ (· + -a)) x‖ = _
  rw [Real.fourierInv_eq_fourier_neg, h, Circle.norm_smul]
  change ‖𝓕 (F : Space n → ℂ) (-x)‖ = _
  rw [← Real.fourierInv_eq_fourier_neg]
  rw [← SchwartzMap.fourierInv_coe]
  change ‖(𝓕⁻ (𝓕 f)) x‖ = _
  rw [FourierPair.fourierInv_fourier_eq]

private theorem pairing_translate {n : ℕ} (r : ℝ) (a : Space n) (f g : SchwartzMap (Space n) ℂ) :
    pairing (Metric.ball 0 r) (modIn a f) (modOut a g) =
      pairing {ξ | ‖ξ + a‖ < r} f g := by
  let B := Metric.ball (0 : Space n) r
  let F (ξ : Space n) := B.indicator (𝓕 ((modIn a f) : Space n → ℂ)) ξ *
    𝓕⁻ ((modOut a g) : Space n → ℂ) ξ
  change (∫ ξ, F ξ) = _
  rw [← integral_add_right_eq_self F a, pairing]
  apply integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hf (y : Space n) : 𝓕 ((modIn a f) : Space n → ℂ) y = (𝓕 f) (y - a) := by
    simp [modIn, ← SchwartzMap.fourier_coe]
  have hg (y : Space n) : 𝓕⁻ ((modOut a g) : Space n → ℂ) y = (𝓕⁻ g) (y - a) := by
    simp [modOut, ← SchwartzMap.fourierInv_coe]
  by_cases hx : ‖ξ + a‖ < r
  · suffices (𝓕 f) ξ * (𝓕⁻ g) ξ = 𝓕 (f : Space n → ℂ) ξ * 𝓕⁻ (g : Space n → ℂ) ξ by
      simpa [F, B, Metric.mem_ball, dist_zero_right, hx, hf, hg] using this
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe]
  · simp [F, B, Metric.mem_ball, dist_zero_right, hx]

private theorem pairing_tangent_limit {n : ℕ} (v : Space n) (hv : ‖v‖ = 1)
    (f g : SchwartzMap (Space n) ℂ) :
    Tendsto (fun k : ℕ ↦ pairing (Metric.ball 0 (k : ℝ)) (modIn ((k : ℝ) • v) f)
        (modOut ((k : ℝ) • v) g)) atTop (𝓝 (pairing {ξ | ⟪ξ, v⟫ < 0} f g)) := by
  simp_rw [pairing_translate]
  let F (ξ : Space n) := (𝓕 f) ξ * (𝓕⁻ g) ξ
  have hi : Integrable F :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕⁻ g)).integrable
  have he (S : Set (Space n)) : pairing S f g = ∫ ξ, S.indicator F ξ := by
    unfold pairing
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      by_cases h : ξ ∈ S <;> simp [h, F, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe])
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖F ξ‖) (fun k ↦ hi.1.indicator ?_)
    hi.norm (fun k ↦ .of_forall fun ξ ↦ ?_) (.of_forall fun ξ ↦ ?_)
  · exact (isOpen_lt (continuous_id.add continuous_const).norm continuous_const).measurableSet
  · by_cases h : ‖ξ + (k : ℝ) • v‖ < k <;> simp [h]
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_tangent_ball ξ v hv)] with k hk
    by_cases h : ⟪ξ, v⟫ < 0
    · simp [h, hk.mpr h]
    · simp [h, mt hk.mp h]

/-! ## Independent signs and diagonal pairings -/

private def signAt {ι : Type*} (σ : ι → Bool) (i : ι) : ℝ := if σ i then -1 else 1

private theorem sign_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ σ : ι → Bool, signAt σ i * signAt σ j) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  classical
  by_cases h : i = j
  · subst j
    have hs (σ : ι → Bool) : signAt σ i * signAt σ i = 1 := by cases h : σ i <;> simp [signAt, h]
    simp [hs]
  · let e : (ι → Bool) ≃ (ι → Bool) := Equiv.piCongrRight fun k ↦
      if k = i then Equiv.swap false true else Equiv.refl Bool
    let F (σ : ι → Bool) := signAt σ i * signAt σ j
    have he (σ : ι → Bool) : F (e σ) = -F σ := by
      have h1 : (e σ) i = (Equiv.swap false true) (σ i) := by simp [e]
      have h2 : (e σ) j = σ j := by simp [e, Ne.symm h]
      cases hσ : σ i <;> cases hτ : σ j <;> simp [F, signAt, h1, h2, hσ, hτ]
    have hh := Fintype.sum_equiv e (fun σ ↦ -F σ) F (fun σ ↦ (he σ).symm)
    rw [Finset.sum_neg_distrib] at hh
    simp only [h, ↓reduceIte]
    change ∑ σ, F σ = 0
    linarith

private def signed {ι X : Type*} [Fintype ι] [AddCommMonoid X] [Module ℝ X]
    (σ : ι → Bool) (u : ι → X) := ∑ j, signAt σ j • u j

private theorem sum_signed_bilin {ι X Y Z : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup Z] [Module ℝ X] [Module ℝ Y] [Module ℝ Z]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (u : ι → X) (v : ι → Y) :
    (∑ σ : ι → Bool, B (signed σ u) (signed σ v)) =
      (Fintype.card (ι → Bool) : ℝ) • ∑ j, B (u j) (v j) := by
  classical
  simp only [signed, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [← Finset.sum_comm_cycle]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← Finset.sum_smul, sign_orthogonal]
  simp [ite_smul]

private theorem sum_signed_sq {ι X : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (u : ι → X) :
    (∑ σ : ι → Bool, ‖signed σ u‖ ^ 2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ j, ‖u j‖ ^ 2 := by
  simpa only [innerₗ_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul] using
    sum_signed_bilin (innerₗ X) u u

private theorem pairing_as_integral {n : ℕ} {S : Set (Space n)} (hS : MeasurableSet S)
    (f g : SchwartzMap (Space n) ℂ) :
    pairing S f g = ∫ x in S, (𝓕 f) x * (𝓕⁻ g) x := by
  rw [pairing, ← integral_indicator hS]
  exact integral_congr_ae (.of_forall fun x ↦ by
    by_cases h : x ∈ S <;> simp [h, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe])

private noncomputable def form {n : ℕ} (S : Set (Space n)) (hS : MeasurableSet S) :
    SchwartzMap (Space n) ℂ →ₗ[ℝ] SchwartzMap (Space n) ℂ →ₗ[ℝ] ℂ := by
  let P (f g : SchwartzMap (Space n) ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
    (𝓕 f) (𝓕⁻ g)
  have hi (f g : SchwartzMap (Space n) ℂ) : IntegrableOn (fun x ↦ (𝓕 f) x * (𝓕⁻ g) x) S :=
    (P f g).integrable.integrableOn
  refine LinearMap.mk₂ ℝ (pairing S) ?_ ?_ ?_ ?_
  · intro f₁ f₂ g
    simp only [pairing_as_integral hS, FourierTransform.fourier_add, add_apply,
      add_mul, integral_add (hi f₁ g) (hi f₂ g)]
  · intro a f g
    simp only [pairing_as_integral hS, FourierTransform.fourier_smul, smul_apply,
      smul_mul_assoc, integral_smul]
  · intro f g₁ g₂
    simp only [pairing_as_integral hS, FourierTransform.fourierInv_add, add_apply,
      mul_add, integral_add (hi f g₁) (hi f g₂)]
  · intro a f g
    simp only [pairing_as_integral hS, FourierTransform.fourierInv_smul, smul_apply,
      mul_smul_comm, integral_smul]

-- The same independent signs are used on the two modulated sums. Taking the mean removes
-- every off-diagonal term before the limit, without any separation assumption on the normals.
private theorem signed_tangent_limit {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Space n)
    (hv : ∀ i, ‖v i‖ = 1) (f g : ι → SchwartzMap (Space n) ℂ) :
    Tendsto (fun k : ℕ ↦ ∑ σ : ι → Bool, pairing (Metric.ball 0 (k : ℝ))
      (signed σ fun j ↦ modIn ((k : ℝ) • v j) (f j))
      (signed σ fun j ↦ modOut ((k : ℝ) • v j) (g j))) atTop
      (𝓝 ((Fintype.card (ι → Bool) : ℝ) • ∑ j, pairing {ξ | ⟪ξ, v j⟫ < 0} (f j) (g j))) := by
  have he (k : ℕ) := sum_signed_bilin
    (form (Metric.ball 0 (k : ℝ)) Metric.isOpen_ball.measurableSet)
    (fun j ↦ modIn ((k : ℝ) • v j) (f j)) (fun j ↦ modOut ((k : ℝ) • v j) (g j))
  change ∀ k : ℕ, (∑ σ : ι → Bool, pairing _ _ _) = _ at he
  simp_rw [he]
  exact (tendsto_finsetSum _ fun j _ ↦ pairing_tangent_limit (v j) (hv j) (f j) (g j)).const_smul _

private abbrev BilinBound (n : ℕ) (p q : ℝ≥0∞) (C : ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ f g : SchwartzMap (Space n) ℂ,
    ‖pairing (Metric.ball 0 r) f g‖ ≤ C * ‖f.toLp p‖ * ‖g.toLp q‖

private theorem bilin_of_ball {n : ℕ} {p q C : ℝ≥0∞} [ENNReal.HolderTriple p q 1]
    (hC : C ≠ ∞) (h : BallBound n p C) : BilinBound n p q C.toReal := by
  intro r hr f g
  have hfin := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (f.eLpNorm_lt_top p).ne)
    (g.eLpNorm_lt_top q).ne
  simpa only [SchwartzMap.norm_toLp, ENNReal.toReal_mul, toReal_eNorm] using
    ENNReal.toReal_mono hfin (radius_pair_bound (q := q) h hr f g)

private theorem bilin_swap {n : ℕ} {p q : ℝ≥0∞} {C : ℝ} (h : BilinBound n p q C) :
    BilinBound n q p C := by
  intro r hr f g
  have hi (u : SchwartzMap (Space n) ℂ) : Integrable
      ((Metric.ball (0 : Space n) r).indicator (𝓕 (u : Space n → ℂ))) :=
    (𝓕 u).integrable.indicator Metric.isOpen_ball.measurableSet
  have he : pairing (Metric.ball 0 r) f g = pairing (Metric.ball 0 r) g f := by
    rw [pairing, pairing, ← inverse_pair (hi f) g.integrable, ← inverse_pair (hi g) f.integrable]
    exact ball_pair_symmetric r f g
  rw [he, mul_right_comm C]
  exact h r hr g f

private theorem sign_abs {ι : Type*} (σ : ι → Bool) (i : ι) : |signAt σ i| = 1 := by
  cases h : σ i <;> simp [signAt, h]

private theorem signed_disjoint_norm {ι : Type*} [Fintype ι] {n : ℕ}
    (g : ι → SchwartzMap (Space n) ℂ)
    (hg : Pairwise fun i j ↦ Disjoint (Function.support ⇑(g i)) (Function.support ⇑(g j)))
    (a : ι → Space n) (σ : ι → Bool) (x : Space n) :
    ‖signed σ (fun j ↦ modOut (a j) (g j)) x‖ = ‖(∑ j, g j) x‖ := by
  classical
  have hz (j : ι) (hj : g j x = 0) : modOut (a j) (g j) x = 0 := norm_eq_zero.mp (by
    rw [norm_modOut, hj, norm_zero])
  simp only [signed, sum_apply, smul_apply]
  by_cases h : ∃ i, g i x ≠ 0
  · obtain ⟨i, hi⟩ := h
    have h0 (j : ι) (hj : j ≠ i) : g j x = 0 := by
      by_contra hn
      exact Set.disjoint_left.mp (hg hj) hn hi
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hz _ (h0 _ hj), smul_zero]) (by simp),
      Finset.sum_eq_single i (fun j _ hj ↦ h0 j hj) (by simp), norm_smul, Real.norm_eq_abs,
      sign_abs, one_mul, norm_modOut]
  · have h0 (j : ι) : g j x = 0 := not_not.mp (fun hj ↦ h ⟨j, hj⟩)
    simp [h0, fun j ↦ hz j (h0 j)]

private theorem sum_norm_signed_le {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (u : ι → X) {A : ℝ} (hA : 0 ≤ A)
    (h : ∑ j, ‖u j‖ ^ 2 ≤ A ^ 2) :
    (∑ σ : ι → Bool, ‖signed σ u‖) ≤ (Fintype.card (ι → Bool) : ℝ) * A := by
  let N : ℝ := Fintype.card (ι → Bool)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι → Bool ↦ (1 : ℝ))
    (fun σ ↦ ‖signed σ u‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sum_signed_sq] at hcs
  apply (sq_le_sq₀ (by positivity) (mul_nonneg hN hA)).mp
  exact hcs.trans (show N * (N * ∑ j, ‖u j‖ ^ 2) ≤ (N * A) ^ 2 by
    rw [mul_pow, sq N, mul_assoc]
    gcongr)

set_option maxHeartbeats 800000 in
-- The norm comparison uses both the Schwartz and the Hilbert-space realizations of each sum.
private theorem signed_packed_le {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {p : ℝ≥0∞} (hp : p ≤ 2) (he : 0 ≤ 1 / p.toReal - 1 / 2) {S : Set (Space n)}
    (hS : MeasurableSet S) (hfin : volume S ≠ ∞) (u : ι → SchwartzMap (Space n) ℂ)
    (hu : ∀ j, Function.support ⇑(u j) ⊆ S) (a : ι → Space n) {A : ℝ} (hA : 0 ≤ A)
    (henergy : ∑ j, ‖(u j).toLp 2‖ ^ 2 ≤ A ^ 2) :
    (∑ σ : ι → Bool, ‖(signed σ fun j ↦ modIn (a j) (u j)).toLp p‖) ≤
      (Fintype.card (ι → Bool) : ℝ) * A * (volume S).toReal ^ (1 / p.toReal - 1 / 2) := by
  let U j := modIn (a j) (u j)
  have hsup (σ : ι → Bool) : Function.support ⇑(signed σ U) ⊆ S := by
    intro x hx
    by_contra hnot
    have h0 (j : ι) : U j x = 0 := norm_eq_zero.mp (by
      rw [show ‖U j x‖ = _ from norm_modIn _ _ _,
        Function.notMem_support.mp (fun hxj ↦ hnot (hu j hxj)),
        norm_zero])
    exact hx (by simp [signed, sum_apply, smul_apply, h0])
  let L : SchwartzMap (Space n) ℂ →L[ℝ] Lp ℂ 2 volume := SchwartzMap.toLpCLM ℝ ℂ 2 volume
  have hL (σ : ι → Bool) : (signed σ U).toLp 2 = signed σ (fun j ↦ L (U j)) := by
    change L (signed σ U) = _
    simp only [signed, map_sum, map_smul]
  have hnorm (j : ι) : ‖L (U j)‖ = ‖(u j).toLp 2‖ := by
    simp only [L, SchwartzMap.toLpCLM_apply, SchwartzMap.norm_toLp]
    apply congrArg ENNReal.toReal
    exact eLpNorm_congr_norm_ae (U j).continuous.aestronglyMeasurable
      (u j).continuous.aestronglyMeasurable (.of_forall (norm_modIn _ _))
  let d := 1 / p.toReal - 1 / 2
  have hcomp (σ : ι → Bool) : ‖(signed σ U).toLp p‖ ≤
      ‖(signed σ U).toLp 2‖ * (volume S).toReal ^ d := by
    have h' := supported_norm_le (μ := volume) hp hS
      (signed σ U).continuous.aestronglyMeasurable (hsup σ)
    have ht := ENNReal.mul_ne_top ((signed σ U).eLpNorm_lt_top 2).ne
      (ENNReal.rpow_ne_top_of_nonneg he hfin)
    simpa only [SchwartzMap.norm_toLp, ENNReal.toReal_mul, ENNReal.toReal_rpow] using
      ENNReal.toReal_mono ht h'
  refine (Finset.sum_le_sum fun σ _ ↦ hcomp σ).trans ?_
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  simp_rw [hL]
  exact sum_norm_signed_le _ hA (by simp only [hnorm]; exact henergy)

-- Factoring out the common norm is a scalar estimate on a finite family.
private theorem sum_pair_le {ι : Type*} [Fintype ι] (z : ι → ℂ) (b d : ι → ℝ) (C B M : ℝ)
    (hK : 0 ≤ C * B) (hF : (∑ i, b i) ≤ M) (hG : ∀ i, d i = B)
    (h : ∀ i, ‖z i‖ ≤ C * b i * d i) : ‖∑ i, z i‖ ≤ C * B * M := by
  have hz (i : ι) : ‖z i‖ ≤ C * B * b i := by
    have h' := h i
    rwa [hG i, mul_right_comm C] at h'
  calc
    ‖∑ i, z i‖ ≤ ∑ i, ‖z i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (C * B) * b i := Finset.sum_le_sum fun i _ ↦ hz i
    _ = (C * B) * ∑ i, b i := (Finset.mul_sum Finset.univ b (C * B)).symm
    _ ≤ (C * B) * M := mul_le_mul_of_nonneg_left hF hK

private theorem disjoint_mod_toLp {n : ℕ} {ι : Type*} [Fintype ι] (q : ℝ≥0∞)
    (g : ι → SchwartzMap (Space n) ℂ) (a : ι → Space n) (σ : ι → Bool)
    (hg : Pairwise fun i j ↦ Disjoint (Function.support ⇑(g i)) (Function.support ⇑(g j))) :
    ‖(signed σ fun j ↦ modOut (a j) (g j)).toLp q‖ = ‖(∑ j, g j).toLp q‖ := by
  let G := signed σ fun j ↦ modOut (a j) (g j)
  simp only [SchwartzMap.norm_toLp]
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_norm_ae G.continuous.aestronglyMeasurable
    (∑ j, g j).continuous.aestronglyMeasurable (.of_forall (signed_disjoint_norm g hg a σ))

set_option maxHeartbeats 6400000 in
-- The limit and the finite-radius estimate compare two presentations of both modulated sums.
private theorem meyer_disjoint {ι : Type*} [Fintype ι] {n : ℕ}
    {p q : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C) (h : BilinBound n p q C) (hp : p ≤ 2)
    (he : 0 ≤ 1 / p.toReal - 1 / 2) {S : Set (Space n)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ∞) (v : ι → Space n) (hv : ∀ j, ‖v j‖ = 1)
    (f g : ι → SchwartzMap (Space n) ℂ) (hf : ∀ j, Function.support ⇑(f j) ⊆ S)
    (hg : Pairwise fun i j ↦ Disjoint (Function.support ⇑(g i)) (Function.support ⇑(g j)))
    {A : ℝ} (hA : 0 ≤ A) (henergy : ∑ j, ‖(f j).toLp 2‖ ^ 2 ≤ A ^ 2) :
    ‖∑ j, pairing {ξ | ⟪ξ, v j⟫ < 0} (f j) (g j)‖ ≤
      C * ‖(∑ j, g j).toLp q‖ * (A * (volume S).toReal ^ (1 / p.toReal - 1 / 2)) := by
  classical
  let N : ℝ := Fintype.card (ι → Bool)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let D := (volume S).toReal ^ (1 / p.toReal - 1 / 2)
  let B : ℝ := ‖(∑ j, g j).toLp q (volume : Measure (Space n))‖
  have hB : 0 ≤ B := by
    dsimp only [B]
    rw [SchwartzMap.norm_toLp]
    exact ENNReal.toReal_nonneg
  have hK : 0 ≤ C * B := mul_nonneg hC hB
  let T (k : ℕ) := ∑ σ : ι → Bool, pairing (Metric.ball 0 (k : ℝ))
    (signed σ fun j ↦ modIn ((k : ℝ) • v j) (f j))
    (signed σ fun j ↦ modOut ((k : ℝ) • v j) (g j))
  let z := ∑ j, pairing {ξ | ⟪ξ, v j⟫ < 0} (f j) (g j)
  have hh : Tendsto T atTop (𝓝 (N • z)) := signed_tangent_limit v hv f g
  have hu : ∀ᶠ k in atTop, ‖T k‖ ≤ N * ((C * B) * (A * D)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    let a (j : ι) := (k : ℝ) • v j
    let F (σ : ι → Bool) := signed σ fun j ↦ modIn (a j) (f j)
    let G (σ : ι → Bool) := signed σ fun j ↦ modOut (a j) (g j)
    let b (σ : ι → Bool) : ℝ := ‖(F σ).toLp p volume‖
    let d (σ : ι → Bool) : ℝ := ‖(G σ).toLp q volume‖
    let t (σ : ι → Bool) : ℂ := pairing (Metric.ball 0 (k : ℝ)) (F σ) (G σ)
    have hF : (∑ σ : ι → Bool, b σ) ≤ N * A * D :=
      signed_packed_le hp he hS hfin f hf a hA henergy
    have hG (σ : ι → Bool) : d σ = B := disjoint_mod_toLp q g a σ hg
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hterm (σ : ι → Bool) : ‖t σ‖ ≤ C * b σ * d σ := h (k : ℝ) hk' (F σ) (G σ)
    have hb := @sum_pair_le (ι → Bool) inferInstance t b d C B (N * A * D) hK hF hG hterm
    have heq : (C * B) * (N * A * D) = N * ((C * B) * (A * D)) := by ring
    exact hb.trans_eq heq
  have result : ‖N • z‖ ≤ N * ((C * B) * (A * D)) := le_of_tendsto hh.norm hu
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN] at result
  exact (mul_le_mul_iff_right₀ hN).mp result

/-! ## Tensor tests in shear coordinates -/

private theorem char_sum {ι : Type*} (s : Finset ι) (t : ι → ℝ) :
    (Real.fourierChar (∑ j ∈ s, t j) : ℂ) = ∏ j ∈ s, (Real.fourierChar (t j) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, AddChar.map_add_eq_mul, ih]

private theorem inv_tensor {n : ℕ} (A : Space n ≃L[ℝ] (Fin n → ℝ))
    (hA : MeasurePreserving A) (f : Fin n → ℝ → ℂ) (x : Space n) (y : Fin n → ℝ)
    (hxy : ∀ z : Space n, ⟪z, x⟫ = ∑ j, A z j * y j) :
    𝓕⁻ (fun z ↦ ∏ j, f j (A z j)) x = ∏ j, 𝓕⁻ (f j) (y j) := by
  let F j (t : ℝ) := (Real.fourierChar (t * y j) : ℂ) * f j t
  calc
    _ = ∫ z : Space n, ∏ j, F j (A z j) := by
      rw [Real.fourierInv_eq]
      apply integral_congr_ae (.of_forall fun z ↦ ?_)
      rw [hxy, Circle.smul_def, smul_eq_mul, char_sum, ← Finset.prod_mul_distrib]
    _ = ∫ z : Fin n → ℝ, ∏ j, F j (z j) :=
      hA.integral_comp A.toHomeomorph.measurableEmbedding (fun z : Fin n → ℝ ↦ ∏ j, F j (z j))
    _ = ∏ j, ∫ t, F j t := integral_fintype_prod_volume_eq_prod F
    _ = _ := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [F, Real.fourierInv_eq, RCLike.inner_apply, Circle.smul_def, mul_comm]

private theorem fwd_tensor {n : ℕ} (A : Space n ≃L[ℝ] (Fin n → ℝ))
    (hA : MeasurePreserving A) (f : Fin n → ℝ → ℂ) (x : Space n) (y : Fin n → ℝ)
    (hxy : ∀ z : Space n, ⟪z, x⟫ = ∑ j, A z j * y j) :
    𝓕 (fun z ↦ ∏ j, f j (A z j)) x = ∏ j, 𝓕 (f j) (y j) := by
  have hx (z : Space n) : ⟪z, -x⟫ = ∑ j, A z j * (-y j) := by simp [hxy]
  simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using inv_tensor A hA f (-x) _ hx

private theorem halfspace_tensor {n : ℕ} (i : Fin n) (A Q : Space n ≃L[ℝ] (Fin n → ℝ))
    (hA : MeasurePreserving A) (hQ : MeasurePreserving Q)
    (hAQ : ∀ z ξ : Space n, ⟪z, ξ⟫ = ∑ j, A z j * Q ξ j)
    (f : Fin n → SchwartzMap ℝ ℂ) (x : Space n) :
    𝓕⁻ ({ξ : Space n | Q ξ i < 0}.indicator (𝓕 (fun z ↦ ∏ j, f j (A z j)))) x =
      ∏ j, (if j = i then 𝓕⁻ ((Iio (0 : ℝ)).indicator (𝓕 (f j : ℝ → ℂ))) (A x j)
        else f j (A x j)) := by
  let F j (t : ℝ) := if j = i then (Iio 0).indicator (𝓕 (f j : ℝ → ℂ)) t else 𝓕 (f j : ℝ → ℂ) t
  have hF (ξ : Space n) : {ξ : Space n | Q ξ i < 0}.indicator (𝓕 (fun z ↦ ∏ j, f j (A z j))) ξ =
      ∏ j, F j (Q ξ j) := by
    by_cases h : Q ξ i < 0
    · rw [indicator_of_mem h, fwd_tensor A hA (fun j ↦ (f j : ℝ → ℂ)) ξ _ (hAQ · ξ)]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i <;> simp_all [F]
    · rw [indicator_of_notMem h, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [F, h])]
  rw [funext hF, inv_tensor Q hQ F x (A x) (fun z ↦ by rw [real_inner_comm, hAQ]; simp [mul_comm])]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i
  · simp [F, hj]
  · simp only [F, hj, ↓reduceIte]
    exact congrFun ((f j).continuous.fourierInv_fourier_eq (f j).integrable (𝓕 (f j)).integrable) _

private noncomputable def shear {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x ↦ x + Pi.single i (c * x j)
    invFun := fun y ↦ y - Pi.single i (c * y j)
    left_inv := by intro x; simp [Pi.add_apply, Pi.single_eq_of_ne hij.symm]
    right_inv := by intro y; simp [Pi.sub_apply, Pi.single_eq_of_ne hij.symm]
    map_add' := by intro x y; simp [Pi.add_apply, mul_add, Pi.single_add, add_add_add_comm]
    map_smul' := by intro r x; ext k; by_cases hk : k = i <;> simp [hk, mul_add, mul_left_comm] }

private theorem shear_preserving {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ) :
    MeasurePreserving (shear i j hij c) := by
  let T : Matrix.TransvectionStruct (Fin n) ℝ := ⟨i, j, hij, c⟩
  have he : ⇑(shear i j hij c) = ⇑(Matrix.toLin' T.toMatrix) := by
    funext x
    change x + Pi.single i (c * x j) = Matrix.toLin' (Matrix.transvection i j c) x
    suffices Pi.single i (c * x j) = (c * x j) • Pi.single i (1 : ℝ) by
      simpa [Matrix.transvection, Matrix.toLin'_apply, Matrix.single_mulVec_eq] using this
    ext k
    by_cases h : k = i <;> simp [h]
  rw [he]
  exact Real.volume_preserving_transvectionStruct T

private noncomputable abbrev chart {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).trans (shear i j hij c)

private theorem chart_preserving {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ) :
    MeasurePreserving (chart i j hij c) :=
  (shear_preserving i j hij c).comp (PiLp.volume_preserving_ofLp _)

private theorem chart_dual {n : ℕ} (i j : Fin n) (hij : i ≠ j) (s : ℝ) (x ξ : Space n) :
    ⟪x, ξ⟫ = ∑ k, chart i j hij (-s) x k * chart j i hij.symm s ξ k := by
  change ⟪x, ξ⟫ = (WithLp.ofLp x + Pi.single i (-s * x j)) ⬝ᵥ
    (WithLp.ofLp ξ + Pi.single j (s * ξ i))
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [dotProduct_single, single_dotProduct]
  have he : ⟪x, ξ⟫ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp ξ := by
    simp [PiLp.inner_apply, dotProduct, RCLike.inner_apply, mul_comm]
  rw [he]
  change _ = (_ + x j * (s * ξ i)) + ((-s * x j) * ξ i + _)
  simp only [Pi.single_eq_of_ne (Ne.symm hij), zero_mul, add_zero]
  ring

private theorem tensor_pair {n : ℕ} (i : Fin n) (A Q : Space n ≃L[ℝ] (Fin n → ℝ))
    (hA : MeasurePreserving A) (hQ : MeasurePreserving Q)
    (hAQ : ∀ z ξ : Space n, ⟪z, ξ⟫ = ∑ j, A z j * Q ξ j)
    (u w : Fin n → SchwartzMap ℝ ℂ) (f g : SchwartzMap (Space n) ℂ)
    (hf : ∀ z, f z = ∏ j, u j (A z j)) (hg : ∀ z, g z = ∏ j, w j (A z j)) :
    pairing {ξ : Space n | Q ξ i < 0} f g = ∏ j, ∫ t,
      (if j = i then 𝓕⁻ ((Iio (0 : ℝ)).indicator (𝓕 (u j : ℝ → ℂ))) t else u j t) * w j t := by
  let H := {ξ : Space n | Q ξ i < 0}
  have hH : MeasurableSet H := (isOpen_lt ((continuous_apply _).comp Q.continuous)
    continuous_const).measurableSet
  have hi : Integrable (H.indicator (𝓕 (f : Space n → ℂ))) := (𝓕 f).integrable.indicator hH
  let F (j : Fin n) (t : ℝ) :=
    (if j = i then 𝓕⁻ ((Iio (0 : ℝ)).indicator (𝓕 (u j : ℝ → ℂ))) t else u j t) * w j t
  change pairing H f g = _
  rw [pairing, ← inverse_pair hi g.integrable, funext hf]
  calc
    _ = ∫ z : Space n, ∏ j, F j (A z j) := by
      apply integral_congr_ae (.of_forall fun z ↦ ?_)
      rw [show 𝓕⁻ (H.indicator (𝓕 (fun x ↦ ∏ j, u j (A x j)))) z = _ from
        halfspace_tensor i A Q hA hQ hAQ u z, hg, ← Finset.prod_mul_distrib]
    _ = ∫ z : Fin n → ℝ, ∏ j, F j (z j) :=
      hA.integral_comp A.toHomeomorph.measurableEmbedding (fun z : Fin n → ℝ ↦ ∏ j, F j (z j))
    _ = _ := integral_fintype_prod_volume_eq_prod F

private theorem halfline_Iio_eq (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    𝓕⁻ ((Iio (0 : ℝ)).indicator (𝓕 (f : ℝ → ℂ))) x =
      𝓕⁻ ((Iic (0 : ℝ)).indicator (𝓕 (f : ℝ → ℂ))) x := by
  simp only [Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  by_cases h : t < 0
  · simp [h, h.le]
  · simp [h, not_le.mpr (lt_of_le_of_ne (not_lt.mp h) (Ne.symm ht))]

private noncomputable def coreBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private noncomputable def bumpTest : SchwartzMap ℝ ℂ :=
  (coreBump.hasCompactSupport.comp_left (g := Complex.ofRealCLM) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp coreBump.contDiff)

private theorem bump_support : Function.support ⇑bumpTest ⊆ Ioo (0 : ℝ) 1 := by
  intro t ht
  have ht' : coreBump t ≠ 0 := fun hz ↦ ht (by change (coreBump t : ℂ) = 0; simp [hz])
  change t ∈ Function.support (coreBump : ℝ → ℝ) at ht'
  rw [coreBump.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at ht'
  change -(1 / 4 : ℝ) < t - 1 / 2 ∧ t - 1 / 2 < 1 / 4 at ht'
  constructor <;> linarith [ht'.1, ht'.2]

-- The negative imaginary part, rather than the modulus, adds over the leaves.
private theorem pair_bump_positive : 0 < -(∫ x, 𝓕⁻ ((Iio (0 : ℝ)).indicator
    (𝓕 (bumpTest : ℝ → ℂ))) x * bumpTest (x - 2)).im := by
  let P := 𝓕⁻ ((Iio (0 : ℝ)).indicator (𝓕 (bumpTest : ℝ → ℂ)))
  let M := ∫ t, coreBump t
  have hM : 0 < M := coreBump.integral_pos
  have hi : Integrable ((Iio (0 : ℝ)).indicator (𝓕 (bumpTest : ℝ → ℂ))) :=
    (𝓕 bumpTest).integrable.indicator measurableSet_Iio
  have hiP : Integrable (fun x : ℝ ↦ P x * bumpTest (x - 2)) := by
    apply (bumpTest.compSubConstCLM ℂ 2).integrable.bdd_mul
    · apply Continuous.aestronglyMeasurable
      have hc : Continuous (𝓕 ((Iio (0 : ℝ)).indicator (𝓕 (bumpTest : ℝ → ℂ)))) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) hi
      simpa only [← Real.fourierInv_eq_fourier_neg, Function.comp_def] using hc.comp continuous_neg
    · exact .of_forall fun x ↦ by
        rw [show P x = _ from Real.fourierInv_eq_fourier_neg _ x]
        exact Real.norm_fourier_le_integral_norm _ _
  have hiR : Integrable (fun x : ℝ ↦ coreBump (x - 2)) := by
    exact ((measurePreserving_add_right volume (-2 : ℝ)).integrable_comp_emb
      (Homeomorph.addRight (-2 : ℝ)).measurableEmbedding).2 coreBump.integrable
  have hmono (x : ℝ) : M / (6 * Real.pi) * coreBump (x - 2) ≤ -(P x * bumpTest (x - 2)).im := by
    by_cases h : coreBump (x - 2) = 0
    · change _ ≤ -(P x * (coreBump (x - 2) : ℂ)).im
      simp [h]
    have hx := bump_support (show x - 2 ∈ Function.support ⇑bumpTest from
      Complex.ofReal_ne_zero.mpr h)
    have hx' : x ∈ Icc (2 : ℝ) 3 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨a, ha, he⟩ := halfline_shift_value bumpTest coreBump coreBump.integrable
      (fun _ ↦ rfl) coreBump.nonneg' (bump_support.trans Ioo_subset_Icc_self) hx'
    change _ ≤ -(P x * (coreBump (x - 2) : ℂ)).im
    rw [show P x = _ from halfline_Iio_eq bumpTest x, he]
    simpa [Complex.mul_im, Complex.mul_re] using mul_le_mul_of_nonneg_right ha coreBump.nonneg
  have hle := integral_mono (hiR.const_mul (M / (6 * Real.pi))) hiP.im.neg hmono
  have hshift : (∫ x : ℝ, coreBump (x - 2)) = M := integral_add_right_eq_self coreBump (-2)
  have him : (∫ x, (P x * bumpTest (x - 2)).im) = (∫ x, P x * bumpTest (x - 2)).im :=
    Complex.imCLM.integral_comp_comm hiP
  change (∫ x : ℝ, M / (6 * Real.pi) * coreBump (x - 2)) ≤
    ∫ x : ℝ, -(P x * bumpTest (x - 2)).im at hle
  rw [integral_const_mul, hshift, integral_neg, him] at hle
  exact (mul_pos (div_pos hM (by positivity)) hM).trans_le hle

private noncomputable def scaledProfile (δ b : ℝ) (hδ : 0 < δ) : SchwartzMap ℝ ℂ := by
  let f (x : ℝ) := bumpTest ((x - b) / δ)
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_Icc (a := b) (b := b + δ)) fun x hx ↦ ?_
    by_contra hn
    have hi := bump_support (show (x - b) / δ ∈ Function.support ⇑bumpTest from hn)
    exact hx ⟨by linarith [(div_pos_iff_of_pos_right hδ).mp hi.1],
      by linarith [(div_lt_iff₀ hδ).mp hi.2]⟩
  exact hc.toSchwartzMap (bumpTest.smooth ⊤ |>.comp (by fun_prop :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x - b) / δ)))

private theorem profile_integral_sq {δ : ℝ} (b : ℝ) (hδ : 0 < δ) :
    (∫ t, scaledProfile δ b hδ t * scaledProfile δ b hδ t) =
      δ • (∫ t, bumpTest t * bumpTest t) := by
  let U (t : ℝ) := bumpTest t * bumpTest t
  have he (t : ℝ) : scaledProfile δ b hδ t * scaledProfile δ b hδ t = U (δ⁻¹ * (t - b)) := by
    change U ((t - b) / δ) = _
    rw [div_eq_inv_mul]
  simp_rw [he]
  rw [show (∫ t, U (δ⁻¹ * (t - b))) = ∫ t, U (δ⁻¹ * t) from
    integral_add_right_eq_self (fun t : ℝ ↦ U (δ⁻¹ * t)) (-b),
    Measure.integral_comp_inv_mul_left, abs_of_pos hδ]

private noncomputable def tensorTest {n : ℕ} (A : Space n ≃L[ℝ] (Fin n → ℝ))
    (f : Fin n → SchwartzMap ℝ ℂ) (hf : ∀ j, HasCompactSupport ⇑(f j)) :
    SchwartzMap (Space n) ℂ := by
  let F (t : Fin n → ℝ) := ∏ j, f j (t j)
  have hc : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_univ_pi hf) fun t ht ↦ ?_
    by_contra h
    apply ht
    intro j _
    apply subset_tsupport
    exact fun hj ↦ h (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_prod fun j _ ↦
    ((f j).smooth ⊤).comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j)
  exact SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (hc.toSchwartzMap hF)

private noncomputable def profiles (k : ℕ) (l b δ : ℝ) (hδ : 0 < δ) :
    Fin (k + 2) → SchwartzMap ℝ ℂ :=
  Fin.cons (bumpTest.compSubConstCLM ℂ l) (Fin.cons (scaledProfile δ b hδ) fun _ ↦ bumpTest)

private theorem profiles_compact (k : ℕ) (l b δ : ℝ) (hδ : 0 < δ) (j : Fin (k + 2)) :
    HasCompactSupport ⇑(profiles k l b δ hδ j) := by
  have hb : HasCompactSupport ⇑bumpTest :=
    coreBump.hasCompactSupport.comp_left (g := Complex.ofRealCLM) (by simp)
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun _ ↦ ?_) j) j
  · exact hb.comp_homeomorph (Homeomorph.subRight l)
  · refine HasCompactSupport.intro (isCompact_Icc (a := b) (b := b + δ)) fun x hx ↦ ?_
    by_contra hn
    have hi := bump_support (show (x - b) / δ ∈ Function.support ⇑bumpTest from hn)
    exact hx ⟨by linarith [(div_pos_iff_of_pos_right hδ).mp hi.1],
      by linarith [(div_lt_iff₀ hδ).mp hi.2]⟩
  · exact hb

private noncomputable def stripTest (k : ℕ) (s l b δ : ℝ) (hδ : 0 < δ) :
    SchwartzMap (Space (k + 2)) ℂ :=
  tensorTest (chart 1 0 (by simp) (-s)) (profiles k l b δ hδ)
    (profiles_compact k l b δ hδ)

private theorem strip_pair (k : ℕ) (s b δ : ℝ) (hδ : 0 < δ) :
    pairing {ξ : Space (k + 2) | ξ 0 + s * ξ 1 < 0}
      (stripTest k s 0 b δ hδ) (stripTest k s 2 b δ hδ) =
      (∫ x, 𝓕⁻ ((Iio (0 : ℝ)).indicator (𝓕 (bumpTest : ℝ → ℂ))) x * bumpTest (x - 2)) *
        ((δ • (∫ x, bumpTest x * bumpTest x)) * (∫ x, bumpTest x * bumpTest x) ^ k) := by
  have h10 : (1 : Fin (k + 2)) ≠ 0 := by simp
  let A := chart 1 0 h10 (-s)
  let Q := chart 0 1 h10.symm s
  have he (ξ : Space (k + 2)) : Q ξ 0 = ξ 0 + s * ξ 1 := by
    change ξ 0 + (Pi.single (0 : Fin (k + 2)) (s * ξ 1) : Fin (k + 2) → ℝ) 0 = _
    simp
  have h := tensor_pair 0 A Q (chart_preserving ..) (chart_preserving ..) (chart_dual 1 0 h10 s)
    (profiles k 0 b δ hδ) (profiles k 2 b δ hδ) (stripTest k s 0 b δ hδ)
    (stripTest k s 2 b δ hδ) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simpa [he, Fin.prod_univ_succ, profiles, profile_integral_sq] using h

private theorem pairwise_null_of_union_eq {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) (T : ι → Set E) (hm : ∀ j, MeasurableSet (T j))
    (he : μ (⋃ j, T j) = ∑ j, μ (T j)) (hf : μ (⋃ j, T j) ≠ ∞) :
    Pairwise fun i j ↦ μ (T i ∩ T j) = 0 := by
  classical
  intro i j hij
  let J := Finset.univ.erase j
  let B := ⋃ a ∈ J, T a
  have hi : T i ⊆ B := subset_iUnion_of_subset i (subset_iUnion_of_subset
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) Subset.rfl)
  have hb : (⋃ a, T a) = B ∪ T j := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      by_cases h : a = j
      · exact Or.inr (h ▸ ha)
      · exact Or.inl (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨Finset.mem_erase.2 ⟨h, by simp⟩, ha⟩⟩)
    · rintro (h | h)
      · obtain ⟨a, ha⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨a, (mem_iUnion.mp ha).choose_spec⟩
      · exact mem_iUnion.mpr ⟨j, h⟩
  have addle : μ (⋃ a, T a) + μ (T i ∩ T j) ≤ μ (⋃ a, T a) + 0 := calc
    _ ≤ μ (B ∪ T j) + μ (B ∩ T j) := add_le_add (le_of_eq (congrArg μ hb))
      (measure_mono (inter_subset_inter hi Subset.rfl))
    _ = μ B + μ (T j) := measure_union_add_inter _ (hm j)
    _ ≤ (∑ a ∈ J, μ (T a)) + μ (T j) := add_le_add (measure_biUnion_finset_le J T) le_rfl
    _ = _ := by rw [add_zero, he]; exact Finset.sum_erase_add _ _ (Finset.mem_univ j)
  exact le_antisymm ((ENNReal.add_le_add_iff_left hf).mp addle) bot_le

private theorem far_interiors {ι : Type*} [Fintype ι] (a : ι → ℝ) {δ : ℝ}
    (hc : (Fintype.card ι : ℝ) * δ = 1)
    (hm : volume (⋃ j, Ico (a j) (a j + δ)) = 1) :
    Pairwise fun i j ↦ Disjoint (Ioo (a i) (a i + δ)) (Ioo (a j) (a j + δ)) := by
  have he : volume (⋃ j, Ico (a j) (a j + δ)) = ∑ j, volume (Ico (a j) (a j + δ)) := by
    rw [hm]
    simp only [Real.volume_Ico, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    simpa [ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card ι))] using
      congrArg ENNReal.ofReal hc.symm
  have hnull := pairwise_null_of_union_eq volume (fun j ↦ Ico (a j) (a j + δ))
    (fun _ ↦ measurableSet_Ico) he (by simp [hm])
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj ↦ ?_
  have hpos := (isOpen_Ioo.inter isOpen_Ioo).measure_pos volume (show
    (Ioo (a i) (a i + δ) ∩ Ioo (a j) (a j + δ)).Nonempty from ⟨x, hi, hj⟩)
  exact (hpos.trans_le (measure_mono
    (inter_subset_inter Ioo_subset_Ico_self Ioo_subset_Ico_self))).ne' (hnull hij)

private def splitPlane (k : ℕ) (x : Space (k + 2)) : (ℝ × ℝ) × (Fin k → ℝ) :=
  ((x 0, x 1), fun j ↦ x j.succ.succ)

private theorem splitPlane_preserving (k : ℕ) : MeasurePreserving (splitPlane k) := by
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) 0
  let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have h₁ : MeasurePreserving e₁ := volume_preserving_piFinSuccAbove _ _
  have h₂ : MeasurePreserving e₂ := volume_preserving_piFinSuccAbove _ _
  have ha : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (ℝ × ℝ) × (Fin k → ℝ) ≃ᵐ ℝ × ℝ × (Fin k → ℝ)).symm := volume_preserving_prodAssoc.symm
  have hm := ha.comp (((MeasurePreserving.id (volume : Measure ℝ)).prod h₂).comp
    (h₁.comp (PiLp.volume_preserving_ofLp _)))
  convert hm using 1
  funext x
  ext j <;> simp [splitPlane, e₁, e₂, MeasurableEquiv.prodAssoc, Fin.tail]

private def prism (k : ℕ) (E : Set (ℝ × ℝ)) : Set (Space (k + 2)) :=
  splitPlane k ⁻¹' (E ×ˢ univ.pi fun _ ↦ Icc (0 : ℝ) 1)

private theorem prism_volume (k : ℕ) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    MeasurableSet (prism k E) ∧ volume (prism k E) = volume E := by
  have hm : MeasurableSet (univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 1) :=
    .pi countable_univ fun _ _ ↦ measurableSet_Icc
  refine ⟨(hE.prod hm).preimage (splitPlane_preserving k).measurable, ?_⟩
  rw [prism, (splitPlane_preserving k).measure_preimage (hE.prod hm).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi]
  simp [Real.volume_Icc]

private theorem normal_exists (k : ℕ) (s : ℝ) : ∃ v : Space (k + 2), ‖v‖ = 1 ∧
    {ξ | ⟪ξ, v⟫ < 0} = {ξ : Space (k + 2) | ξ 0 + s * ξ 1 < 0} := by
  let u : Space (k + 2) := EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 s
  have hu : u ≠ 0 := by
    intro h
    have hh := congrArg (fun x : Space (k + 2) ↦ x 0) h
    simp [u] at hh
  refine ⟨‖u‖⁻¹ • u, by simp [norm_smul, hu], ?_⟩
  ext ξ
  simp only [Set.mem_ofPred_eq, real_inner_smul_right, u, inner_add_right,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hpos := inv_pos.mpr (norm_pos_iff.mpr hu)
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hpos (b := ξ 0 + s * ξ 1) (c := 0))

private theorem strip_apply (k : ℕ) (s l b δ : ℝ) (hδ : 0 < δ) (x : Space (k + 2)) :
    stripTest k s l b δ hδ x = bumpTest (x 0 - l) *
      (bumpTest ((x 1 - s * x 0 - b) / δ) * ∏ j : Fin k, bumpTest (x j.succ.succ)) := by
  change (∏ j, profiles k l b δ hδ j (chart 1 0 (by simp) (-s) x j)) = _
  let t : Fin (k + 2) → ℝ := Pi.single 1 (-s * x 0)
  change (∏ j, profiles k l b δ hδ j (x j + t j)) = _
  simp only [Fin.prod_univ_succ, profiles, Fin.cons_zero, Fin.cons_succ,
    SchwartzMap.compSubConstCLM_apply]
  have h₀ : t 0 = 0 := by simp [t]
  have h₁ : t (Fin.succ 0) = -s * x 0 := by change t 1 = _; simp [t]
  have h₂ (j : Fin k) : t j.succ.succ = 0 := by
    exact Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this) _
  simp only [h₀, h₁, h₂, add_zero, neg_mul, ← sub_eq_add_neg]
  rfl

private theorem strip_mem {k : ℕ} {s l b δ : ℝ} (hδ : 0 < δ) {x : Space (k + 2)}
    (hx : x ∈ Function.support ⇑(stripTest k s l b δ hδ)) :
    x 0 ∈ Ioo l (l + 1) ∧ x 1 ∈ Ioo (s * x 0 + b) (s * x 0 + b + δ) ∧
      ∀ j : Fin k, x j.succ.succ ∈ Ioo 0 1 := by
  rw [Function.mem_support, strip_apply] at hx
  obtain ⟨hl, hv⟩ := mul_ne_zero_iff.mp hx
  obtain ⟨ht, hrest⟩ := mul_ne_zero_iff.mp hv
  have hl' := bump_support hl
  have ht' := bump_support ht
  refine ⟨⟨by linarith [hl'.1], by linarith [hl'.2]⟩,
    ⟨by linarith [(div_pos_iff_of_pos_right hδ).mp ht'.1],
      by linarith [(div_lt_iff₀ hδ).mp ht'.2]⟩, fun j ↦ ?_⟩
  exact bump_support (fun hj ↦ hrest (Finset.prod_eq_zero (Finset.mem_univ j) hj))

private theorem strip_norm_le_one (k : ℕ) (s l b δ : ℝ) (hδ : 0 < δ) (x : Space (k + 2)) :
    ‖stripTest k s l b δ hδ x‖ ≤ 1 := by
  have hu (t : ℝ) : ‖bumpTest t‖ ≤ 1 := by
    change ‖(coreBump t : ℂ)‖ ≤ 1
    simpa [abs_of_nonneg coreBump.nonneg] using (coreBump.le_one (x := t))
  rw [strip_apply, norm_mul, norm_mul, norm_prod]
  have ht : (∏ j : Fin k, ‖bumpTest (x j.succ.succ)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hu _)
  exact (mul_le_of_le_one_left (by positivity) (hu _)).trans
    ((mul_le_of_le_one_left (by positivity) (hu _)).trans ht)

private theorem norm_of_small_support {n : ℕ} (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞)
    {E : Set (Space n)} (hm : MeasurableSet E) (hf : Function.support ⇑f ⊆ E)
    (hb : ∀ x, ‖f x‖ ≤ 1) (hfin : volume E ≠ ∞) :
    ‖f.toLp p‖ ≤ (volume E).toReal ^ (1 / p.toReal) := by
  have hcmp : eLpNorm (f : Space n → ℂ) p volume ≤
      eLpNorm (E.indicator (fun _ ↦ (1 : ℂ))) p volume := by
    apply eLpNorm_mono f.continuous.aestronglyMeasurable
    intro x
    by_cases h : x ∈ E
    · simpa [h] using hb x
    · have hz : f x = 0 := Function.notMem_support.mp (fun hj ↦ h (hf hj))
      simp [hz]
  have hh := hcmp.trans (eLpNorm_indicator_const_le (1 : ℂ) p hm.nullMeasurableSet)
  simp only [eNorm_one, one_mul] at hh
  simpa only [SchwartzMap.norm_toLp, ENNReal.toReal_rpow] using
    ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin) hh

private theorem strip_energy (k : ℕ) (s l b δ : ℝ) (hδ : 0 < δ) :
    ‖(stripTest k s l b δ hδ).toLp 2‖ ^ 2 ≤ δ := by
  let I : Fin (k + 2) → Set ℝ := Fin.cons (Icc l (l + 1))
    (Fin.cons (Icc b (b + δ)) fun _ ↦ Icc 0 1)
  let A := chart (n := k + 2) 1 0 (by simp) (-s)
  let E := A ⁻¹' univ.pi I
  have hmI : MeasurableSet (univ.pi I) := by
    apply MeasurableSet.pi countable_univ
    intro j _
    exact Fin.cases measurableSet_Icc (fun j ↦ Fin.cases measurableSet_Icc
      (fun _ ↦ measurableSet_Icc) j) j
  have he : volume E = ENNReal.ofReal δ := by
    rw [show volume E = volume (univ.pi I) from
      (chart_preserving 1 0 (by simp) (-s)).measure_preimage hmI.nullMeasurableSet, volume_pi_pi]
    simp [I, Fin.prod_univ_succ, Real.volume_Icc]
  have hs : Function.support ⇑(stripTest k s l b δ hδ) ⊆ E := by
    intro x hx j _
    obtain ⟨h₀, h₁, h₂⟩ := strip_mem hδ hx
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j
    · change x 0 + (Pi.single 1 (-s * x 0) : Fin (k + 2) → ℝ) 0 ∈ Icc l (l + 1)
      simpa using (Ioo_subset_Icc_self h₀ : x 0 ∈ Icc l (l+1))
    · change x 1 + (Pi.single 1 (-s * x 0) : Fin (k + 2) → ℝ) 1 ∈ Icc b (b + δ)
      rw [Pi.single_eq_same]
      constructor <;> linarith [h₁.1, h₁.2]
    · change x j.succ.succ + (Pi.single 1 (-s * x 0) : Fin (k + 2) → ℝ) j.succ.succ ∈ Icc 0 1
      have hj : j.succ.succ ≠ 1 := by intro he; have := congrArg Fin.val he; simp at this
      simpa [hj] using Ioo_subset_Icc_self (h₂ j)
  have h := norm_of_small_support _ 2 (hmI.preimage A.continuous.measurable) hs
    (strip_norm_le_one k s l b δ hδ) (by rw [he]; exact ENNReal.ofReal_ne_top)
  rw [he, ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h |>.trans_eq (Real.sq_sqrt hδ.le)

private theorem sum_disjoint_pointwise {ι : Type*} [Fintype ι] {n : ℕ}
    (g : ι → SchwartzMap (Space n) ℂ)
    (hd : Pairwise fun i j ↦ Disjoint (Function.support ⇑(g i)) (Function.support ⇑(g j)))
    (hb : ∀ j x, ‖g j x‖ ≤ 1) (x : Space n) : ‖(∑ j, g j) x‖ ≤ 1 := by
  classical
  rw [sum_apply]
  by_cases h : ∃ i, g i x ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj ↦ not_not.mp fun h ↦ Set.disjoint_left.mp (hd hj) h hi)
      (by simp)]
    exact hb i x
  · have h0 (j : ι) : g j x = 0 := not_not.mp (fun hj ↦ h ⟨j, hj⟩)
    simp [h0]

private noncomputable def response : ℂ := ∫ x, 𝓕⁻ ((Iio (0 : ℝ)).indicator
  (𝓕 (bumpTest : ℝ → ℂ))) x * bumpTest (x - 2)

private noncomputable def transverseMass : ℝ := ∫ t, (coreBump t) ^ 2

private theorem transverseMass_pos : 0 < transverseMass := by
  have hi : Integrable (fun t : ℝ ↦ coreBump t ^ 2) := by
    simp only [pow_two]
    apply coreBump.integrable.bdd_mul coreBump.continuous.aestronglyMeasurable
    exact .of_forall fun t ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg coreBump.nonneg] using
      (coreBump.le_one (x := t))
  apply (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hi).mpr
  have he : Function.support (fun t : ℝ ↦ coreBump t ^ 2) =
      Function.support (coreBump : ℝ → ℝ) := by
    ext; simp [Function.mem_support]
  rw [he, coreBump.support_eq]
  exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr coreBump.rOut_pos)

private theorem integral_bumpTest_sq : (∫ t, bumpTest t * bumpTest t) = (transverseMass : ℂ) := by
  change (∫ t, (coreBump t : ℂ) * (coreBump t : ℂ)) = _
  have hi : (∫ t, ((coreBump t * coreBump t : ℝ) : ℂ)) =
      ((∫ t, coreBump t * coreBump t : ℝ) : ℂ) := integral_complex_ofReal
  simpa only [transverseMass, pow_two, Complex.ofReal_mul] using hi

set_option maxHeartbeats 3200000 in
-- Comparing the norms requires elaborating the lifted slabs and their measurable supersets.
private theorem grid_bound (k : ℕ) {p q : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (h : BilinBound (k + 2) p q C) (hp : p ≤ 2) (he : 0 ≤ 1 / p.toReal - 1 / 2)
    (m : ℕ) (hm : 0 < m) :
    ‖response * (transverseMass : ℂ) ^ (k + 1)‖ ≤ C * (4 / (m : ℝ)) ^ (1 / p.toReal - 1 / 2) := by
  classical
  let ts := pivots m
  let δ := ((m : ℝ)⁻¹) ^ ts.length
  have hδ : 0 < δ := pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hm)) _
  obtain ⟨ι, inst, s, b, hcard, _, hs⟩ := slice_as_strips hm ts
  let _ : Fintype ι := inst
  have hc : (Fintype.card ι : ℝ) * δ = 1 := by
    rw [hcard, Nat.cast_pow, show δ = ((m : ℝ) ^ ts.length)⁻¹ by simp only [δ, inv_pow],
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne'))]
  let E (l : ℝ) := toMeasurable volume (slab m ts (Icc l (l + 1)))
  let S (l : ℝ) := prism k (E l)
  have hsm (l : ℝ) := prism_volume k (measurableSet_toMeasurable volume (slab m ts (Icc l (l + 1))))
  have hsv (l : ℝ) : volume (S l) = volume (slab m ts (Icc l (l + 1))) :=
    (hsm l).2.trans (measure_toMeasurable ..)
  have hn : volume (S 0) ≤ ENNReal.ofReal (4 / m) := by
    rw [hsv, zero_add]
    exact (finite_tree_area hm).1
  have hfar : volume (S 2) = 1 := by
    rw [hsv, show (2 : ℝ) + 1 = 3 by norm_num]
    exact (finite_tree_area hm).2
  let f (l : ℝ) (j : ι) := stripTest k (s j) l (b j) δ hδ
  have hsub (l : ℝ) (j : ι) : Function.support ⇑(f l j) ⊆ S l := by
    intro x hx
    obtain ⟨hl, ht, hrest⟩ := strip_mem hδ hx
    refine ⟨subset_toMeasurable _ _ ⟨Ioo_subset_Icc_self hl, (hs _ _).mpr ⟨j, ?_⟩⟩,
      fun a _ ↦ Ioo_subset_Icc_self (hrest a)⟩
    exact Ioo_subset_Ico_self ht
  have hd : Pairwise fun i j ↦
      Disjoint (Function.support ⇑(f 2 i)) (Function.support ⇑(f 2 j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj ↦ ?_
    obtain ⟨hl, ht, _⟩ := strip_mem hδ hi
    obtain ⟨_, ht', _⟩ := strip_mem hδ hj
    let a (j : ι) := s j * x 0 + b j
    have huh : (⋃ j, Ico (a j) (a j + δ)) = slice m (x 0) ts := by
      ext t
      simpa only [mem_iUnion] using (hs (x 0) t).symm
    have hv : volume (⋃ j, Ico (a j) (a j + δ)) = 1 := by
      rw [huh]
      exact (grid_estimates hm).2 _ ⟨hl.1.le, by linarith [hl.2]⟩
    exact Set.disjoint_left.mp (far_interiors a hc hv hij) ht ht'
  have hsum : ‖(∑ j, f 2 j).toLp q‖ ≤ 1 := by
    have hsu : Function.support ⇑(∑ j, f 2 j) ⊆ S 2 := by
      intro x hx
      by_contra hh
      have h0 (j : ι) : f 2 j x = 0 := Function.notMem_support.mp (fun hj ↦ hh (hsub 2 j hj))
      exact hx (by simp [sum_apply, h0])
    have hv : volume (prism k (toMeasurable volume (slab m ts (Icc 2 (2 + 1))))) = 1 := hfar
    have hbound := norm_of_small_support (∑ j, f 2 j) q (hsm 2).1 hsu
      (sum_disjoint_pointwise _ hd (fun j ↦ strip_norm_le_one k (s j) 2 (b j) δ hδ))
      (hfar ▸ ENNReal.one_ne_top)
    simpa only [hv, ENNReal.toReal_one, Real.one_rpow] using hbound
  have hE : ∑ j, ‖(f 0 j).toLp 2‖ ^ 2 ≤ 1 ^ 2 := calc
    _ ≤ ∑ _ : ι, δ := Finset.sum_le_sum fun j _ ↦ strip_energy k (s j) 0 (b j) δ hδ
    _ = _ := by simpa [nsmul_eq_mul] using hc
  choose v hv hdir using fun j ↦ normal_exists k (s j)
  have ht := meyer_disjoint hC h hp he (hsm 0).1 (hn.trans_lt ENNReal.ofReal_lt_top).ne v hv
    (f 0) (f 2) (hsub 0) hd zero_le_one hE
  let z := response * (transverseMass : ℂ) ^ (k + 1)
  have hpair (j : ι) : pairing {ξ | ⟪ξ, v j⟫ < 0} (f 0 j) (f 2 j) = (δ : ℂ) * z := by
    rw [hdir, show pairing _ (f 0 j) (f 2 j) = _ from strip_pair k (s j) (b j) δ hδ,
      integral_bumpTest_sq]
    simp only [z, response, Complex.real_smul, pow_succ]
    ring
  have htotal : (∑ j, pairing {ξ | ⟪ξ, v j⟫ < 0} (f 0 j) (f 2 j)) = z := by
    simp_rw [hpair]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      show (Fintype.card ι : ℂ) * (δ : ℂ) = 1 by exact_mod_cast hc, one_mul]
  rw [htotal, one_mul] at ht
  have hvol : (volume (S 0)).toReal ≤ 4 / m := by
    simpa [ENNReal.toReal_ofReal (show 0 ≤ 4 / (m : ℝ) by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  exact ht.trans (mul_le_mul (mul_le_of_le_one_right hC hsum)
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hvol he) (Real.rpow_nonneg ENNReal.toReal_nonneg _) hC)

private theorem contradict_grid (k : ℕ) {p q : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (h : BilinBound (k + 2) p q C) (hp : p ≤ 2) (hd : 0 < 1 / p.toReal - 1 / 2) : False := by
  have ht : Tendsto (fun m : ℕ ↦ 4 / (m : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hnat).const_mul (4 : ℝ)
  have hh := (Real.continuousAt_rpow_const 0 _ (Or.inr hd.le)).tendsto.comp ht
  have hz : ‖response * (transverseMass : ℂ) ^ (k + 1)‖ ≤ 0 := by
    have hl := (hh.const_mul C)
    simp only [Real.zero_rpow hd.ne', mul_zero] at hl
    exact ge_of_tendsto hl ((eventually_gt_atTop (0 : ℕ)).mono fun m hm ↦
      grid_bound k hC h hp hd.le m hm)
  have hr : response ≠ 0 := by
    intro he
    have hg : 0 < -response.im := pair_bump_positive
    simp [he] at hg
  exact (norm_pos_iff.mpr (mul_ne_zero hr (pow_ne_zero _
    (Complex.ofReal_ne_zero.mpr transverseMass_pos.ne')))).not_ge hz

/-- **Fefferman's ball multiplier theorem.** For `n ≥ 2` and `1 ≤ p < ∞` with `p ≠ 2`, the
Fourier multiplier of the unit ball of `ℝⁿ`, `T f = 𝓕⁻ (𝟙_B · 𝓕 f)`, is unbounded on `L^p`:
there is no finite `C` with `‖T f‖_p ≤ C ‖f‖_p` for all Schwartz functions `f`
(C. Fefferman, *The multiplier problem for the ball*, Ann. of Math. 94 (1971), 330–336,
Theorem 1, which states that `T` is bounded only on `L²` when `n > 1`). -/
public theorem not_exists_eLpNorm_ballMultiplier_le {n : ℕ} (_hn : 2 ≤ n)
    {p : ℝ≥0∞} (_hp1 : 1 ≤ p) (_hp : p ≠ ∞) (_hp2 : p ≠ 2) :
    ¬ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (𝓕⁻ ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
          (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)))) p volume ≤
        C * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) p volume := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rcases _hp1.eq_or_lt with he | h₁
  · subst p
    exact unbounded_at_one _hn
  rintro ⟨C, hC, hb⟩
  have hr : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top _hp).mpr h₁
  let b := Real.conjExponent p.toReal
  have hc : p.toReal.HolderConjugate b := .conjExponent hr
  let q := ENNReal.ofReal b
  have hq : q.toReal = b := ENNReal.toReal_ofReal hc.symm.nonneg
  let : ENNReal.HolderConjugate p q := by
    simpa only [ENNReal.ofReal_toReal _hp] using hc.ennrealOfReal
  have h := bilin_of_ball (q := q) hC (show BallBound (k + 2) p C from hb)
  rcases lt_or_gt_of_ne _hp2 with hp | hp
  · have hpr : p.toReal < 2 := by
      simpa using (ENNReal.toReal_lt_toReal _hp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mpr hp
    exact contradict_grid k ENNReal.toReal_nonneg h hp.le
      (sub_pos.mpr (one_div_lt_one_div_of_lt hc.pos hpr))
  · have hpr : 2 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal (by norm_num : (2 : ℝ≥0∞) ≠ ∞) _hp).mpr hp
    have hi := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hpr
    have hsum := hc.inv_add_inv_eq_one
    have hd : (1 : ℝ) / 2 < 1 / b := by
      simp only [one_div] at hi ⊢
      linarith
    have hb₂ : b < 2 := (one_div_lt_one_div (by norm_num) hc.symm.pos).mp hd
    have hq₂ : q ≤ 2 := by simpa [q] using ENNReal.ofReal_le_ofReal hb₂.le
    exact contradict_grid k ENNReal.toReal_nonneg (bilin_swap h) hq₂ (by rw [hq]; linarith)

end MathlibExt.Analysis.HarmonicAnalysis.BallMultiplierWanted
