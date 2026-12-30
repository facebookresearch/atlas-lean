/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundInfinityHolds
import MathlibExt.Analysis.Fourier.HausdorffYoungSchwartz
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The Stein–Tomas estimate for the unit two-sphere

The Fourier extension operator takes square-integrable surface data to `L⁴(ℝ³)`.
-/

noncomputable section

open MeasureTheory Set Metric Filter FourierTransform
open scoped ENNReal NNReal ComplexConjugate Topology

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

/--
The source's explicit Stein--Tomas refinement: the exponent-four estimate has
an `L²(S²)` norm on the right-hand side.
-/
@[expose] public def SteinTomasL2Estimate : Prop :=
  ∃ C : ENNReal, C < ⊤ ∧ ∀ f : AmbientSpace → ℂ,
    MemLp f 2 surfaceMeasure →
      (∀ x : AmbientSpace,
        Integrable
          (fun y => (Real.fourierChar (-(inner ℝ y x)) : ℂ) * f y)
          surfaceMeasure) ∧
      eLpNorm (extension f) 4 volume ≤ C * eLpNorm f 2 surfaceMeasure

attribute [local instance] surfaceMeasure_finite

private abbrev extOp (μ : Measure AmbientSpace) (f : AmbientSpace → ℂ) :=
  VectorFourier.fourierIntegral Real.fourierChar μ (innerₗ AmbientSpace) f

private abbrev pairSum (p : AmbientSpace × AmbientSpace) := p.1 + p.2

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Rotation := AmbientSpace ≃ₗᵢ[ℝ] AmbientSpace

private def proj (U : Rotation) (x : AmbientSpace) : Plane :=
  WithLp.toLp 2 ![U x 1, U x 2]

private abbrev height (U : Rotation) (x : AmbientSpace) : ℝ := U x 0

private theorem split_norm (U : Rotation) (x : AmbientSpace) :
    ‖x‖ ^ 2 = ‖proj U x‖ ^ 2 + height U x ^ 2 := by
  calc
    _ = ‖U x‖ ^ 2 := by rw [U.norm_map]
    _ = _ := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [proj, height, Fin.sum_univ_succ]
      ring

private theorem split_dist (U : Rotation) (x y : AmbientSpace) :
    dist x y ^ 2 = dist (proj U x) (proj U y) ^ 2 + (height U x - height U y) ^ 2 := by
  have hp : proj U (x - y) = proj U x - proj U y := by
    ext i
    fin_cases i <;> simp [proj]
  rw [dist_eq_norm_sub, dist_eq_norm_sub, split_norm U, hp]
  simp [height]

private theorem proj_dist (U : Rotation) (x y : AmbientSpace) :
    dist (proj U x) (proj U y) ≤ dist x y := by
  apply le_of_sq_le_sq _ dist_nonneg
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (split_dist U x y).symm

private theorem dist_le_proj (U : Rotation) (x y : AmbientSpace)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hx' : 1 / 2 ≤ height U x) (hy' : 1 / 2 ≤ height U y) :
    dist x y ≤ 3 * dist (proj U x) (proj U y) := by
  have ex := split_norm U x
  have ey := split_norm U y
  rw [hx] at ex
  rw [hy] at ey
  have px : ‖proj U x‖ ≤ 1 := by nlinarith [sq_nonneg (height U x)]
  have py : ‖proj U y‖ ≤ 1 := by nlinarith [sq_nonneg (height U y)]
  have hd : |height U x - height U y| ≤ 2 * dist (proj U x) (proj U y) := by
    calc
      _ ≤ |height U x - height U y| * (height U x + height U y) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = |‖proj U y‖ - ‖proj U x‖| * (‖proj U y‖ + ‖proj U x‖) := by
        rw [← abs_of_nonneg (show 0 ≤ height U x + height U y by linarith), ← abs_mul,
          ← abs_of_nonneg (show 0 ≤ ‖proj U y‖ + ‖proj U x‖ by positivity), ← abs_mul]
        congr 1
        nlinarith
      _ ≤ dist (proj U y) (proj U x) * 2 := by
        apply mul_le_mul _ (by linarith) (by positivity) dist_nonneg
        rw [dist_eq_norm_sub]
        exact abs_norm_sub_norm_le _ _
      _ = _ := by rw [dist_comm, mul_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [split_dist U]
  nlinarith [(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd, sq_abs (height U x - height U y)]

private theorem surface_le_proj (U : Rotation) {s : Set AmbientSpace}
    (hs : ∀ x ∈ s, ‖x‖ = 1 ∧ 1 / 2 ≤ height U x) :
    surfaceMeasure s ≤ 9 * volume (proj U '' s) := by
  have ha : AntilipschitzWith 3 (fun x : s ↦ proj U x) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simpa only [NNReal.coe_ofNat, Subtype.dist_eq] using
      dist_le_proj U x y (hs _ x.2).1 (hs _ y.2).1 (hs _ x.2).2 (hs _ y.2).2
  have hm := ha.le_hausdorffMeasure_image (by norm_num : (0 : ℝ) ≤ 2) univ
  have hi := (isometry_subtype_coe (s := s)).hausdorffMeasure_image
    (Or.inl (by norm_num : (0 : ℝ) ≤ 2)) univ
  rw [image_univ, Subtype.range_coe] at hi
  have he : (fun x : s ↦ proj U x) '' univ = proj U '' s := by
    change (proj U ∘ (Subtype.val : s → AmbientSpace)) '' univ = _
    rw [Set.image_comp, image_univ, Subtype.range_coe]
  rw [← hi, he] at hm
  norm_num at hm
  apply (Measure.restrict_le_self (μ := Measure.euclideanHausdorffMeasure 2)
    (s := unitSphere) s).trans
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply,
    ENNReal.smul_def, smul_eq_mul, Nat.cast_ofNat]
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl hm

private abbrev area := volume (ball (0 : Plane) 1)

private theorem annulus_estimate {s : Set Plane} {b r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ x ∈ s, |‖x‖ ^ 2 - b| ≤ r) :
    volume s ≤ ENNReal.ofReal (2 * r) * area := by
  have hsub : s ⊆ closedBall 0 (Real.sqrt (b + r)) \ ball 0 (Real.sqrt (b - r)) := by
    intro x hx
    have hh := abs_le.mp (hs x hx)
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
    constructor
    · exact Real.le_sqrt_of_sq_le (by linarith)
    · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith⟩
  have hrad := Real.sqrt_le_sqrt (show b - r ≤ b + r by linarith)
  apply (measure_mono hsub).trans
  rw [measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hrad))
      measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall volume _ (Real.sqrt_nonneg _),
    Measure.addHaar_ball volume _ (Real.sqrt_nonneg _),
    ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne), ← ENNReal.ofReal_sub _ (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  simp only [finrank_euclideanSpace_fin, Real.sq_sqrt']
  exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (b - r) 0])
    (by linarith [le_max_right (b - r) 0]))

private theorem height_estimate {d t r h : ℝ} (hd : 3 / 2 ≤ d) (hd' : d ≤ 3)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 16) (ht : |t - 1| ≤ r)
    (heq : t ^ 2 = d ^ 2 - 2 * (d * h) + 1) :
    1 / 2 ≤ h ∧ |h ^ 2 - (d / 2) ^ 2| ≤ 4 * r := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have hl' : 1 - 3 * r ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have hu' : t ^ 2 ≤ 1 + 3 * r := by nlinarith [mul_nonneg hr (show 0 ≤ 1 - r by linarith)]
  have ha : |h - d / 2| ≤ r := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * d by linarith)
    rw [← abs_of_pos (show 0 < 2 * d by linarith), ← abs_mul,
      abs_of_pos (show 0 < 2 * d by linarith)]
    rw [abs_le]
    constructor <;> nlinarith
  have hb := abs_le.mp ha
  refine ⟨by linarith, ?_⟩
  rw [show h ^ 2 - (d / 2) ^ 2 = (h - d / 2) * (h + d / 2) by ring, abs_mul]
  exact (mul_le_mul ha (abs_le.mpr ⟨by linarith, by linarith⟩ : |h + d / 2| ≤ 4)
    (abs_nonneg _) hr).trans_eq (mul_comm _ _)

private theorem pair_band {U : Rotation} {a z x y : AmbientSpace} {r : ℝ}
    (hU : U z = EuclideanSpace.single 0 ‖z‖) (hr : 0 ≤ r) (hr' : r ≤ 1 / 16)
    (hx : x ∈ unitSphere ∩ ball a (1 / 8)) (hy : y ∈ unitSphere ∩ ball a (1 / 8))
    (hxy : dist (x + y) z ≤ r) :
    ‖x‖ = 1 ∧ 1 / 2 ≤ height U x ∧ |‖proj U x‖ ^ 2 - (1 - (‖z‖ / 2) ^ 2)| ≤ 4 * r := by
  have hnx : ‖x‖ = 1 := by simpa [unitSphere] using hx.1
  have hny : ‖y‖ = 1 := by simpa [unitSphere] using hy.1
  have hdxy : dist (x + x) (x + y) ≤ 1 / 4 := by
    rw [dist_add_left]
    linarith [dist_triangle_right x y a, mem_ball.mp hx.2, mem_ball.mp hy.2]
  have hd : |2 - ‖z‖| ≤ 1 / 4 + r := by
    have h := (abs_dist_sub_le (x + x) z 0).trans
      ((dist_triangle _ (x + y) _).trans (add_le_add hdxy hxy))
    simpa [← two_smul ℝ x, norm_smul, hnx] using h
  have ht : |‖z - x‖ - 1| ≤ r := by
    have h := abs_dist_sub_le (z - x) y 0
    rw [dist_zero_right, dist_zero_right, hny, dist_sub_eq_dist_add_left, add_comm y,
      dist_comm z] at h
    exact h.trans hxy
  have heq := norm_sub_sq_real z x
  rw [← U.inner_map_map z x, hU, EuclideanSpace.inner_single_left, hnx, one_pow] at heq
  have hh := height_estimate (d := ‖z‖) (h := height U x)
    (by linarith [(abs_le.mp hd).2]) (by linarith [(abs_le.mp hd).1]) hr hr' ht
    (by simpa [height] using heq)
  refine ⟨hnx, hh.1, ?_⟩
  rw [abs_sub_comm, show 1 - (‖z‖ / 2) ^ 2 - ‖proj U x‖ ^ 2 =
    height U x ^ 2 - (‖z‖ / 2) ^ 2 by nlinarith [split_norm U x]]
  exact hh.2

private theorem cap_ball (a : AmbientSpace) (s : Set AmbientSpace) (hs : MeasurableSet s)
    (ha : s ⊆ unitSphere ∩ ball a (1 / 8)) (z : AmbientSpace) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 16) :
    (((surfaceMeasure.restrict s).prod (surfaceMeasure.restrict s)).map pairSum)
        (closedBall z r) ≤ 648 * area ^ 2 * ENNReal.ofReal (r ^ 3) := by
  obtain ⟨U, hU⟩ : ∃ U : Rotation, U z = EuclideanSpace.single 0 ‖z‖ := by
    exact ⟨_, Submodule.reflection_sub (by simp [EuclideanSpace.single])⟩
  let t := {x | x ∈ s ∧ ∃ y ∈ s, dist (x + y) z ≤ r}
  have ht (x) (hx : x ∈ t) : ‖x‖ = 1 ∧ 1 / 2 ≤ height U x ∧
      |‖proj U x‖ ^ 2 - (1 - (‖z‖ / 2) ^ 2)| ≤ 4 * r := by
    obtain ⟨hx, y, hy, he⟩ := hx
    exact pair_band hU hr hr' (ha hx) (ha hy) he
  have hproj : surfaceMeasure t ≤ 9 * (ENNReal.ofReal (2 * (4 * r)) * area) := by
    apply (surface_le_proj U (s := t) fun x h ↦ ⟨(ht x h).1, (ht x h).2.1⟩).trans
    refine mul_le_mul' le_rfl (annulus_estimate (b := 1 - (‖z‖ / 2) ^ 2) (by positivity) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact (ht x hx).2.2
  have hslice (x : AmbientSpace) (hx : x ∈ s) :
      surfaceMeasure {y | dist (x + y) z ≤ r ∧ y ∈ s} ≤
        9 * (ENNReal.ofReal (r ^ 2) * area) := by
    refine (surface_le_proj U ?_).trans (mul_le_mul' le_rfl ?_)
    · rintro y ⟨hxy, hy⟩
      rw [add_comm] at hxy
      have h := pair_band hU hr hr' (ha hy) (ha hx) hxy
      exact ⟨h.1, h.2.1⟩
    · have hvol : volume (closedBall (proj U (z - x)) r) =
          ENNReal.ofReal (r ^ 2) * area := by
        rw [Measure.addHaar_closedBall volume _ hr, finrank_euclideanSpace_fin]
      apply le_trans _ hvol.le
      apply measure_mono
      rintro _ ⟨y, ⟨hxy, _⟩, rfl⟩
      apply mem_closedBall.mpr
      apply (proj_dist U _ _).trans
      rw [dist_sub_eq_dist_add_right, add_comm]
      exact hxy
  have hsum : Measurable pairSum := measurable_fst.add measurable_snd
  rw [Measure.map_apply hsum measurableSet_closedBall,
    Measure.prod_apply (measurableSet_closedBall.preimage hsum)]
  let D := 9 * (ENNReal.ofReal (r ^ 2) * area)
  calc
    _ ≤ ∫⁻ x, t.indicator (fun _ ↦ D) x ∂surfaceMeasure.restrict s := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with x hx
      rw [Measure.restrict_apply' hs]
      change surfaceMeasure {y | dist (x + y) z ≤ r ∧ y ∈ s} ≤ _
      by_cases hxt : x ∈ t
      · rw [indicator_of_mem hxt]
        exact hslice x hx
      · have he : {y | dist (x + y) z ≤ r ∧ y ∈ s} = ∅ :=
          eq_empty_of_forall_notMem fun y hy ↦ hxt ⟨hx, y, hy.2, hy.1⟩
        rw [he, measure_empty]
        exact zero_le
    _ ≤ D * (surfaceMeasure.restrict s) t :=
      (lintegral_indicator_le _ _).trans_eq (setLIntegral_const _ _)
    _ ≤ D * (9 * (ENNReal.ofReal (2 * (4 * r)) * area)) :=
      mul_le_mul' le_rfl ((Measure.restrict_le_self t).trans hproj)
    _ = _ := by
      dsimp [D]
      rw [ENNReal.ofReal_pow hr, ENNReal.ofReal_pow hr, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num)]
      norm_num
      ring

private theorem cap_convolution (a : AmbientSpace) (s : Set AmbientSpace) (hs : MeasurableSet s)
    (ha : s ⊆ unitSphere ∩ ball a (1 / 8)) :
    ∃ K : ℝ≥0∞, K < ∞ ∧
      (((surfaceMeasure.restrict s).prod (surfaceMeasure.restrict s)).map pairSum) ≤
        K • (volume : Measure AmbientSpace) := by
  let V := volume (ball (0 : AmbientSpace) 1)
  have hV : V ≠ 0 := (measure_ball_pos volume _ zero_lt_one).ne'
  have hK : 648 * area ^ 2 / V < ∞ := by
    exact ENNReal.div_lt_top (by unfold area; finiteness) hV
  let K := 648 * area ^ 2 / V
  refine ⟨K, hK, ?_⟩
  let ν := K • (volume : Measure AmbientSpace)
  have : ν.OuterRegular := Measure.OuterRegular.smul volume hK.ne
  have hb (z : AmbientSpace) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 16) :
      (((surfaceMeasure.restrict s).prod (surfaceMeasure.restrict s)).map pairSum)
        (closedBall z r) ≤ ν (closedBall z r) := by
    refine (cap_ball a s hs ha z hr.le hr'.le).trans_eq ?_
    simp only [ν, smul_apply, smul_eq_mul, Measure.addHaar_closedBall volume z hr.le,
      finrank_euclideanSpace_fin]
    rw [mul_comm (ENNReal.ofReal (r ^ 3)) V, ← mul_assoc, ENNReal.div_mul_cancel hV
      (show V ≠ ∞ from measure_ball_lt_top.ne)]
  refine Measure.le_iff.mpr fun t _ ↦ ENNReal.le_of_forall_pos_le_add ?_
  intro ε hε _
  obtain ⟨u, r, hu, _, hr, hcover, hvol⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le ν (ENNReal.coe_ne_zero.mpr hε.ne')
      (fun _ ↦ Ioo 0 (1 / 16)) t (by
        intro x _ δ hδ
        obtain ⟨ρ, hρ, hρ'⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1 / 16) hδ)
        exact ⟨ρ, ⟨hρ, (lt_min_iff.mp hρ').1⟩, hρ, (lt_min_iff.mp hρ').2⟩)
  refine (measure_mono hcover).trans ((measure_biUnion_le _ hu _).trans
    ((tsum_le_tsum ?_).trans hvol))
  exact fun x ↦ hb x (hr x x.2).1 (hr x x.2).2

private theorem square_pairing {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    {f g : AmbientSpace → ℂ} (hf : Integrable f μ) (hg : Integrable g volume) :
    (∫ x, extOp μ f x ^ 2 * g x) =
      ∫ p, (f p.1 * f p.2) * 𝓕 g (pairSum p) ∂μ.prod μ := by
  let L : (AmbientSpace × AmbientSpace) →ₗ[ℝ] AmbientSpace →ₗ[ℝ] ℝ :=
    (innerₗ AmbientSpace).comp (LinearMap.fst _ _ _ + LinearMap.snd _ _ _)
  let F := fun p : AmbientSpace × AmbientSpace ↦ f p.1 * f p.2
  have hL : Continuous (fun p : (AmbientSpace × AmbientSpace) × AmbientSpace ↦ L p.1 p.2) :=
    (continuous_fst.fst.add continuous_fst.snd).inner continuous_snd
  have hsq (x : AmbientSpace) : extOp μ f x ^ 2 =
      VectorFourier.fourierIntegral Real.fourierChar (μ.prod μ) L F x := by
    unfold extOp VectorFourier.fourierIntegral
    rw [sq, ← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards [] with p
    change (_ : ℂ) = Real.fourierChar (-inner ℝ (p.1 + p.2) x) • (f p.1 * f p.2)
    simp only [innerₗ_apply_apply, inner_add_left, neg_add, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.coe_mul, smul_eq_mul]
    ring
  have hflip (p : AmbientSpace × AmbientSpace) :
      VectorFourier.fourierIntegral Real.fourierChar volume L.flip g p = 𝓕 g (pairSum p) := by
    rw [Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards [] with x
    change Real.fourierChar (-inner ℝ (pairSum p) x) • g x = _
    rw [real_inner_comm]
  simp_rw [hsq, ← hflip]
  exact VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hL (hf.mul_prod hf) hg

private theorem norm_sq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf

private theorem tensor_norm {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    {f : AmbientSpace → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun p ↦ f p.1 * f p.2) 2 (μ.prod μ) = eLpNorm f 2 μ ^ 2 := by
  have hpow : StrictMono (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) :=
    fun _ _ h ↦ ENNReal.rpow_lt_rpow h (by norm_num)
  apply hpow.injective
  simp only [ENNReal.rpow_two]
  rw [norm_sq_integral (f := fun p : AmbientSpace × AmbientSpace ↦ f p.1 * f p.2)
    (hf.comp_fst.mul hf.comp_snd)]
  simp only [eNorm_mul, mul_pow]
  rw [lintegral_prod_mul (hf.eNorm.pow_const (2 : ℕ))
    (hf.eNorm.pow_const (2 : ℕ)), ← norm_sq_integral hf, ← sq]

private theorem pairing_bound {μ : Measure AmbientSpace} [IsFiniteMeasure μ]
    {K : ℝ≥0∞} (hK : (μ.prod μ).map pairSum ≤ K • (volume : Measure AmbientSpace))
    {f g : AmbientSpace → ℂ} (hf : MemLp f 2 μ) (hg : Integrable g volume) (hg₂ : MemLp g 2) :
    ‖∫ x, extOp μ f x ^ 2 * g x‖ₑ ≤
      (eLpNorm f 2 μ ^ 2 * K ^ (1 / 2 : ℝ)) * eLpNorm g 2 volume := by
  rw [square_pairing (hf.integrable (by norm_num)) hg]
  have hF : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have hs : Continuous pairSum := continuous_fst.add continuous_snd
  have hp : eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
    rw [eLpNorm_congr_ae (Fourier.HausdorffYoungSchwartzWanted.fourier_ae_eq_L2 hg hg₂),
      ← Lp.eNorm_def, ← Lp.eNorm_toLp hg₂, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  have h₁ := ((hf.integrable (by norm_num)).mul_prod
    (hf.integrable (by norm_num))).aestronglyMeasurable
  have h₂ : AEStronglyMeasurable (𝓕 g ∘ pairSum) (μ.prod μ) := (hF.comp hs).aestronglyMeasurable
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine (eLpNorm_one_eq_lintegral_eNorm (h₁.mul h₂)).symm.le.trans ?_
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) h₁ h₂).trans ?_
  rw [tensor_norm hf.aestronglyMeasurable, ← eLpNorm_map_measure hF.aestronglyMeasurable
    hs.measurable.aemeasurable, mul_assoc]
  apply mul_le_mul' le_rfl
  simpa [hp, smul_eq_mul] using eLpNorm_le_of_measure_le_smul (f := 𝓕 g) (p := 2) hK

private theorem l2_duality {u : AmbientSpace → ℂ} (hu : Continuous u) {M : ℝ≥0∞}
    (h : ∀ g : AmbientSpace → ℂ, Integrable g volume → MemLp g 2 →
      ‖∫ x, u x * g x‖ₑ ≤ M * eLpNorm g 2 volume) : eLpNorm u 2 volume ≤ M := by
  let v (n : ℕ) := (closedBall (0 : AmbientSpace) n).indicator u
  have hmeas (n : ℕ) : AEStronglyMeasurable (v n) volume :=
    hu.aestronglyMeasurable.indicator measurableSet_closedBall
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ v n x) atTop (𝓝 (u x)) := by
    filter_upwards [] with x
    exact tendsto_const_nhds.congr' <| by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist x 0))]
        with n hn using (indicator_of_mem (mem_closedBall.mpr hn) u).symm
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas u hu.aestronglyMeasurable hlim).trans ?_
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [] with n
  let g := fun x ↦ conj (v n x)
  have hv : MemLp (v n) 2 volume := by
    apply (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2
    exact (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).2
      ((hu.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hg : Integrable g volume := by
    have hi : Integrable (v n) volume := (integrable_indicator_iff measurableSet_closedBall).2
      (hu.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    exact Complex.conjCLE.integrable_comp_iff.mpr hi
  have he : eLpNorm g 2 volume = eLpNorm (v n) 2 volume :=
    eLpNorm_congr_norm_ae hg.aestronglyMeasurable (hmeas n)
      (ae_of_all _ fun _ ↦ Complex.norm_conj _)
  have hg₂ : MemLp g 2 volume := he.trans_lt hv.eLpNorm_lt_top
  have hpair : (∫ x, u x * g x) = inner ℂ (hv.toLp _) (hv.toLp _) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply]
    by_cases hx' : x ∈ closedBall (0 : AmbientSpace) n <;> simp [g, v, hx']
  have hb := h g hg hg₂
  rw [he, hpair, inner_self_eq_norm_sq_to_K, eNorm_pow, ← ofReal_norm,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), ofReal_norm, Lp.eNorm_toLp, sq] at hb
  by_cases hzero : eLpNorm (v n) 2 volume = 0
  · exact hzero.le.trans bot_le
  exact (ENNReal.mul_le_mul_iff_left hzero hv.eLpNorm_lt_top.ne).mp hb

private theorem cap_bound (a : AmbientSpace) (s : Set AmbientSpace) (hs : MeasurableSet s)
    (ha : s ⊆ unitSphere ∩ ball a (1 / 8)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : AmbientSpace → ℂ, MemLp f 2 surfaceMeasure →
      eLpNorm (extOp (surfaceMeasure.restrict s) f) 4 volume ≤ C * eLpNorm f 2 surfaceMeasure := by
  obtain ⟨K, hK, hconv⟩ := cap_convolution a s hs ha
  refine ⟨K ^ (1 / 4 : ℝ), ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.ne, ?_⟩
  intro f hf
  have hf' := hf.mono_measure (Measure.restrict_le_self (s := s))
  have hc : Continuous (extOp (surfaceMeasure.restrict s) f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hf'.integrable (by norm_num))
  have h := l2_duality (hc.pow 2) (fun _ ↦ pairing_bound hconv hf')
  have hsquare {u : AmbientSpace → ℂ} (hu : Continuous u) :
      eLpNorm u 4 volume ^ 2 = eLpNorm (fun x ↦ u x ^ 2) 2 volume := by
    apply (show StrictMono (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) from
      fun _ _ h ↦ ENNReal.rpow_lt_rpow h (by norm_num)).injective
    have hp := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 4) (by norm_num)
      hu.aestronglyMeasurable
    simp only [ENNReal.rpow_two]
    rw [norm_sq_integral (f := fun x ↦ u x ^ 2) (hu.pow 2).aestronglyMeasurable]
    norm_num [eNorm_pow, ← pow_mul] at hp ⊢
    exact hp
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_two, hsquare hc, ENNReal.rpow_two, mul_pow, ← ENNReal.rpow_mul_natCast]
  norm_num
  rw [mul_comm]
  exact h.trans (mul_le_mul' (ENNReal.pow_le_pow_left
    (eLpNorm_mono_measure f Measure.restrict_le_self)) le_rfl)

private def Good (s : Set AmbientSpace) : Prop :=
  ∃ t ⊇ s, MeasurableSet t ∧ ∀ u ⊆ t, MeasurableSet u →
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : AmbientSpace → ℂ, MemLp f 2 surfaceMeasure →
      eLpNorm (extOp (surfaceMeasure.restrict u) f) 4 volume ≤ C * eLpNorm f 2 surfaceMeasure

private theorem Good.union {s t : Set AmbientSpace} (hs : Good s) (ht : Good t) :
    Good (s ∪ t) := by
  obtain ⟨A, hsA, hA, hleft⟩ := hs
  obtain ⟨B, htB, hB, hright⟩ := ht
  refine ⟨A ∪ B, union_subset_union hsA htB, hA.union hB, ?_⟩
  intro u hu hum
  obtain ⟨C, hC, hc⟩ := hleft (u ∩ A) inter_subset_right (hum.inter hA)
  obtain ⟨D, hD, hd⟩ := hright (u \ A) (fun x hx ↦ (hu hx.1).resolve_left hx.2) (hum.diff hA)
  refine ⟨C + D, ENNReal.add_lt_top.mpr ⟨hC, hD⟩, ?_⟩
  intro f hf
  have split : extOp (surfaceMeasure.restrict u) f =
      extOp (surfaceMeasure.restrict (u ∩ A)) f + extOp (surfaceMeasure.restrict (u \ A)) f := by
    have hμ : surfaceMeasure.restrict u = surfaceMeasure.restrict (u ∩ A) +
        surfaceMeasure.restrict (u \ A) := by
      rw [← Measure.restrict_union (by exact disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.2)
        (hum.diff hA), inter_union_sdiff]
    funext x
    have hi := (Real.fourierIntegral_convergent_iff x).2 (hf.integrable (by norm_num))
    rw [hμ]
    exact integral_add_measure hi.restrict hi.restrict
  rw [split, add_mul]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hc f hf) (hd f hf))

private theorem sphere_good : Good unitSphere := by
  have hcap (a : AmbientSpace) : Good (unitSphere ∩ ball a (1 / 8)) :=
    ⟨_, Subset.rfl, isClosed_sphere.measurableSet.inter measurableSet_ball,
      fun s hs hm ↦ cap_bound a s hm hs⟩
  have hm : ∀ ⦃s t : Set AmbientSpace⦄, s ⊆ t → Good t → Good s := by
    rintro s t h ⟨u, htu, hu⟩
    exact ⟨u, h.trans htu, hu⟩
  exact (isCompact_sphere (0 : AmbientSpace) 1).induction_on (p := Good)
    (hm (empty_subset _) (hcap 0)) hm (fun _ _ ↦ Good.union)
    (fun x _ ↦ ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x (by norm_num)), hcap x⟩)

/--
The statement that the Stein--Tomas `L²` estimate holds: the Fourier extension from the unit
two-sphere is bounded from `L²(S²)` to `L⁴(ℝ³)`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4` ("From the Stein–Tomas theorem") and its note that in the Tomas–Stein theorem
the right-hand side can be the `L²(S²)` norm: P. A. Tomas, A restriction theorem for the Fourier
transform, Bull. Amer. Math. Soc. 81 (1975), no. 2, 477–478; E. M. Stein, Harmonic Analysis:
Real-Variable Methods, Orthogonality, and Oscillatory Integrals, Princeton Math. Ser. 43, Princeton
University Press, 1993.
-/
public theorem SteinTomasL2Estimate_holds : SteinTomasL2Estimate := by
  obtain ⟨t, ht, _, h⟩ := sphere_good
  obtain ⟨C, hC, hbound⟩ := h unitSphere ht isClosed_sphere.measurableSet
  have hres : surfaceMeasure.restrict unitSphere = surfaceMeasure := by
    exact Measure.restrict_restrict_of_subset Subset.rfl
  rw [hres] at hbound
  refine ⟨C, hC, fun f hf ↦ ⟨fun x ↦ ?_, hbound f hf⟩⟩
  simpa only [Circle.smul_def, smul_eq_mul] using
    (Real.fourierIntegral_convergent_iff x).2 (hf.integrable (by norm_num))

end MathlibExt.Analysis.SphereRestrictionExponentWanted
