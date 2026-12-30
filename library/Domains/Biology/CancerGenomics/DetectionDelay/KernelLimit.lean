/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.HeatWindow
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interior convergence for the backward heat equation with a potential

Use the local convolution estimates first on the fields and then on their spatial
derivatives. The time integral of the equation passes to the limit on intervals
starting at zero, giving the right time derivative there.
-/

open MeasureTheory Real Set Filter Topology

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {a b c d t T S D x : ℝ}
variable {W Wt Y Z F : ℕ → ℝ → ℝ → ℝ} {w V V' G G' : ℝ → ℝ → ℝ}

private def box (T a b : ℝ) := Icc 0 T ×ˢ Icc a b

private def source (V G : ℝ → ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s y : ℝ) := V s y * w s y + G s y

private def slope (V V' G' : ℝ → ℝ → ℝ) (w y : ℝ → ℝ → ℝ) (s x : ℝ) :=
  V' s x * w s x + V s x * y s x + G' s x

private def compactLimit (W : ℕ → ℝ → ℝ → ℝ) (T a b : ℝ) :=
  TendstoUniformlyOn (fun n => Function.uncurry (W n)) (Function.uncurry (fieldLimit W))
    atTop (box T a b)

private theorem compact_bound (h : compactLimit W T a b)
    (hc : ∀ᶠ n in atTop, ContinuousOn (Function.uncurry (W n)) (box T a b)) :
    ∃ N ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, |W n s y| ≤ N := by
  have h' : ContinuousOn (Function.uncurry (fieldLimit W)) (box T a b) :=
    TendstoUniformlyOn.continuousOn h hc.frequently
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h'
  refine ⟨max L 0 + 1, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 one_pos] with n hn s hs y hy
  have hb := (hL (s, y) ⟨hs, hy⟩).trans (le_max_left L 0)
  have he := hn (s, y) ⟨hs, hy⟩
  rw [Real.dist_eq] at he
  have hj := abs_sub_abs_le_abs_sub (W n s y) (fieldLimit W s y)
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs] at hb he
  rw [abs_sub_comm] at he
  linarith only [he, hb, hj]

/-- Apply `TendstoUniformlyOn.tendsto_at` to the rectangle at `(t,x)`. -/
private theorem compact_point (h : compactLimit W T a b) (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) :
    Tendsto (fun n => W n t x) atTop (𝓝 (fieldLimit W t x)) := by
  exact TendstoUniformlyOn.tendsto_at h (x := (t, x)) ⟨ht, hx⟩

private theorem compact_deriv (h : compactLimit W T a b) (h' : compactLimit Y T a b)
    (hd : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, HasDerivAt (W n t) (Y n t x) x)
    (ht : t ∈ Icc 0 T) (hx : x ∈ Ioo a b) :
    HasDerivAt (fieldLimit W t) (fieldLimit Y t x) x := by
  have hy : TendstoUniformlyOn (fun n => Y n t) (fieldLimit Y t) atTop (Ioo a b) :=
    (TendstoUniformlyOn.comp h' (fun x => (t, x))).mono fun _ hy => ⟨ht, mem_Icc_of_Ioo hy⟩
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hy
    (hd.mono fun n hn x hx => hn t ht x (mem_Icc_of_Ioo hx))
    (fun x hx => compact_point h ht (mem_Icc_of_Ioo hx)) hx

private theorem local_time {f g : ℝ → ℝ} {f' g' : ℕ → ℝ → ℝ}
    (h0 : ContinuousOn g (Icc 0 T)) (ht : t ∈ Ico 0 T)
    (hf : ∀ s ∈ Icc 0 T, Tendsto (fun n => f' n s) atTop (𝓝 (f s)))
    (hg : ∀ s ∈ Icc 0 T, Tendsto (fun n => g' n s) atTop (𝓝 (g s)))
    {M : ℝ} (h : ∀ᶠ n in atTop, ContinuousOn (f' n) (Icc 0 T) ∧
      ContinuousOn (g' n) (Icc 0 T) ∧ (∀ s ∈ Icc 0 T, |g' n s| ≤ M) ∧
      ∀ s ∈ Ioo 0 T, HasDerivAt (f' n) (g' n s) s) :
    HasDerivWithinAt f (g t) (Ici 0) t := by
  have hT := ht.1.trans ht.2.le
  have he (s) (hs : s ∈ Icc 0 T) : f s = f 0 + ∫ p in (0 : ℝ)..s, g p := by
    have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
    have lim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := g') (f := g) (μ := volume) (a := 0) (b := s) (l := atTop) (fun _ => M)
      (h.mono fun n hn => (intervalIntegrable_iff.mp
        ((hn.2.1.mono sub).intervalIntegrable_of_Icc hs.1)).aestronglyMeasurable)
      (h.mono fun n hn => ae_of_all _ fun p hp => by
        rw [uIoc_of_le hs.1] at hp
        rw [Real.norm_eq_abs]
        exact hn.2.2.1 p (sub (Ioc_subset_Icc_self hp))) intervalIntegrable_const
      (ae_of_all _ fun p hp => by
        rw [uIoc_of_le hs.1] at hp
        exact hg p (sub (Ioc_subset_Icc_self hp)))
    apply tendsto_nhds_unique (hf s hs)
    apply ((hf 0 ⟨le_rfl, hT⟩).add lim).congr'
    filter_upwards [h] with n hn
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (hn.1.mono sub)
      (fun p hp => hn.2.2.2 p ⟨hp.1, hp.2.trans_le hs.2⟩)
      ((hn.2.1.mono sub).intervalIntegrable_of_Icc hs.1)
    rw [hh, add_sub_cancel]
  have hmem : Icc 0 T ∈ 𝓝[Ici 0] t :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds ht.2)
  have hi := (h0.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc (μ := volume) ht.1
  let _ : Fact (t ∈ Icc 0 T) := ⟨mem_Icc_of_Ico ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) hi
    (h0.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (h0 t (mem_Icc_of_Ico ht))
  exact ((hd.const_add (f 0)).congr_of_mem he (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin hmem

private def domain := Ici (0 : ℝ) ×ˢ Iio (0 : ℝ)

private theorem subset_domain (hb : b < 0) (T a : ℝ) : box T a b ⊆ domain :=
  fun _ h => ⟨h.1.1, h.2.2.trans_lt hb⟩

private theorem continuous_limit (h : ∀ T > 0, ∀ a b, a < b → b < 0 → compactLimit W T a b)
    (hc : ∀ T > 0, ∀ a b, a < b → b < 0 →
      ∀ᶠ n in atTop, ContinuousOn (Function.uncurry (W n)) (box T a b)) :
    ContinuousOn (Function.uncurry (fieldLimit W)) domain := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  change 0 ≤ t at ht
  change x < 0 at hx
  obtain ⟨b, hxb, hb⟩ := exists_between hx
  have hit : 0 < t + 1 := by linarith
  have ha : x - 1 < b := by linarith
  have h₀ := TendstoUniformlyOn.continuousOn (h _ hit _ b ha hb)
    (hc _ hit _ b ha hb).frequently
  apply (h₀ (t, x) ⟨⟨ht, by linarith⟩, by linarith, hxb.le⟩).mono_of_mem_nhdsWithin
  unfold domain box
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod (inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith : t < t + 1)))
    (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) hxb))

private theorem exists_pos_bound {f : ℝ → ℝ → ℝ} (h : ContinuousOn (Function.uncurry f) domain)
    (hb : b < 0) (T a : ℝ) :
    ∃ N ≥ (0 : ℝ), ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, |f s y| ≤ N := by
  obtain ⟨N, hN⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (h.mono (subset_domain hb T a))
  exact ⟨max N 0, le_max_right .., fun s hs y hy => (Real.norm_eq_abs _).symm.le.trans
    ((hN (s, y) ⟨hs, hy⟩).trans (le_max_left ..))⟩

private structure Approx (D : ℝ) (V V' G G' : ℝ → ℝ → ℝ)
    (W Wt Y Z : ℕ → ℝ → ℝ → ℝ) : Prop where
  cv : ContinuousOn (Function.uncurry V) domain
  cv' : ContinuousOn (Function.uncurry V') domain
  cg : ContinuousOn (Function.uncurry G) domain
  cg' : ContinuousOn (Function.uncurry G') domain
  der : ∀ s ≥ 0, ∀ y < 0, HasDerivAt (V s) (V' s y) y ∧ HasDerivAt (G s) (G' s y) y
  field : ∀ T > 0, ∀ a b, a < b → b < 0 → ∀ᶠ n in atTop,
    HeatField D T a b (W n) (Wt n) (Y n) (Z n) (source V G (W n)) ∧
      ContinuousOn (Function.uncurry (Z n)) (box T a b)
  bounded : ∀ T > 0, ∀ a b, a < b → b < 0 → ∃ N ≥ (0 : ℝ),
    ∀ᶠ n in atTop, ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, |W n s y| ≤ N
  converges : ∀ s ≥ 0, ∀ y < 0,
    Tendsto (fun n => W n s y) atTop (𝓝 (fieldLimit W s y))

private theorem Approx.first (h : Approx D V V' G G' W Wt Y Z) (hD : 0 < D)
    (hS : 0 < S) (hcd : c < d) (hd : d < 0) : compactLimit W S c d ∧ compactLimit Y S c d := by
  let T := S + 1
  let a := c - 1
  obtain ⟨b, hdb, hb⟩ := exists_between hd
  have hac : a < c := sub_lt_self _ one_pos
  have hT : 0 < T := by unfold T; positivity
  have hST : S ∈ Ico 0 T := ⟨hS.le, lt_add_one _⟩
  have hab := hac.trans (hcd.trans hdb)
  obtain ⟨N, hN, hw⟩ := h.bounded T hT a b hab hb
  obtain ⟨R, hR, hv⟩ := exists_pos_bound h.cv hb T a
  obtain ⟨L, hL, hg⟩ := exists_pos_bound h.cg hb T a
  refine HeatRepresentation.uniform_limit (F := fun n => source V G (W n)) hD hST hac hcd.le hdb
    (N := N + (R * N + L)) (by positivity) ?_ ?_
  · filter_upwards [h.field T hT a b hab hb, hw] with n hn hn'
    refine ⟨hn.1.representation hD, fun s hs y hy => ⟨?_, (hn.1.dy s hs y hy).1⟩⟩
    refine add_le_add (hn' s hs y hy) ((abs_add_le ..).trans (add_le_add ?_ (hg s hs y hy)))
    rw [abs_mul]
    exact mul_le_mul (hv s hs y hy) (hn' s hs y hy) (abs_nonneg _) hR
  · intro s hs y hy
    have hu := h.converges s hs.1 y (hy.2.trans_lt hb)
    exact ⟨_, _, hu, (hu.const_mul (V s y)).add_const (G s y)⟩

private theorem Approx.second (h : Approx D V V' G G' W Wt Y Z) (hD : 0 < D)
    (hS : 0 < S) (hcd : c < d) (hd : d < 0) : compactLimit Z S c d := by
  let T := S + 1
  let a := c - 1
  obtain ⟨b, hdb, hb⟩ := exists_between hd
  have hac : a < c := sub_lt_self _ one_pos
  have hT : 0 < T := by unfold T; positivity
  have hST : S ∈ Ico 0 T := ⟨hS.le, lt_add_one _⟩
  have hab := hac.trans (hcd.trans hdb)
  have hr := h.field T hT a b hab hb
  have hY := (h.first hD hT hab hb).2
  obtain ⟨K, hK, hy⟩ := compact_bound hY (hr.mono fun _ hn => hn.1.space)
  obtain ⟨N, hN, hw⟩ := h.bounded T hT a b hab hb
  obtain ⟨R, hR, hv⟩ := exists_pos_bound h.cv hb T a
  obtain ⟨P, hP, hv'⟩ := exists_pos_bound h.cv' hb T a
  obtain ⟨L, hL, hg⟩ := exists_pos_bound h.cg' hb T a
  refine (HeatRepresentation.uniform_limit (W := Y) (F := fun n => slope V V' G' (W n) (Y n))
    hD hST hac hcd.le hdb (N := K + (P * N + R * K + L)) (by positivity) ?_ ?_).2
  · filter_upwards [hr, hy, hw] with n hn hk hn'
    have sub := subset_domain hb T a
    refine ⟨hn.1.derivative_representation hD ?_ ?_, fun s hs y hxy =>
      ⟨?_, (hn.1.dy s hs y hxy).2⟩⟩
    · exact ((((h.cv'.mono sub).mul hn.1.value).add ((h.cv.mono sub).mul hn.1.space))).add
        (h.cg'.mono sub)
    · intro s hs y hxy
      obtain ⟨dv, dg⟩ := h.der s hs.1 y (hxy.2.trans_lt hb)
      exact (dv.mul (hn.1.dy s hs y hxy).1).add dg
    · unfold slope
      refine add_le_add (hk s hs y hxy) ((abs_add_le ..).trans (add_le_add ?_ (hg s hs y hxy)))
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hv' s hs y hxy) (hn' s hs y hxy) (abs_nonneg _) hP)
        (mul_le_mul (hv s hs y hxy) (hk s hs y hxy) (abs_nonneg _) hR)
  · intro s hs y hxy
    have hu := h.converges s hs.1 y (hxy.2.trans_lt hb)
    have hy' := compact_point hY hs hxy
    exact ⟨_, _, hy', ((hu.const_mul (V' s y)).add (hy'.const_mul (V s y))).add_const (G' s y)⟩

private def rate (D : ℝ) (V G w z : ℝ → ℝ → ℝ) (s x : ℝ) :=
  -(V s x * w s x + G s x) - D * z s x

private theorem rate_cont {K : Set (ℝ × ℝ)} {z : ℝ → ℝ → ℝ} (D : ℝ)
    (hv : ContinuousOn (Function.uncurry V) K) (hg : ContinuousOn (Function.uncurry G) K)
    (hw : ContinuousOn (Function.uncurry w) K) (hz : ContinuousOn (Function.uncurry z) K) :
    ContinuousOn (Function.uncurry (rate D V G w z)) K := by
  exact ((hv.mul hw).add hg).neg.sub (continuousOn_const.mul hz)

private theorem Approx.time (h : Approx D V V' G G' W Wt Y Z) (hD : 0 < D)
    (ht : t ∈ Ico 0 T) (hab : a < b) (hb : b < 0) (hx : x ∈ Icc a b)
    (hc : ContinuousOn (Function.uncurry (rate D V G (fieldLimit W) (fieldLimit Z))) domain) :
    HasDerivWithinAt (fun s => fieldLimit W s x)
      (rate D V G (fieldLimit W) (fieldLimit Z) t x) (Ici 0) t := by
  have hT := ht.1.trans_lt ht.2
  have hz := h.second hD hT hab hb
  have hr := h.field T hT a b hab hb
  have sub := subset_domain hb T a
  have hx₀ := hx.2.trans_lt hb
  obtain ⟨N, hN, hw⟩ := h.bounded T hT a b hab hb
  obtain ⟨K, hK, hZ⟩ := compact_bound hz (hr.mono fun _ hn => hn.2)
  obtain ⟨R, hR, hv⟩ := exists_pos_bound h.cv hb T a
  obtain ⟨L, hL, hg⟩ := exists_pos_bound h.cg hb T a
  refine local_time (f' := fun n s => W n s x) (g' := fun n s => rate D V G (W n) (Z n) s x)
    (M := (R * N + L) + |D| * K) ((hc.mono sub).uncurry_right x hx) ht
    (fun s hs => h.converges s hs.1 x hx₀) ?_ ?_
  · intro s hs
    exact (((h.converges s hs.1 x hx₀).const_mul (V s x)).add_const (G s x)).neg.sub
      ((compact_point hz hs hx).const_mul D)
  filter_upwards [hr, hw, hZ] with n hn hn' hZ'
  refine ⟨hn.1.value.uncurry_right x hx,
    (rate_cont D (h.cv.mono sub) (h.cg.mono sub) hn.1.value hn.2).uncurry_right x hx,
    fun s hs => ?_, fun s hs => ?_⟩
  · unfold rate
    apply (abs_sub ..).trans
    rw [abs_neg, abs_mul]
    apply add_le_add _ (mul_le_mul_of_nonneg_left (hZ' s hs x hx) (abs_nonneg _))
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul (hv s hs x hx) (hn' s hs x hx) (abs_nonneg _) hR)
      (hg s hs x hx)
  · change HasDerivAt (fun s => W n s x) (-(source V G (W n) s x) - D * Z n s x) s
    rw [← eq_sub_of_add_eq (hn.1.eq s hs x hx)]
    exact hn.1.dt s hs x hx

/-- Let `D > 0`. On nonnegative times and negative spatial arguments, suppose the
potential `V` and forcing `G` are continuous with continuous spatial derivatives. On
every compact rectangle `[0,T] × [a,b]` with `0 < T` and `a < b < 0`, suppose the
fields are eventually uniformly bounded, have the indicated continuous spatial second
derivatives, and eventually satisfy the backward heat equation with source `V W + G`.
If they converge pointwise to `w`, then `w` has continuous partial derivatives through
the first order in time and second in space and satisfies the same equation, with the
time derivative relative to `[0,∞)` also at zero. -/
theorem backward_heat_limit (hD : 0 < D)
    (hv : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ Iio 0))
    (hv' : ContinuousOn (Function.uncurry V') (Ici 0 ×ˢ Iio 0))
    (hg : ContinuousOn (Function.uncurry G) (Ici 0 ×ˢ Iio 0))
    (hg' : ContinuousOn (Function.uncurry G') (Ici 0 ×ˢ Iio 0))
    (hd : ∀ s ≥ 0, ∀ y < 0, HasDerivAt (V s) (V' s y) y ∧ HasDerivAt (G s) (G' s y) y)
    (hr : ∀ T > 0, ∀ a b, a < b → b < 0 → ∀ᶠ n in atTop,
      HeatField D T a b (W n) (Wt n) (Y n) (Z n) (fun s x => V s x * W n s x + G s x) ∧
        ContinuousOn (Function.uncurry (Z n)) (Icc 0 T ×ˢ Icc a b))
    (hb : ∀ T > 0, ∀ a b, a < b → b < 0 → ∃ N ≥ (0 : ℝ),
      ∀ᶠ n in atTop, ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, |W n s y| ≤ N)
    (hp : ∀ s ≥ 0, ∀ y < 0, Tendsto (fun n => W n s y) atTop (𝓝 (w s y))) :
    ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ Iio 0) ∧
    ∃ wt wy wyy : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry wt) (Ici 0 ×ˢ Iio 0) ∧
      ContinuousOn (Function.uncurry wy) (Ici 0 ×ˢ Iio 0) ∧
      ContinuousOn (Function.uncurry wyy) (Ici 0 ×ˢ Iio 0) ∧
      ∀ t ≥ 0, ∀ x < 0, HasDerivWithinAt (fun s => w s x) (wt t x) (Ici 0) t ∧
        HasDerivAt (w t) (wy t x) x ∧ HasDerivAt (wy t) (wyy t x) x ∧
        wt t x + D * wyy t x + V t x * w t x = -G t x := by
  have he (s) (hs : 0 ≤ s) (y) (hy : y < 0) : fieldLimit W s y = w s y :=
    (hp s hs y hy).limUnder_eq
  have h : Approx D V V' G G' W Wt Y Z :=
    ⟨hv, hv', hg, hg', hd, hr, hb, fun s hs y hy => by rw [he s hs y hy]; exact hp s hs y hy⟩
  have hw := continuous_limit (W := W) (fun _ hT _ _ hab hb => (h.first hD hT hab hb).1)
    (fun T hT a b hab hb => (h.field T hT a b hab hb).mono fun _ hn => hn.1.value)
  have hy := continuous_limit (W := Y) (fun _ hT _ _ hab hb => (h.first hD hT hab hb).2)
    (fun T hT a b hab hb => (h.field T hT a b hab hb).mono fun _ hn => hn.1.space)
  have hz := continuous_limit (W := Z) (fun _ hT _ _ hab hb => h.second hD hT hab hb)
    (fun T hT a b hab hb => (h.field T hT a b hab hb).mono fun _ hn => hn.2)
  have htime := rate_cont D h.cv h.cg hw hz
  refine ⟨hw.congr (fun p h => (he p.1 h.1 p.2 h.2).symm),
    rate D V G (fieldLimit W) (fieldLimit Z), fieldLimit Y, fieldLimit Z, htime, hy, hz, ?_⟩
  intro t ht x hx
  obtain ⟨b, hxb, hb₀⟩ := exists_between hx
  have hax : x - 1 < x := sub_lt_self _ one_pos
  have hab := hax.trans hxb
  have hT : 0 < t + 1 := by linarith
  have ht' : t ∈ Ico 0 (t + 1) := ⟨ht, lt_add_one _⟩
  have hx' : x ∈ Ioo (x - 1) b := ⟨hax, hxb⟩
  have hh := h.field _ hT _ _ hab hb₀
  obtain ⟨hu, hv⟩ := h.first hD hT hab hb₀
  refine ⟨(h.time hD ht' hab hb₀ (mem_Icc_of_Ioo hx') htime).congr_of_mem
    (fun s hs => (he s hs x hx).symm) ht, ?_, ?_, ?_⟩
  · apply (compact_deriv hu hv (hh.mono fun _ hn s hs y hy => (hn.1.dy s hs y hy).1)
      (mem_Icc_of_Ico ht') hx').congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (he t ht y hy).symm
  · exact compact_deriv hv (h.second hD hT hab hb₀)
      (hh.mono fun _ hn s hs y hy => (hn.1.dy s hs y hy).2) (mem_Icc_of_Ico ht') hx'
  · unfold rate
    rw [he t ht x hx]
    ring

end

end Domains.Biology.CancerGenomics.DetectionDelay
