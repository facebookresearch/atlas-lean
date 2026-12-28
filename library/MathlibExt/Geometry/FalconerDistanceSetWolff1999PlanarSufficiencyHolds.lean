/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FalconerDistanceSet
import MathlibExt.Geometry.Falconer1985
import MathlibExt.Geometry.FalconerDistanceSetLowerBound
import MathlibExt.Geometry.FalconerLatticeExamples
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Wolff's planar distance set theorem

A compact subset of the plane with Hausdorff dimension greater than `4 / 3` has a distance set of
positive Lebesgue measure.

## Main definitions

* `FalconerDistanceSetWanted.wolff1999PlanarSufficiency`: the statement as a proposition.

## Main results

* `FalconerDistanceSetWanted.wolff1999PlanarSufficiency_holds`: the proposition holds.

## Proof outline

Finitely supported probability weights on the set satisfy a ball condition with an exponent above
`4 / 3`, down to any prescribed scale. The quadratic form dual to restricting their Fourier
transform to a circle is estimated on pairs of arcs: separated arcs use orthogonality on strips
and polar coordinates, very short arcs use the ball condition, and halving arcs repeatedly gives
the whole circle with a logarithmic loss. Hence the circular averages of the squared transform
decay up to the reciprocal scale `δ * R ≤ 1`. If the distance set were null, a smooth radial
function equal to one on all differences of
points of the set could have arbitrarily small square mass. Fourier inversion and Plancherel's
theorem, with the decay summed over dyadic annuli, contradict this.

Source: GIOW, arXiv:1808.09346v1, introduction line 78, reporting Wolff (1999)
(not read; unverified).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace FalconerDistanceSetWanted

private def addr : ℕ → ℕ × ℕ → ℕ
  | 0, q => Nat.pair q.1 q.2
  | j + 1, q => 4 * addr j (q.1 / 2, q.2 / 2) + (2 * (q.1 % 2) + q.2 % 2)

private theorem addr_injective (j : ℕ) : Function.Injective (addr j) := by
  induction j with
  | zero =>
    intro q r h
    have := Nat.pair_eq_pair.mp h
    exact Prod.ext this.1 this.2
  | succ j ih =>
    intro q r h
    simp only [addr] at h
    have h1 : addr j (q.1 / 2, q.2 / 2) = addr j (r.1 / 2, r.2 / 2) := by omega
    have h2 := ih h1
    simp only [Prod.mk.injEq] at h2
    apply Prod.ext <;> omega

private noncomputable def cellIx (M : ℝ) (j : ℕ) (z : ℂ) : ℕ × ℕ :=
  (⌊(z.re + M) * 2 ^ j⌋₊, ⌊(z.im + M) * 2 ^ j⌋₊)

private noncomputable def zkey (M : ℝ) (j : ℕ) (z : ℂ) : ℕ := addr j (cellIx M j z)

private theorem zkey_add (M : ℝ) (j k : ℕ) (z : ℂ) :
    zkey M (j + k) z / 4 ^ k = zkey M j z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : zkey M (j + k + 1) z / 4 = zkey M (j + k) z := by
      have half (t : ℝ) : ⌊t * 2 ^ (j + k + 1)⌋₊ / 2 = ⌊t * 2 ^ (j + k)⌋₊ := by
        rw [← Nat.floor_div_natCast]
        congr 1
        push_cast
        rw [pow_succ]
        ring
      have hc : ((cellIx M (j + k + 1) z).1 / 2, (cellIx M (j + k + 1) z).2 / 2) =
          cellIx M (j + k) z := by
        simp only [cellIx, half]
      unfold zkey
      rw [addr, hc]
      omega
    rw [← ih, ← hs, Nat.div_div_eq_div_mul, pow_succ']
    rfl

private theorem natFloor_near {a b : ℝ} (h : a ≤ b + 1) : ⌊a⌋₊ ≤ ⌊b⌋₊ + 1 := by
  have h1 := Nat.lt_floor_add_one b
  have h2 : ⌊a⌋₊ < ⌊b⌋₊ + 2 := by
    rw [Nat.floor_lt' (by omega)]
    push_cast
    linarith
  omega

private theorem dist_of_zkey {M : ℝ} {j : ℕ} {z u : ℂ} (hz : ‖z‖ ≤ M) (hu : ‖u‖ ≤ M)
    (h : zkey M j z = zkey M j u) : dist z u ≤ 2 * (1 / 2) ^ j := by
  have hc := addr_injective j h
  simp only [cellIx, Prod.mk.injEq] at hc
  have key {a b : ℝ} (ha : 0 ≤ a + M) (hb : 0 ≤ b + M)
      (he : ⌊(a + M) * 2 ^ j⌋₊ = ⌊(b + M) * 2 ^ j⌋₊) : |a - b| ≤ (1 / 2) ^ j := by
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have e : ((1 : ℝ) / 2) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
    have a1 := Nat.floor_le (mul_nonneg ha h2.le)
    have b1 := Nat.floor_le (mul_nonneg hb h2.le)
    have a2 := Nat.lt_floor_add_one ((a + M) * 2 ^ j)
    have b2 := Nat.lt_floor_add_one ((b + M) * 2 ^ j)
    rw [he] at a1 a2
    rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_right ?_ h2 <;> nlinarith
  have nn {t : ℝ} {v : ℂ} (hv : ‖v‖ ≤ M) (ht : |t| ≤ ‖v‖) : 0 ≤ t + M := by
    linarith [neg_abs_le t]
  have h1 := key (nn hz (Complex.abs_re_le_norm z)) (nn hu (Complex.abs_re_le_norm u)) hc.1
  have h2 := key (nn hz (Complex.abs_im_le_norm z)) (nn hu (Complex.abs_im_le_norm u)) hc.2
  rw [dist_eq_norm]
  have h3 := Complex.norm_le_abs_re_add_abs_im (z - u)
  simp only [Complex.sub_re, Complex.sub_im] at h3
  linarith

private theorem exists_gauge {E : Set ℂ} {s : ℝ} (hs : 0 < s) (hd : ENNReal.ofReal s < dimH E) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∃ θ : OuterMeasure ℂ, 0 < θ E ∧
      ∀ A : Set ℂ, Metric.ediam A ≤ r → θ A ≤ Metric.ediam A ^ s := by
  have h1 : Measure.hausdorffMeasure s E = ⊤ := by
    have := hausdorffMeasure_of_lt_dimH (d := s.toNNReal) hd
    rwa [Real.coe_toNNReal _ hs.le] at this
  have h2 : OuterMeasure.mkMetric (fun r : ℝ≥0∞ ↦ r ^ s) E = ⊤ := by
    rw [← h1, Measure.hausdorffMeasure, OuterMeasure.coe_mkMetric]
  rw [OuterMeasure.mkMetric, OuterMeasure.mkMetric'] at h2
  simp only [OuterMeasure.iSup_apply] at h2
  have h3 : (0 : ℝ≥0∞) < ⨆ (r : ℝ≥0∞) (_ : r > 0),
      (OuterMeasure.mkMetric'.pre (fun A : Set ℂ ↦ Metric.ediam A ^ s) r) E := by
    rw [h2]; exact ENNReal.zero_lt_top
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp h3
  obtain ⟨hr0, hr⟩ := lt_iSup_iff.mp hr
  exact ⟨r, hr0, _, hr, fun A hA ↦ OuterMeasure.mkMetric'.pre_le hA⟩

private theorem exists_zkey_lt {E : Set ℂ} {M : ℝ} (hM : ∀ z ∈ E, ‖z‖ ≤ M) (j : ℕ) :
    ∃ N, ∀ z ∈ E, zkey M j z < N := by
  let B := ⌊2 * M * 2 ^ j⌋₊
  refine ⟨((Finset.range (B + 1) ×ˢ Finset.range (B + 1)).sup (addr j)) + 1, fun z hz ↦ ?_⟩
  have hb {t : ℝ} (ht : |t| ≤ ‖z‖) : ⌊(t + M) * 2 ^ j⌋₊ < B + 1 := by
    refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
    gcongr
    linarith [le_abs_self t, hM z hz]
  refine Nat.lt_succ_of_le (Finset.le_sup (f := addr j) ?_)
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hb (Complex.abs_re_le_norm z)),
    Finset.mem_range.mpr (hb (Complex.abs_im_le_norm z))⟩

private theorem exists_spread {E : Set ℂ} (hE : IsCompact E) {s : ℝ} (hs : 0 < s)
    (hd : ENNReal.ofReal s < dimH E) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∃ (N : ℕ) (x : ℕ → ℂ) (w : ℕ → ℝ),
      (∀ c, x c ∈ E) ∧ (∀ c, 0 ≤ w c) ∧ ∑ c ∈ Finset.range N, w c = 1 ∧
      ∀ (y : ℂ) (ρ : ℝ), (1 / 2) ^ n ≤ ρ →
        ∑ c ∈ Finset.range N with ‖x c - y‖ < ρ, w c ≤ K * ρ ^ s := by
  classical
  obtain ⟨r, hr, θ, hθ, hbound⟩ := exists_gauge hs hd
  obtain ⟨M, hM⟩ := hE.isBounded.exists_norm_le
  obtain ⟨z₀, hz₀⟩ : E.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    simp at hθ
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, ENNReal.ofReal (2 * (1 / 2) ^ j₀) ≤ r := by
    have h1 : Filter.Tendsto (fun j : ℕ ↦ ENNReal.ofReal (2 * (1 / 2) ^ j)) Filter.atTop
        (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul 2
      simpa using ENNReal.tendsto_ofReal this
    exact ((h1.eventually (gt_mem_nhds hr)).exists).imp fun _ h ↦ h.le
  have cellBound (j c : ℕ) (hj : j₀ ≤ j) :
      θ (E ∩ {z | zkey M j z = c}) ≤ ENNReal.ofReal ((2 * (1 / 2) ^ j) ^ s) := by
    have hdiam : Metric.ediam (E ∩ {z | zkey M j z = c}) ≤ ENNReal.ofReal (2 * (1 / 2) ^ j) := by
      refine Metric.ediam_le fun z hz u hu ↦ ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (dist_of_zkey (hM z hz.1) (hM u hu.1) (hz.2.trans hu.2.symm))
    have hle : ENNReal.ofReal (2 * (1 / 2) ^ j) ≤ r := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hj₀
      gcongr 2 * ?_
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    refine (hbound _ (hdiam.trans hle)).trans ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]
    exact ENNReal.rpow_le_rpow hdiam hs.le
  have hfin : θ E ≠ ⊤ := by
    obtain ⟨N, hN⟩ := exists_zkey_lt hM j₀
    have hcov : E ⊆ ⋃ c ∈ Finset.range N, E ∩ {z | zkey M j₀ z = c} := fun z hz ↦ by
      simp only [Set.mem_iUnion]
      exact ⟨_, Finset.mem_range.mpr (hN z hz), hz, rfl⟩
    refine ne_top_of_le_ne_top ?_ ((measure_mono hcov).trans (measure_biUnion_finset_le _ _))
    refine ENNReal.sum_ne_top.mpr fun c _ ↦ ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cellBound j₀ c le_rfl)
  have hfin' (A : Set ℂ) : θ (E ∩ A) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  set m := (θ E).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hθ.ne' hfin
  refine ⟨9 * 4 ^ s / m + (2 ^ j₀) ^ s, by positivity, fun n₀ ↦ ?_⟩
  -- it is enough to treat fine scales
  obtain ⟨n, hn₀, hn⟩ : ∃ n, n₀ ≤ n ∧ j₀ ≤ n := ⟨max n₀ j₀, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨N, hN⟩ := exists_zkey_lt hM n
  let T (c : ℕ) : ℝ := (θ (E ∩ {z | zkey M n z < c})).toReal
  have Tmono (c d : ℕ) (h : c ≤ d) : T c ≤ T d :=
    ENNReal.toReal_mono (hfin' _) (measure_mono fun z hz ↦ ⟨hz.1, lt_of_lt_of_le hz.2 h⟩)
  have T0 : T 0 = 0 := by simp [T]
  have TN : T N = m := by
    have : E ∩ {z | zkey M n z < N} = E := Set.inter_eq_left.mpr hN
    simp only [T, this, hm]
  let x (c : ℕ) : ℂ := if h : ∃ z ∈ E, zkey M n z = c then h.choose else z₀
  have hx (c : ℕ) : x c ∈ E := by
    dsimp only [x]
    split_ifs with h
    · exact h.choose_spec.1
    · exact hz₀
  let w (c : ℕ) : ℝ := (T (c + 1) - T c) / m
  have hw (c : ℕ) : 0 ≤ w c := div_nonneg (sub_nonneg.mpr (Tmono _ _ (Nat.le_succ c))) hm0.le
  have hxw (c : ℕ) (hc : w c ≠ 0) : zkey M n (x c) = c := by
    have h : ∃ z ∈ E, zkey M n z = c := by
      by_contra! h
      apply hc
      have : E ∩ {z | zkey M n z < c + 1} = E ∩ {z | zkey M n z < c} := by
        ext z
        refine and_congr_right fun hz ↦ ?_
        have := h z hz
        change zkey M n z < c + 1 ↔ zkey M n z < c
        omega
      simp only [w, T]
      rw [this, sub_self, zero_div]
    simp only [x, dite_eq_left h]
    exact h.choose_spec.2
  have total : ∑ c ∈ Finset.range N, w c = 1 := by
    simp only [w]
    rw [← Finset.sum_div, Finset.sum_range_sub, T0, TN, sub_zero, div_self hm0.ne']
  -- the mass of a coarser cell telescopes
  have block (j b : ℕ) (hj : j₀ ≤ j) (hjn : j ≤ n) :
      ∑ c ∈ Finset.range N with c / 4 ^ (n - j) = b, w c ≤ (2 * (1 / 2) ^ j) ^ s / m := by
    set P := 4 ^ (n - j) with hP
    have hP0 : 0 < P := by positivity
    have hsub : (Finset.range N).filter (fun c ↦ c / P = b) ⊆ Finset.Ico (b * P) ((b + 1) * P) := by
      intro c hc
      have h1 := (Finset.mem_filter.mp hc).2
      have h2 := Nat.div_mul_le_self c P
      have h3 := (Nat.div_lt_iff_lt_mul hP0).mp (Nat.lt_succ_of_le h1.le)
      rw [h1] at h2
      exact Finset.mem_Ico.mpr ⟨h2, h3⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ ↦ hw c).trans ?_
    simp only [w]
    rw [← Finset.sum_div, Finset.sum_Ico_sub _ (by gcongr; omega)]
    gcongr
    have h1 : E ∩ {z | zkey M n z < (b + 1) * P} ⊆
        (E ∩ {z | zkey M n z < b * P}) ∪ (E ∩ {z | zkey M j z = b}) := by
      rintro z ⟨hz, hz'⟩
      by_cases h : zkey M n z < b * P
      · exact Or.inl ⟨hz, h⟩
      · refine Or.inr ⟨hz, ?_⟩
        have e := zkey_add M j (n - j) z
        rw [Nat.add_sub_cancel' hjn] at e
        change zkey M j z = b
        rw [← e]
        exact Nat.div_eq_of_lt_le (not_lt.mp h) hz'
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin' _, hfin' _⟩)
      ((measure_mono h1).trans (measure_union_le _ _))
    rw [ENNReal.toReal_add (hfin' _) (hfin' _)] at h2
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (cellBound j b hj)
    rw [ENNReal.toReal_ofReal (by positivity)] at h3
    simp only [T]
    linarith
  refine ⟨N, x, w, hx, hw, total, fun y ρ hρ ↦ ?_⟩
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hρs : 0 < ρ ^ s := Real.rpow_pos_of_pos hρ0 s
  by_cases hbig : 1 < ρ * 2 ^ j₀
  · have h1 : ∑ c ∈ Finset.range N with ‖x c - y‖ < ρ, w c ≤ 1 :=
      total ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ ↦ hw c
    have h2 : 1 ≤ (2 ^ j₀) ^ s * ρ ^ s := by
      rw [← Real.mul_rpow (by positivity) hρ0.le]
      exact Real.one_le_rpow (by linarith) hs.le
    have h3 : 0 ≤ 9 * 4 ^ s / m * ρ ^ s := by positivity
    linarith
  push Not at hbig
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (x := 1 / ρ) (y := (2 : ℝ))
    ((one_le_div hρ0).mpr (le_trans (le_mul_of_one_le_right hρ0.le (one_le_pow₀ (by norm_num)))
      hbig)) (by norm_num)
  rw [le_div_iff₀ hρ0] at hk
  rw [div_lt_iff₀ hρ0, pow_succ] at hk'
  have hhalf (j : ℕ) : ((1 : ℝ) / 2) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
  have hkn : k ≤ n := by
    by_contra! h
    have h1 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
    have h2 : ((1 : ℝ) / 2) ^ n ≤ ρ := le_trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn₀) hρ
    have h3 := hhalf n
    have h4 : (0 : ℝ) < 2 ^ n := by positivity
    rw [pow_succ] at h1
    nlinarith
  have hjk : j₀ ≤ k := by
    by_contra! h
    have h1 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ j₀ := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at h1
    nlinarith
  let Q := Finset.Icc ((cellIx M k y).1 - 1) ((cellIx M k y).1 + 1) ×ˢ
    Finset.Icc ((cellIx M k y).2 - 1) ((cellIx M k y).2 + 1)
  have hQ : (Q.card : ℝ) ≤ 9 := by
    have : Q.card ≤ 3 * 3 := by
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      apply Nat.mul_le_mul <;> omega
    exact_mod_cast this
  have cover (c : ℕ) (hc : w c ≠ 0) (hy : ‖x c - y‖ < ρ) :
      ∃ q ∈ Q, c / 4 ^ (n - k) = addr k q := by
    refine ⟨cellIx M k (x c), ?_, ?_⟩
    · have h2 : (0 : ℝ) < 2 ^ k := by positivity
      have near {a b : ℝ} (h : |a - b| ≤ ‖x c - y‖) :
          ⌊(a + M) * 2 ^ k⌋₊ ≤ ⌊(b + M) * 2 ^ k⌋₊ + 1 ∧
          ⌊(b + M) * 2 ^ k⌋₊ ≤ ⌊(a + M) * 2 ^ k⌋₊ + 1 := by
        have h' := abs_le.mp (h.trans hy.le)
        constructor <;> apply natFloor_near <;> nlinarith
      have hr := near (Complex.abs_re_le_norm (x c - y))
      have hi := near (Complex.abs_im_le_norm (x c - y))
      simp only [Q, Finset.mem_product, Finset.mem_Icc, cellIx]
      omega
    · have e := zkey_add M k (n - k) (x c)
      rw [Nat.add_sub_cancel' hkn, hxw c hc] at e
      exact e
  have hle : ∑ c ∈ Finset.range N with ‖x c - y‖ < ρ, w c ≤
      ∑ q ∈ Q, ∑ c ∈ Finset.range N with c / 4 ^ (n - k) = addr k q, w c := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hnn (q) (_ : q ∈ Q) : 0 ≤ if c / 4 ^ (n - k) = addr k q then w c else 0 := by
      split_ifs <;> simp [hw c]
    split_ifs with h
    · by_cases hc : w c = 0
      · rw [hc]; simp
      · obtain ⟨q, hq, hq'⟩ := cover c hc h
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hq)
        simp [hq']
    · exact Finset.sum_nonneg hnn
  have h4 : (2 * (1 / 2) ^ k) ^ s ≤ 4 ^ s * ρ ^ s := by
    rw [← Real.mul_rpow (by norm_num) hρ0.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hs.le
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    refine le_of_mul_le_mul_right ?_ h2
    nlinarith [hhalf k]
  calc
    _ ≤ ∑ q ∈ Q, (2 * (1 / 2) ^ k) ^ s / m :=
      hle.trans (Finset.sum_le_sum fun q _ ↦ block k _ hjk hkn)
    _ = Q.card * ((2 * (1 / 2) ^ k) ^ s / m) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * (4 ^ s * ρ ^ s / m) := by gcongr
    _ = 9 * 4 ^ s / m * ρ ^ s := by ring
    _ ≤ _ := by
      rw [add_mul]
      have : (0 : ℝ) ≤ (2 ^ j₀) ^ s * ρ ^ s := by positivity
      linarith

private noncomputable def wv (y ξ : ℂ) : ℂ :=
  Complex.exp ((2 * Real.pi * (y.re * ξ.re + y.im * ξ.im) : ℝ) * Complex.I)

private theorem norm_wv (y ξ : ℂ) : ‖wv y ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem wv_add (y z ξ : ℂ) : wv (y + z) ξ = wv y ξ * wv z ξ := by
  unfold wv
  rw [← Complex.exp_add]
  congr 1
  push_cast [Complex.add_re, Complex.add_im]
  ring

private theorem wv_sub_right (y ξ η : ℂ) :
    wv y ξ * (starRingEnd ℂ) (wv y η) = wv y (ξ - η) := by
  unfold wv
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.sub_re, Complex.sub_im]
  push_cast
  ring

private theorem continuous_wv (y : ℂ) : Continuous (wv y) := by
  unfold wv
  fun_prop

private theorem continuous_wv_left (ξ : ℂ) : Continuous (fun y ↦ wv y ξ) := by
  unfold wv
  fun_prop

private theorem fourierInv_eq_wv (f : ℂ → ℂ) (ξ : ℂ) :
    FourierTransformInv.fourierInv f ξ = ∫ v, wv v ξ * f v := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [smul_eq_mul, wv, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  congr 4
  ring

private noncomputable def hat {ι : Type*} (S : Finset ι) (x : ι → ℂ) (l : ι → ℂ) (ξ : ℂ) : ℂ :=
  ∑ i ∈ S, l i * wv (x i) ξ

private theorem continuous_hat {ι : Type*} (S : Finset ι) (x : ι → ℂ) (l : ι → ℂ) :
    Continuous (hat S x l) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_wv (x i))

/-- A smooth compactly supported window in `[0, 1]` supported in `(-a, a) × (-b, b)` with
integral in `[a * b, 4 * (a * b)]`. -/
private theorem exists_window {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ G : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ (∀ y, 0 ≤ G y) ∧ (∀ y, G y ≤ 1) ∧
      (∀ y, G y ≠ 0 → |y.re| < a ∧ |y.im| < b) ∧ a * b ≤ ∫ y, G y ∧ ∫ y, G y ≤ 4 * (a * b) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let G (y : ℂ) : ℝ := φ (y.re / a) * φ (y.im / b)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℂ ↦ y.re / a) :=
      Complex.reCLM.contDiff.div_const a
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℂ ↦ y.im / b) :=
      Complex.imCLM.contDiff.div_const b
    exact (φ.contDiff.comp h1).mul (φ.contDiff.comp h2)
  have hsupp (y : ℂ) (hy : G y ≠ 0) : |y.re| < a ∧ |y.im| < b := by
    have key {t c : ℝ} (hc : 0 < c) (h : φ (t / c) ≠ 0) : |t| < c := by
      have : t / c ∈ Function.support φ := h
      rw [φ.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
        abs_of_pos hc, div_lt_one hc] at this
      exact this
    exact ⟨key ha (left_ne_zero_of_mul hy), key hb (right_ne_zero_of_mul hy)⟩
  have h0 (y : ℂ) : 0 ≤ G y := mul_nonneg φ.nonneg φ.nonneg
  have h1 (y : ℂ) : G y ≤ 1 :=
    (mul_le_mul φ.le_one φ.le_one φ.nonneg zero_le_one).trans_eq (one_mul 1)
  let Q (r : ℝ) : Set ℂ := Set.Icc (-(r * a)) (r * a) ×ℂ Set.Icc (-(r * b)) (r * b)
  have hQvol (r : ℝ) (hr : 0 < r) : volume (Q r) = ENNReal.ofReal (4 * r ^ 2 * (a * b)) := by
    have e : Q r = Complex.measurableEquivRealProd ⁻¹'
        (Set.Icc (-(r * a)) (r * a) ×ˢ Set.Icc (-(r * b)) (r * b)) := rfl
    rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by nlinarith [mul_pos hr ha])]
    congr 1
    ring
  have hQc (r : ℝ) : IsCompact (Q r) := isCompact_Icc.reProdIm isCompact_Icc
  have hc : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact (hQc 1) fun y hy ↦ ?_
    have := hsupp y hy
    rw [abs_lt, abs_lt] at this
    simp only [Q, Complex.mem_reProdIm, Set.mem_Icc]
    constructor <;> constructor <;> linarith [this.1.1, this.1.2, this.2.1, this.2.2]
  have hint : Integrable G := hG.continuous.integrable_of_hasCompactSupport hc
  refine ⟨G, hG, hc, h0, h1, hsupp, ?_, ?_⟩
  · have e : ∫ y in Q (1 / 2), G y = a * b := by
      have : ∀ y ∈ Q (1 / 2), G y = 1 := by
        intro y hy
        simp only [Q, Complex.mem_reProdIm, Set.mem_Icc] at hy
        have key {t c : ℝ} (hc : 0 < c) (h : -(1 / 2 * c) ≤ t ∧ t ≤ 1 / 2 * c) :
            φ (t / c) = 1 := by
          apply φ.one_of_mem_closedBall
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hc,
            div_le_iff₀ hc]
          exact abs_le.mpr h
        simp only [G, key ha hy.1, key hb hy.2, mul_one]
      rw [setIntegral_congr_fun (hQc _).measurableSet this, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real, hQvol _ (by norm_num), ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [← e]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall h0)
  · have e : ∫ y, G y = ∫ y in Q 1, G y := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      by_contra h
      have := hsupp y h
      rw [abs_lt, abs_lt] at this
      apply hy
      simp only [Q, Complex.mem_reProdIm, Set.mem_Icc]
      constructor <;> constructor <;> linarith [this.1.1, this.1.2, this.2.1, this.2.2]
    rw [e]
    calc
      _ ≤ ∫ _ in Q 1, (1 : ℝ) := setIntegral_mono hint.integrableOn
        (integrableOn_const (hQc 1).measure_lt_top.ne) h1
      _ = 4 * (a * b) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hQvol _ (by norm_num),
          ENNReal.toReal_ofReal (by positivity)]
        ring

/-- The square mass of a trigonometric sum on a box of frequencies is controlled by the
largest mass of a dual box. -/
private theorem hat_box {ι : Type*} (S : Finset ι) (x : ι → ℂ) (w : ι → ℝ) (l : ι → ℂ)
    (hl : ∀ i ∈ S, ‖l i‖ ≤ w i) {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A)
    (hbox : ∀ y : ℂ, ∑ i ∈ S with |y.re - (x i).re| < a ∧ |y.im - (x i).im| < b, w i ≤ A)
    {Ξ : Set ℂ} (hΞ : MeasurableSet Ξ)
    (hΞ' : ∀ ξ ∈ Ξ, 2 * Real.pi * (a * |ξ.re| + b * |ξ.im|) ≤ 1) :
    ∫⁻ ξ in Ξ, ENNReal.ofReal (‖hat S x l ξ‖ ^ 2) ≤
      ENNReal.ofReal (16 * A * (∑ i ∈ S, w i) / (a * b)) := by
  classical
  obtain ⟨G, hG, hGc, hG0, hG1, hGs, hGl, hGu⟩ := exists_window ha hb
  have hGi : Integrable G := hG.continuous.integrable_of_hasCompactSupport hGc
  have hw (i) (hi : i ∈ S) : 0 ≤ w i := (norm_nonneg _).trans (hl i hi)
  let f (y : ℂ) : ℂ := ∑ i ∈ S, l i * (G (y - x i) : ℂ)
  have hGt (i : ι) : HasCompactSupport (fun y ↦ (G (y - x i) : ℂ)) :=
    (hGc.comp_homeomorph (Homeomorph.subRight (x i))).comp_left (g := fun t : ℝ ↦ (t : ℂ)) rfl
  have hGd (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (G (y - x i) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hG.comp (contDiff_id.sub contDiff_const))
  have hfd : ContDiff ℝ (⊤ : ℕ∞) f := ContDiff.sum fun i _ ↦ contDiff_const.mul (hGd i)
  have hfc : HasCompactSupport f := by
    have h (T : Finset ι) : HasCompactSupport (fun y ↦ ∑ i ∈ T, l i * (G (y - x i) : ℂ)) := by
      induction T using Finset.induction_on with
      | empty => simpa using! HasCompactSupport.zero
      | insert i T hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((hGt i).mul_left (f := fun _ ↦ l i)).add ih
    exact h S
  let F : SchwartzMap ℂ ℂ := hfc.toSchwartzMap hfd
  have hF (y : ℂ) : F y = f y := rfl
  let c (ξ : ℂ) : ℂ := ∫ v, wv v ξ * (G v : ℂ)
  have hwi (ξ : ℂ) : Integrable (fun v ↦ wv v ξ * (G v : ℂ)) := by
    refine (hGi.ofReal (𝕜 := ℂ)).bdd_mul (c := 1)
      (continuous_wv_left ξ).aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
    exact (norm_wv v ξ).le
  have hFhat (ξ : ℂ) : FourierTransformInv.fourierInv (F : ℂ → ℂ) ξ = hat S x l ξ * c ξ := by
    rw [fourierInv_eq_wv]
    have e1 (v : ℂ) : wv v ξ * F v = ∑ i ∈ S, l i * (wv v ξ * (G (v - x i) : ℂ)) := by
      rw [hF, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have e2 (i : ι) (v : ℂ) : wv v ξ * (G (v - x i) : ℂ) =
        wv (x i) ξ * (wv (v - x i) ξ * (G (v - x i) : ℂ)) := by
      rw [← mul_assoc, ← wv_add, add_sub_cancel]
    simp only [e1]
    rw [integral_finsetSum]
    · unfold hat
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]
      simp only [e2]
      rw [integral_const_mul, integral_sub_right_eq_self (fun v ↦ wv v ξ * (G v : ℂ)) (x i)]
      ring
    · intro i _
      simp only [e2]
      exact (((hwi ξ).comp_sub_right (x i)).const_mul _).const_mul _
  have hc (ξ : ℂ) (hξ : ξ ∈ Ξ) : a * b / 2 ≤ ‖c ξ‖ := by
    have h1 : (c ξ).re = ∫ v, (wv v ξ * (G v : ℂ)).re := (integral_re (hwi ξ)).symm
    have h2 : ∫ v, 1 / 2 * G v ≤ (c ξ).re := by
      rw [h1]
      refine integral_mono (hGi.const_mul _) (hwi ξ).re fun v ↦ ?_
      change 1 / 2 * G v ≤ (wv v ξ * (G v : ℂ)).re
      rw [Complex.re_mul_ofReal]
      by_cases hv : G v = 0
      · simp [hv]
      refine mul_le_mul_of_nonneg_right ?_ (hG0 v)
      have hv' := hGs v hv
      have hre : (wv v ξ).re = Real.cos (2 * Real.pi * (v.re * ξ.re + v.im * ξ.im)) := by
        unfold wv
        rw [Complex.exp_ofReal_mul_I_re]
      have hb1 : |2 * Real.pi * (v.re * ξ.re + v.im * ξ.im)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        refine le_trans ?_ (hΞ' ξ hξ)
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hv'.1.le (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hv'.2.le (abs_nonneg _))
      rw [hre]
      have h3 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (v.re * ξ.re + v.im * ξ.im))
      have h4 := sq_le_one_iff_abs_le_one _ |>.mpr hb1
      linarith
    rw [integral_const_mul] at h2
    linarith [Complex.re_le_norm (c ξ)]
  have hsq (H : SchwartzMap ℂ ℂ) : ENNReal.ofReal (∫ ξ, ‖H ξ‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (‖H ξ‖ ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm H.continuous.aestronglyMeasurable).mp (H.memLp 2))
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
  have hpl : ∫⁻ ξ, ENNReal.ofReal (‖hat S x l ξ * c ξ‖ ^ 2) = ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) := by
    have h1 := hsq F
    have h2 := hsq (FourierTransform.fourier F)
    rw [SchwartzMap.integral_norm_sq_fourier, h1] at h2
    simp only [hF] at h2
    rw [h2, ← lintegral_neg_eq_self]
    refine lintegral_congr fun ξ ↦ ?_
    rw [← hFhat, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe, neg_neg]
  have hfb : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ≤
      ENNReal.ofReal (A * ((∑ i ∈ S, w i) * (4 * (a * b)))) := by
    let g (y : ℂ) : ℝ := ∑ i ∈ S, w i * G (y - x i)
    have hg0 (y : ℂ) : 0 ≤ g y := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hG0 _)
    have hgi : Integrable g := integrable_finsetSum _ fun i _ ↦
      (hGi.comp_sub_right (x i)).const_mul (w i)
    have hfg (y : ℂ) : ‖f y‖ ≤ g y := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG0 _)]
      exact mul_le_mul_of_nonneg_right (hl i hi) (hG0 _)
    have hgA (y : ℂ) : g y ≤ A := by
      refine le_trans ?_ (hbox y)
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      split_ifs with h
      · exact mul_le_of_le_one_right (hw i hi) (hG1 _)
      · have : G (y - x i) = 0 := by
          by_contra h'
          exact h (by simpa using hGs _ h')
        rw [this, mul_zero]
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (A * g y) := by
        refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
        rw [sq]
        exact mul_le_mul ((hfg y).trans (hgA y)) (hfg y) (norm_nonneg _) hA
      _ = ENNReal.ofReal (∫ y, A * g y) := (ofReal_integral_eq_lintegral_ofReal
        (hgi.const_mul A) (Filter.Eventually.of_forall fun y ↦ mul_nonneg hA (hg0 y))).symm
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        gcongr
        simp only [g]
        rw [integral_finsetSum _ fun i _ ↦ (hGi.comp_sub_right (x i)).const_mul (w i),
          Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [integral_const_mul, integral_sub_right_eq_self G (x i)]
        exact mul_le_mul_of_nonneg_left hGu (hw i hi)
  have hab : 0 < a * b := mul_pos ha hb
  calc
    _ ≤ ∫⁻ ξ in Ξ, ENNReal.ofReal (4 / (a * b) ^ 2) *
        ENNReal.ofReal (‖hat S x l ξ * c ξ‖ ^ 2) := by
      refine setLIntegral_mono' hΞ fun ξ hξ ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, mul_pow ‖hat S x l ξ‖]
      have h1 : (a * b / 2) ^ 2 ≤ ‖c ξ‖ ^ 2 := by
        gcongr
        exact hc ξ hξ
      calc
        _ = 4 / (a * b) ^ 2 * (‖hat S x l ξ‖ ^ 2 * (a * b / 2) ^ 2) := by
          field_simp
          ring
        _ ≤ _ := by gcongr
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (4 / (a * b) ^ 2) * ENNReal.ofReal (‖hat S x l ξ * c ξ‖ ^ 2) :=
      setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (4 / (a * b) ^ 2) *
        ENNReal.ofReal (A * ((∑ i ∈ S, w i) * (4 * (a * b)))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hpl]
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring

private structure Nice (g : ℝ → ℂ) (a b : ℝ) : Prop where
  meas : Measurable g
  bdd : ∃ B, ∀ t, ‖g t‖ ≤ B
  supp : ∀ t, g t ≠ 0 → t ∈ Set.Icc a b

private noncomputable def nsq (g : ℝ → ℂ) : ℝ := ∫ t, ‖g t‖ ^ 2

private theorem nsq_nonneg (g : ℝ → ℂ) : 0 ≤ nsq g := integral_nonneg fun _ ↦ by positivity

private theorem integrable_of_box {E : Type*} [NormedAddCommGroup E] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) {B : ℝ} (hB : ∀ t, ‖f t‖ ≤ B)
    {T : Set α} (hT : μ T ≠ ⊤) (hs : ∀ t, f t ≠ 0 → t ∈ T) : Integrable f μ := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := T) hs]
  exact Measure.integrableOn_of_bounded hT hf (Filter.Eventually.of_forall hB)

private theorem Nice.integrable {g : ℝ → ℂ} {a b : ℝ} (hg : Nice g a b) : Integrable g := by
  obtain ⟨B, hB⟩ := hg.bdd
  exact integrable_of_box hg.meas.aestronglyMeasurable hB isCompact_Icc.measure_lt_top.ne hg.supp

private theorem Nice.integrable_sq {g : ℝ → ℂ} {a b : ℝ} (hg : Nice g a b) :
    Integrable (fun t ↦ ‖g t‖ ^ 2) := by
  obtain ⟨B, hB⟩ := hg.bdd
  refine integrable_of_box (hg.meas.norm.pow_const 2).aestronglyMeasurable (B := B ^ 2)
    (fun t ↦ ?_) isCompact_Icc.measure_lt_top.ne (T := Set.Icc a b) fun t ht ↦ hg.supp t ?_
  · rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB t) 2
  · rintro h
    simp [h] at ht

/-- Multiplying by a measurable `q` with `‖q t‖ ≤ C` on `[a, b]` keeps `Nice` and gives
`nsq (q * g) ≤ C ^ 2 * nsq g`. -/
private theorem Nice.mul {g : ℝ → ℂ} {a b : ℝ} (hg : Nice g a b) {q : ℝ → ℂ} (hq : Measurable q)
    {C : ℝ} (hC : ∀ t ∈ Set.Icc a b, ‖q t‖ ≤ C) :
    Nice (fun t ↦ q t * g t) a b ∧ nsq (fun t ↦ q t * g t) ≤ C ^ 2 * nsq g := by
  obtain ⟨B, hB⟩ := hg.bdd
  have hs (t : ℝ) (ht : q t * g t ≠ 0) : t ∈ Set.Icc a b := hg.supp t (right_ne_zero_of_mul ht)
  have hb (t : ℝ) : ‖q t * g t‖ ≤ |C| * ‖g t‖ := by
    by_cases h : g t = 0
    · simp [h]
    · rw [norm_mul]
      gcongr
      exact (hC t (hg.supp t h)).trans (le_abs_self C)
  have hn : Nice (fun t ↦ q t * g t) a b :=
    ⟨hq.mul hg.meas, ⟨|C| * B, fun t ↦ (hb t).trans (by gcongr; exact hB t)⟩, hs⟩
  refine ⟨hn, ?_⟩
  unfold nsq
  rw [← integral_const_mul]
  refine integral_mono hn.integrable_sq (hg.integrable_sq.const_mul _) fun t ↦ ?_
  change ‖q t * g t‖ ^ 2 ≤ C ^ 2 * ‖g t‖ ^ 2
  rw [← sq_abs C, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2

private theorem bessel {s : ℝ} (hs : 0 < s) {f : ℝ → ℂ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ v ∈ Set.Ioc 0 s, ‖f v‖ ≤ B) (F : Finset ℤ) :
    ∑ m ∈ F, ‖∫ v in Set.Ioc 0 s, f v * Complex.exp ((-(m * v / s) : ℝ) * Complex.I)‖ ^ 2 ≤
      2 * Real.pi * s * ∫ v in Set.Ioc 0 s, ‖f v‖ ^ 2 := by
  have hp := Real.pi_pos
  set T := 2 * Real.pi * s with hT
  have hT0 : 0 < T := by positivity
  have hsT : s ≤ T := by nlinarith [Real.two_le_pi]
  let h : ℝ → ℂ := (Set.Ioc 0 s).indicator f
  have hsub : Set.Ioc 0 s ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right hsT
  have hh : MemLp h 2 (volume.restrict (Set.Ioc 0 T)) := by
    refine MemLp.of_bound (hf.indicator measurableSet_Ioc).aestronglyMeasurable |B|
      (Filter.Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Set.Ioc 0 s
    · simp only [h, Set.indicator_of_mem hv]
      exact (hB v hv).trans (le_abs_self B)
    · simp [h, Set.indicator_of_notMem hv]
  have hsum := hasSum_sq_fourierCoeffOn hT0 hh
  have hle := sum_le_hasSum F (fun i _ ↦ by positivity) hsum
  have hcoef (m : ℤ) : fourierCoeffOn hT0 h m =
      (T⁻¹ : ℂ) * ∫ v in Set.Ioc 0 s, f v * Complex.exp ((-(m * v / s) : ℝ) * Complex.I) := by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hT0.le, sub_zero, one_div,
      Complex.real_smul, Complex.ofReal_inv]
    congr 1
    have e (v : ℝ) : fourier (-m) (v : AddCircle T) • h v = (Set.Ioc 0 s).indicator
        (fun v ↦ f v * Complex.exp ((-(m * v / s) : ℝ) * Complex.I)) v := by
      by_cases hv : v ∈ Set.Ioc 0 s
      · simp only [h, Set.indicator_of_mem hv, smul_eq_mul]
        rw [mul_comm, fourier_coe_apply]
        congr 2
        rw [hT]
        have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
        push_cast
        field_simp
      · simp [h, Set.indicator_of_notMem hv]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  have hnorm : ∫ v in (0 : ℝ)..T, ‖h v‖ ^ 2 = ∫ v in Set.Ioc 0 s, ‖f v‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT0.le]
    have e (v : ℝ) : ‖h v‖ ^ 2 = (Set.Ioc 0 s).indicator (fun v ↦ ‖f v‖ ^ 2) v := by
      by_cases hv : v ∈ Set.Ioc 0 s
      · simp only [h, Set.indicator_of_mem hv]
      · simp [h, Set.indicator_of_notMem hv]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  simp only [hcoef, hnorm, norm_mul, mul_pow, sub_zero, smul_eq_mul] at hle
  rw [← Finset.mul_sum, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT0.le] at hle
  have := mul_le_mul_of_nonneg_left hle (sq_nonneg T)
  rw [← mul_assoc, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul] at this
  refine this.trans (le_of_eq ?_)
  field_simp

private noncomputable def ker (s : ℝ) (ψ : ℝ → ℝ) (g : ℝ → ℂ) (m : ℤ) (p : ℝ × ℝ) : ℂ :=
  ((ψ p.2 : ℂ) * g (p.1 - p.2)) * Complex.exp ((-(m * p.2 / s) : ℝ) * Complex.I)

/-- Averages over a short window of a modulated profile. -/
private noncomputable def avg (s : ℝ) (ψ : ℝ → ℝ) (g : ℝ → ℂ) (m : ℤ) (t : ℝ) : ℂ :=
  (s⁻¹ : ℝ) * ∫ v in Set.Ioc 0 s, ker s ψ g m (t, v)

private theorem measurable_ker {s : ℝ} {ψ : ℝ → ℝ} (hψ : Measurable ψ) {g : ℝ → ℂ}
    (hg : Measurable g) (m : ℤ) : Measurable (ker s ψ g m) := by
  unfold ker
  fun_prop

private theorem norm_ker_le {s : ℝ} {ψ : ℝ → ℝ} (hψ1 : ∀ v ∈ Set.Ioc 0 s, |ψ v| ≤ 1)
    (g : ℝ → ℂ) (m : ℤ) (t : ℝ) {v : ℝ} (hv : v ∈ Set.Ioc 0 s) :
    ‖ker s ψ g m (t, v)‖ ≤ ‖g (t - v)‖ := by
  unfold ker
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 v hv)

private theorem nice_avg {s : ℝ} (hs : 0 < s) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hψ1 : ∀ v ∈ Set.Ioc 0 s, |ψ v| ≤ 1) {g : ℝ → ℂ} {a b : ℝ} (hg : Nice g a b) (m : ℤ) :
    Nice (avg s ψ g m) a (b + s) := by
  obtain ⟨B, hB⟩ := hg.bdd
  refine ⟨?_, ⟨B, fun t ↦ ?_⟩, fun t ht ↦ ?_⟩
  · exact ((measurable_ker hψ hg.meas m).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc 0 s))).measurable.const_mul _
  · have h1 : ‖∫ v in Set.Ioc 0 s, ker s ψ g m (t, v)‖ ≤ B * volume.real (Set.Ioc 0 s) :=
      norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
        fun v hv ↦ (norm_ker_le hψ1 g m t hv).trans (hB _)
    rw [Real.volume_real_Ioc_of_le hs.le, sub_zero] at h1
    unfold avg
    rw [norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hs.le]
    calc
      _ ≤ s⁻¹ * (B * s) := by gcongr
      _ = B := by field_simp
  · by_contra h
    apply ht
    unfold avg
    rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
    intro v hv
    have : g (t - v) = 0 := by
      by_contra h'
      have := hg.supp _ h'
      exact h ⟨by linarith [this.1, hv.1], by linarith [this.2, hv.2]⟩
    simp [ker, this]

private theorem sum_nsq_avg {s : ℝ} (hs : 0 < s) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hψ1 : ∀ v ∈ Set.Ioc 0 s, |ψ v| ≤ 1) {g : ℝ → ℂ} {a b : ℝ} (hg : Nice g a b)
    (F : Finset ℤ) : ∑ m ∈ F, nsq (avg s ψ g m) ≤ 2 * Real.pi * nsq g := by
  obtain ⟨B, hB⟩ := hg.bdd
  have hB' (t : ℝ) : ‖‖g t‖ ^ 2‖ ≤ B ^ 2 := by
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB t) 2
  have hi : Integrable (fun p : ℝ × ℝ ↦ ‖g (p.1 - p.2)‖ ^ 2)
      (volume.prod (volume.restrict (Set.Ioc 0 s))) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ ‖g (p.1 - p.2)‖ ^ 2) :=
      (hg.meas.comp (measurable_fst.sub measurable_snd)).norm.pow_const 2
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
    refine IntegrableOn.integrable ?_
    refine (integrable_of_box (T := Set.Icc a (b + s) ×ˢ Set.Ioc 0 s)
      (hm.indicator (MeasurableSet.univ.prod measurableSet_Ioc)).aestronglyMeasurable
      (B := B ^ 2) (fun p ↦ ?_) ?_ fun p hp ↦ ?_).integrableOn.congr_fun
        (f := (Set.univ ×ˢ Set.Ioc 0 s).indicator _) (fun p hp ↦ Set.indicator_of_mem hp _)
        (MeasurableSet.univ.prod measurableSet_Ioc)
    · exact (norm_indicator_le_norm_self _ _).trans (hB' _)
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne measure_Ioc_lt_top.ne
    · have h1 := Set.mem_of_indicator_ne_zero hp
      rw [Set.indicator_of_mem h1] at hp
      have h2 := hg.supp (p.1 - p.2) (fun h ↦ hp (by simp [h]))
      exact ⟨⟨by linarith [h2.1, h1.2.1], by linarith [h2.2, h1.2.2]⟩, h1.2⟩
  have hpt (t : ℝ) : ∑ m ∈ F, ‖avg s ψ g m t‖ ^ 2 ≤
      2 * Real.pi * s⁻¹ * ∫ v in Set.Ioc 0 s, ‖g (t - v)‖ ^ 2 := by
    have h1 := bessel hs (f := fun v ↦ (ψ v : ℂ) * g (t - v))
      ((Complex.measurable_ofReal.comp hψ).mul (hg.meas.comp (measurable_const.sub measurable_id)))
      (B := B) (fun v hv ↦ ?_) F
    · have h2 : ∫ v in Set.Ioc 0 s, ‖(ψ v : ℂ) * g (t - v)‖ ^ 2 ≤
          ∫ v in Set.Ioc 0 s, ‖g (t - v)‖ ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v ↦ by positivity)
          (integrable_of_box (((hg.meas.comp (measurable_const.sub measurable_id)).norm.pow_const
            2).aestronglyMeasurable) (fun v ↦ hB' (t - v)) (T := Set.univ) (measure_ne_top _ _)
            fun _ _ ↦ Set.mem_univ _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        rw [norm_mul, Complex.norm_real]
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 v hv)
      calc
        _ = s⁻¹ ^ 2 * ∑ m ∈ F, ‖∫ v in Set.Ioc 0 s, ker s ψ g m (t, v)‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          unfold avg
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ s⁻¹ ^ 2 * (2 * Real.pi * s * ∫ v in Set.Ioc 0 s, ‖g (t - v)‖ ^ 2) := by
          gcongr
          exact h1.trans (by gcongr)
        _ = _ := by field_simp
    · rw [norm_mul, Complex.norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ1 v hv)).trans (hB _)
  unfold nsq
  rw [← integral_finsetSum _ fun m _ ↦ (nice_avg hs hψ hψ1 hg m).integrable_sq]
  calc
    _ ≤ ∫ t, 2 * Real.pi * s⁻¹ * ∫ v in Set.Ioc 0 s, ‖g (t - v)‖ ^ 2 :=
      integral_mono (integrable_finsetSum _ fun m _ ↦ (nice_avg hs hψ hψ1 hg m).integrable_sq)
        (hi.integral_prod_left.const_mul _) hpt
    _ = 2 * Real.pi * s⁻¹ * ∫ v in Set.Ioc 0 s, ∫ t, ‖g (t - v)‖ ^ 2 := by
      rw [integral_const_mul, integral_integral_swap hi]
    _ = _ := by
      simp only [integral_sub_right_eq_self (fun t ↦ ‖g t‖ ^ 2)]
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hs.le, smul_eq_mul, sub_zero]
      field_simp

private noncomputable def circ (R t : ℝ) : ℂ := (R : ℂ) * Complex.exp (t * Complex.I)

private theorem circ_re (R t : ℝ) : (circ R t).re = R * Real.cos t := by
  unfold circ
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem circ_im (R t : ℝ) : (circ R t).im = R * Real.sin t := by
  unfold circ
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private theorem continuous_circ (R : ℝ) : Continuous (circ R) := by
  unfold circ
  fun_prop

private noncomputable def osc (R : ℝ) (g : ℝ → ℂ) (y : ℂ) : ℂ := ∫ t, g t * wv y (circ R t)

private theorem osc_integrable {R : ℝ} {g : ℝ → ℂ} {a b : ℝ} (hg : Nice g a b) (y : ℂ) :
    Integrable (fun t ↦ g t * wv y (circ R t)) :=
  hg.integrable.mul_bdd (c := 1)
    ((continuous_wv y).comp (continuous_circ R)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ (norm_wv _ _).le)

private noncomputable def ramp (s v : ℝ) : ℝ := 1 - v / s

/-- One integration by parts moves the phase derivative onto a short-window average. -/
private theorem osc_eq_avg {R θ s : ℝ} (hs : 0 < s) (hθ : 0 < θ)
    (hsθ : 2 * Real.pi * R * (s * θ) = 1) {g : ℝ → ℂ} {a b : ℝ} (hg : Nice g a b) (m : ℤ)
    (y : ℂ) : osc R g y = osc R (avg s (fun _ ↦ 1) g m) y -
      ∫ t, (Complex.I * ((y.im * Real.cos t - y.re * Real.sin t - m * θ) / θ : ℝ)) *
        avg s (ramp s) g m t * wv y (circ R t) := by
  -- the demodulated wave and its derivative
  let E (t : ℝ) : ℂ := wv y (circ R t) * Complex.exp ((-(m * t / s) : ℝ) * Complex.I)
  let c (t : ℝ) : ℝ := (y.im * Real.cos t - y.re * Real.sin t - m * θ) / (s * θ)
  have hE (t : ℝ) : E t = Complex.exp (((2 * Real.pi * (y.re * (R * Real.cos t) +
      y.im * (R * Real.sin t)) - m * t / s : ℝ) : ℂ) * Complex.I) := by
    simp only [E, wv, circ_re, circ_im]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hE1 (t : ℝ) : ‖E t‖ = 1 := by rw [hE, Complex.norm_exp_ofReal_mul_I]
  have hEd (t : ℝ) : HasDerivAt E (Complex.I * (c t : ℂ) * E t) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (y.re * (R * Real.cos t) +
        y.im * (R * Real.sin t)) - m * t / s) (c t) t := by
      have := ((((Real.hasDerivAt_cos t).const_mul R).const_mul y.re).add
        (((Real.hasDerivAt_sin t).const_mul R).const_mul y.im)).const_mul (2 * Real.pi)
      have := this.sub (((hasDerivAt_id t).const_mul (m : ℝ)).div_const s)
      refine this.congr_deriv ?_
      simp only [c]
      rw [eq_div_iff (by positivity)]
      have e : (m : ℝ) * 1 / s * (s * θ) = m * θ := by field_simp
      rw [sub_mul, e]
      linear_combination (y.im * Real.cos t - y.re * Real.sin t) * hsθ
    have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hE)).congr_deriv ?_
    rw [← hE t]
    ring
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun t ↦ (hEd t).continuousAt
  have hcc : Continuous c := by fun_prop
  let P (v t : ℝ) : ℂ := (s⁻¹ : ℝ) * E t - (ramp s v : ℂ) * (Complex.I * (c t : ℂ) * E t)
  have hPc : Continuous (fun p : ℝ × ℝ ↦ P p.2 p.1) := by
    have : Continuous (ramp s) := by unfold ramp; fun_prop
    fun_prop
  have hP (t : ℝ) : ∫ v in Set.Ioc 0 s, P v (t + v) = E t := by
    have h1 (v : ℝ) : HasDerivAt (fun v : ℝ ↦ -((ramp s v : ℂ) * E (t + v))) (P v (t + v)) v := by
      have hr : HasDerivAt (ramp s) (-(s⁻¹)) v := by
        have := ((hasDerivAt_id v).div_const s).const_sub 1
        exact this.congr_deriv (by simp)
      have := (hr.ofReal_comp.mul ((hEd (t + v)).comp_const_add t v)).neg
      refine this.congr_deriv ?_
      simp only [P]
      push_cast
      ring
    rw [← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ h1 v)
        (Continuous.intervalIntegrable (hPc.comp (by fun_prop :
          Continuous fun v : ℝ ↦ (t + v, v))) _ _)]
    simp [ramp, hs.ne']
  obtain ⟨B, hB⟩ := hg.bdd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let H (t : ℝ) : ℂ := g t * Complex.exp ((m * t / s : ℝ) * Complex.I)
  have hHm : Measurable H := hg.meas.mul (by fun_prop)
  have hHn (t : ℝ) : ‖H t‖ = ‖g t‖ := by
    simp only [H]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hHE (t : ℝ) : H t * E t = g t * wv y (circ R t) := by
    simp only [H, E]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    have : ((m * t / s : ℝ) : ℂ) * Complex.I + ((-(m * t / s) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  let C : ℝ := s⁻¹ + (|y.im| + |y.re| + |m * θ|) / (s * θ)
  have hPb (v t : ℝ) (hv : v ∈ Set.Ioc 0 s) : ‖P v t‖ ≤ C := by
    have hr : |ramp s v| ≤ 1 := by
      have h1 : v / s ≤ 1 := (div_le_one hs).mpr hv.2
      have h2 : 0 ≤ v / s := div_nonneg hv.1.le hs.le
      rw [abs_le]; unfold ramp; constructor <;> linarith
    have hct : |c t| ≤ (|y.im| + |y.re| + |m * θ|) / (s * θ) := by
      simp only [c]
      rw [abs_div, abs_of_pos (mul_pos hs hθ)]
      gcongr
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) le_rfl)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, hE1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · rw [norm_mul, norm_mul, norm_mul, hE1, mul_one, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hct
  have hint {f : ℝ × ℝ → ℂ} (hf : Measurable f)
      (hfb : ∀ t, ∀ v ∈ Set.Ioc 0 s, ‖f (t, v)‖ ≤ B * C)
      (hfs : ∀ t, ∀ v ∈ Set.Ioc 0 s, f (t, v) ≠ 0 → t ∈ Set.Icc a (b + s)) :
      Integrable f (volume.prod (volume.restrict (Set.Ioc 0 s))) := by
    have hms : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioc 0 s) :=
      MeasurableSet.univ.prod measurableSet_Ioc
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
    refine IntegrableOn.integrable ?_
    refine (integrable_of_box (T := Set.Icc a (b + s) ×ˢ Set.Ioc 0 s)
      (hf.indicator hms).aestronglyMeasurable (B := |B * C|) (fun p ↦ ?_) ?_
        fun p hp ↦ ?_).integrableOn.congr_fun (fun p hp ↦ Set.indicator_of_mem hp _) hms
    · by_cases hp : p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioc 0 s
      · rw [Set.indicator_of_mem hp]
        exact (hfb p.1 p.2 hp.2).trans (le_abs_self _)
      · rw [Set.indicator_of_notMem hp, norm_zero]; positivity
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne measure_Ioc_lt_top.ne
    · have h1 := Set.mem_of_indicator_ne_zero hp
      rw [Set.indicator_of_mem h1] at hp
      exact ⟨hfs p.1 p.2 h1.2 hp, h1.2⟩
  have hHs {t : ℝ} {z : ℂ} (h : H t * z ≠ 0) : t ∈ Set.Icc a b := hg.supp t fun h' ↦ by
    simp [H, h'] at h
  have int1 : Integrable (fun p : ℝ × ℝ ↦ H p.1 * P p.2 (p.1 + p.2))
      (volume.prod (volume.restrict (Set.Ioc 0 s))) := by
    refine hint ((hHm.comp measurable_fst).mul (hPc.comp (by fun_prop :
      Continuous fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2))).measurable) (fun t v hv ↦ ?_)
      fun t v hv h ↦ ⟨(hHs h).1, by linarith [(hHs h).2]⟩
    rw [norm_mul, hHn]
    exact mul_le_mul (hB t) (hPb _ _ hv) (norm_nonneg _) hB0
  have int2 : Integrable (fun p : ℝ × ℝ ↦ H (p.1 - p.2) * P p.2 p.1)
      (volume.prod (volume.restrict (Set.Ioc 0 s))) := by
    refine hint ((hHm.comp (measurable_fst.sub measurable_snd)).mul hPc.measurable)
      (fun t v hv ↦ ?_) fun t v hv h ↦ ?_
    · rw [norm_mul, hHn]
      exact mul_le_mul (hB _) (hPb _ _ hv) (norm_nonneg _) hB0
    · have := hHs h
      exact ⟨by linarith [this.1, hv.1], by linarith [this.2, hv.2]⟩
  have hψ1 : ∀ v ∈ Set.Ioc 0 s, |(fun _ ↦ 1 : ℝ → ℝ) v| ≤ 1 := by simp
  have hrm : Measurable (ramp s) := by unfold ramp; fun_prop
  have hr1 : ∀ v ∈ Set.Ioc 0 s, |ramp s v| ≤ 1 := by
    intro v hv
    have h1 : v / s ≤ 1 := (div_le_one hs).mpr hv.2
    have h2 : 0 ≤ v / s := div_nonneg hv.1.le hs.le
    rw [abs_le]; unfold ramp; constructor <;> linarith
  have hkint {ψ : ℝ → ℝ} (hψ : Measurable ψ) (h1 : ∀ v ∈ Set.Ioc 0 s, |ψ v| ≤ 1) (t : ℝ) :
      Integrable (fun v ↦ ker s ψ g m (t, v)) (volume.restrict (Set.Ioc 0 s)) :=
    Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      ((measurable_ker hψ hg.meas m).comp measurable_prodMk_left).aestronglyMeasurable
      (M := B) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        exact (norm_ker_le h1 g m t hv).trans (hB _))
  have inner (t : ℝ) : ∫ v in Set.Ioc 0 s, H (t - v) * P v t =
      avg s (fun _ ↦ 1) g m t * wv y (circ R t) -
      (Complex.I * ((y.im * Real.cos t - y.re * Real.sin t - m * θ) / θ : ℝ)) *
        avg s (ramp s) g m t * wv y (circ R t) := by
    have e1 (v : ℝ) : H (t - v) * E t =
        g (t - v) * Complex.exp ((-(m * v / s) : ℝ) * Complex.I) * wv y (circ R t) := by
      simp only [H, E]
      have : Complex.exp ((-(m * v / s) : ℝ) * Complex.I) =
          Complex.exp ((m * (t - v) / s : ℝ) * Complex.I) *
            Complex.exp ((-(m * t / s) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [this]
      ring
    have e2 (v : ℝ) : H (t - v) * P v t =
        ((s⁻¹ : ℝ) * wv y (circ R t)) * ker s (fun _ ↦ 1) g m (t, v) -
        (Complex.I * (c t : ℂ) * wv y (circ R t)) * ker s (ramp s) g m (t, v) := by
      simp only [P, ker, Complex.ofReal_one]
      have := e1 v
      linear_combination ((s⁻¹ : ℝ) - (ramp s v : ℂ) * (Complex.I * (c t : ℂ))) * this
    simp only [e2]
    rw [integral_sub ((hkint measurable_const hψ1 t).const_mul _)
      ((hkint hrm hr1 t).const_mul _), integral_const_mul, integral_const_mul]
    unfold avg
    have : (c t : ℂ) = ((y.im * Real.cos t - y.re * Real.sin t - m * θ) / θ : ℝ) *
        ((s⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      simp only [c]
      field_simp
    rw [this]
    ring
  calc
    osc R g y = ∫ t, ∫ v in Set.Ioc 0 s, H t * P v (t + v) := by
      unfold osc
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only
      rw [integral_const_mul, hP, hHE]
    _ = ∫ v in Set.Ioc 0 s, ∫ t, H t * P v (t + v) := integral_integral_swap int1
    _ = ∫ v in Set.Ioc 0 s, ∫ t, H (t - v) * P v t := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      simp only
      rw [← integral_sub_right_eq_self (fun t ↦ H t * P v (t + v)) v]
      simp only [sub_add_cancel]
    _ = ∫ t, ∫ v in Set.Ioc 0 s, H (t - v) * P v t := (integral_integral_swap int2).symm
    _ = _ := by
      simp only [inner]
      rw [integral_sub (osc_integrable (nice_avg hs measurable_const hψ1 hg m) y)]
      · rfl
      · have hn := nice_avg hs hrm hr1 hg m
        have hq : Continuous fun t ↦
            Complex.I * ((y.im * Real.cos t - y.re * Real.sin t - m * θ) / θ : ℝ) := by
          fun_prop
        refine osc_integrable (hn.mul hq.measurable
          (C := (|y.im| + |y.re| + |m * θ|) / θ) fun t _ ↦ ?_).1 y
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos hθ]
        gcongr
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) le_rfl)
        · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)
        · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)

private noncomputable def piece (s θ : ℝ) (g : ℝ → ℂ) (m : ℤ) : Fin 4 → ℝ → ℂ :=
  ![avg s (fun _ ↦ 1) g m, fun t ↦ (-Complex.I) * avg s (ramp s) g m t,
    fun t ↦ (Complex.I * (Real.sin t / θ : ℝ)) * avg s (ramp s) g m t,
    fun t ↦ (Complex.I * ((1 - Real.cos t) / θ : ℝ)) * avg s (ramp s) g m t]

private noncomputable def coef (θ : ℝ) (m : ℤ) (y : ℂ) : Fin 4 → ℝ :=
  ![1, (y.im - m * θ) / θ, y.re, y.im]

private noncomputable def level (s : ℝ) (g : ℝ → ℂ) (m : ℤ) : ℝ :=
  nsq (avg s (fun _ ↦ 1) g m) + nsq (avg s (ramp s) g m)

private theorem measurable_ramp (s : ℝ) : Measurable (ramp s) := by
  unfold ramp
  fun_prop

private theorem abs_ramp_le {s v : ℝ} (hs : 0 < s) (hv : v ∈ Set.Ioc 0 s) : |ramp s v| ≤ 1 := by
  have h1 : v / s ≤ 1 := (div_le_one hs).mpr hv.2
  have h2 : 0 ≤ v / s := div_nonneg hv.1.le hs.le
  rw [abs_le]
  unfold ramp
  constructor <;> linarith

private theorem piece_spec {R θ s L : ℝ} (hs : 0 < s) (hθ : 0 < θ)
    (hsθ : 2 * Real.pi * R * (s * θ) = 1) (hL : 1 ≤ L) (hLθ : L * θ ≤ 1) {g : ℝ → ℂ} {a b : ℝ}
    (hg : Nice g a b) (ha : 0 ≤ a) (hb : b + s ≤ L * θ) (m : ℤ) :
    (∀ k, Nice (piece s θ g m k) a (b + s) ∧ nsq (piece s θ g m k) ≤ L ^ 2 * level s g m) ∧
      ∀ y, osc R g y = ∑ k, (coef θ m y k : ℂ) * osc R (piece s θ g m k) y := by
  have h1 := nice_avg hs (ψ := fun _ ↦ 1) measurable_const (by simp) hg m
  have h2 := nice_avg hs (measurable_ramp s) (fun v hv ↦ abs_ramp_le hs hv) hg m
  have n1 := nsq_nonneg (avg s (fun _ ↦ 1) g m)
  have n2 := nsq_nonneg (avg s (ramp s) g m)
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have q1 := h2.mul (q := fun _ ↦ -Complex.I) measurable_const (C := 1) (by simp)
  have q2 := h2.mul (q := fun t ↦ Complex.I * (Real.sin t / θ : ℝ)) (by fun_prop) (C := L) (by
    intro t ht
    have ht0 : 0 ≤ t := ha.trans ht.1
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hθ, div_le_iff₀ hθ]
    refine (Real.abs_sin_le_abs).trans ?_
    rw [abs_of_nonneg ht0]
    exact ht.2.trans hb)
  have q3 := h2.mul (q := fun t ↦ Complex.I * ((1 - Real.cos t) / θ : ℝ)) (by fun_prop)
    (C := L) (by
    intro t ht
    have ht0 : 0 ≤ t := ha.trans ht.1
    have ht1 : t ≤ L * θ := ht.2.trans hb
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hθ, div_le_iff₀ hθ, abs_of_nonneg (by linarith [Real.cos_le_one t])]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := t)])
  constructor
  · intro k
    fin_cases k
    · refine ⟨h1, ?_⟩
      change nsq (avg s (fun _ ↦ 1) g m) ≤ _
      unfold level
      nlinarith
    · refine ⟨q1.1, q1.2.trans ?_⟩
      unfold level
      nlinarith
    · refine ⟨q2.1, q2.2.trans ?_⟩
      unfold level
      nlinarith
    · refine ⟨q3.1, q3.2.trans ?_⟩
      unfold level
      nlinarith
  · intro y
    rw [osc_eq_avg hs hθ hsθ hg m y, Fin.sum_univ_four]
    have e : ∫ t, (Complex.I * ((y.im * Real.cos t - y.re * Real.sin t - m * θ) / θ : ℝ)) *
        avg s (ramp s) g m t * wv y (circ R t) =
        -((coef θ m y 1 : ℂ) * osc R (piece s θ g m 1) y +
          (coef θ m y 2 : ℂ) * osc R (piece s θ g m 2) y +
          (coef θ m y 3 : ℂ) * osc R (piece s θ g m 3) y) := by
      have i1 := (osc_integrable (R := R) q1.1 y).const_mul (coef θ m y 1 : ℂ)
      have i2 := (osc_integrable (R := R) q2.1 y).const_mul (coef θ m y 2 : ℂ)
      have i3 := (osc_integrable (R := R) q3.1 y).const_mul (coef θ m y 3 : ℂ)
      change _ = -((coef θ m y 1 : ℂ) *
          (∫ t, (-Complex.I) * avg s (ramp s) g m t * wv y (circ R t)) +
        (coef θ m y 2 : ℂ) * (∫ t, (Complex.I * (Real.sin t / θ : ℝ)) *
          avg s (ramp s) g m t * wv y (circ R t)) +
        (coef θ m y 3 : ℂ) * (∫ t, (Complex.I * ((1 - Real.cos t) / θ : ℝ)) *
          avg s (ramp s) g m t * wv y (circ R t)))
      have i12 := integral_add' i1 i2
      have i123 := integral_add' (i1.add i2) i3
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← i12, ← i123,
        ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [coef, Matrix.cons_val, Pi.add_apply]
      push_cast
      ring
    rw [e]
    have e0 : (coef θ m y 0 : ℂ) * osc R (piece s θ g m 0) y =
        osc R (avg s (fun _ ↦ 1) g m) y := by simp [coef, piece]
    rw [e0]
    ring

private theorem abs_coef_le {θ M : ℝ} (hθ : 0 < θ) (hM : 1 ≤ M) {m : ℤ} {y : ℂ}
    (hy : ‖y‖ ≤ M) (hm : ⌊y.im / θ⌋ = m) (k : Fin 4) : |coef θ m y k| ≤ M := by
  have h1 := Int.floor_eq_iff.mp hm
  rw [le_div_iff₀ hθ, div_lt_iff₀ hθ] at h1
  fin_cases k
  · simpa [coef] using hM
  · change |(y.im - m * θ) / θ| ≤ M
    rw [abs_div, abs_of_pos hθ, div_le_iff₀ hθ, abs_of_nonneg (by linarith)]
    nlinarith
  · exact (Complex.abs_re_le_norm y).trans hy
  · exact (Complex.abs_im_le_norm y).trans hy

/-- Orthogonality of the modulated averages reduces a bilinear estimate to single strips. -/
private theorem strip_reduction {ι : Type*} (S : Finset ι) (x : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {M : ℝ} (hM : 1 ≤ M) (hx : ∀ i ∈ S, ‖x i‖ ≤ M) {R θ s L D : ℝ}
    (hs : 0 < s) (hθ : 0 < θ) (hsθ : 2 * Real.pi * R * (s * θ) = 1) (hL : 1 ≤ L)
    (hLθ : L * θ ≤ 1) (hD : 0 ≤ D) {g g' : ℝ → ℂ} {a b a' b' : ℝ} (hg : Nice g a b)
    (hg' : Nice g' a' b') (ha : 0 ≤ a) (hb : b + s ≤ L * θ) (ha' : 0 ≤ a') (hb' : b' + s ≤ L * θ)
    (H : ∀ (m : ℤ) (l : ι → ℂ), (∀ i ∈ S, ‖l i‖ ≤ if ⌊(x i).im / θ⌋ = m then w i else 0) →
      ∀ A A', Nice A a (b + s) → Nice A' a' (b' + s) →
        ‖∑ i ∈ S, l i * (osc R A (x i) * (starRingEnd ℂ) (osc R A' (x i)))‖ ≤
          D * (√(nsq A) * √(nsq A'))) :
    ‖∑ i ∈ S, (w i : ℂ) * (osc R g (x i) * (starRingEnd ℂ) (osc R g' (x i)))‖ ≤
      64 * Real.pi * M ^ 2 * L ^ 2 * D * (√(nsq g) * √(nsq g')) := by
  classical
  let q (i : ι) : ℤ := ⌊(x i).im / θ⌋
  let F := S.image q
  have hM0 : 0 < M := one_pos.trans_le hM
  have hL0 : 0 < L := one_pos.trans_le hL
  have lev (g : ℝ → ℂ) (m : ℤ) : 0 ≤ level s g m := add_nonneg (nsq_nonneg _) (nsq_nonneg _)
  have sumlev {g : ℝ → ℂ} {a b : ℝ} (hg : Nice g a b) :
      ∑ m ∈ F, level s g m ≤ 4 * Real.pi * nsq g := by
    unfold level
    rw [Finset.sum_add_distrib]
    have h1 := sum_nsq_avg hs (ψ := fun _ ↦ 1) measurable_const (by simp) hg F
    have h2 := sum_nsq_avg hs (measurable_ramp s) (fun v hv ↦ abs_ramp_le hs hv) hg F
    linarith
  have one (m : ℤ) : ‖∑ i ∈ S with q i = m, (w i : ℂ) *
      (osc R g (x i) * (starRingEnd ℂ) (osc R g' (x i)))‖ ≤
      16 * M ^ 2 * L ^ 2 * D * (√(level s g m) * √(level s g' m)) := by
    obtain ⟨hp, he⟩ := piece_spec hs hθ hsθ hL hLθ hg ha hb m
    obtain ⟨hp', he'⟩ := piece_spec hs hθ hsθ hL hLθ hg' ha' hb' m
    let l (k k' : Fin 4) (i : ι) : ℂ := if q i = m then
      ((M ^ 2)⁻¹ : ℝ) * ((w i : ℂ) * (coef θ m (x i) k : ℂ) * (coef θ m (x i) k' : ℂ)) else 0
    have hl (k k' : Fin 4) (i : ι) (hi : i ∈ S) :
        ‖l k k' i‖ ≤ if ⌊(x i).im / θ⌋ = m then w i else 0 := by
      change _ ≤ if q i = m then w i else 0
      simp only [l]
      split_ifs with h
      · have c1 := abs_coef_le hθ hM (hx i hi) h k
        have c2 := abs_coef_le hθ hM (hx i hi) h k'
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (hw i hi), Real.norm_of_nonneg (by positivity)]
        have : ‖coef θ m (x i) k‖ * ‖coef θ m (x i) k'‖ ≤ M * M :=
          mul_le_mul c1 c2 (norm_nonneg _) hM0.le
        calc
          _ = (M ^ 2)⁻¹ * (w i * (‖coef θ m (x i) k‖ * ‖coef θ m (x i) k'‖)) := by ring
          _ ≤ (M ^ 2)⁻¹ * (w i * (M * M)) := by
            gcongr
            exact hw i hi
          _ = w i := by field_simp
      · simp
    have expand : ∑ i ∈ S with q i = m, (w i : ℂ) *
        (osc R g (x i) * (starRingEnd ℂ) (osc R g' (x i))) =
        ∑ k, ∑ k', ((M ^ 2 : ℝ) : ℂ) * ∑ i ∈ S, l k k' i *
          (osc R (piece s θ g m k) (x i) * (starRingEnd ℂ) (osc R (piece s θ g' m k') (x i))) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_filter]
      have : ∀ k : Fin 4, ∑ k' : Fin 4, ∑ i ∈ S, ((M ^ 2 : ℝ) : ℂ) * (l k k' i *
          (osc R (piece s θ g m k) (x i) * (starRingEnd ℂ) (osc R (piece s θ g' m k') (x i)))) =
          ∑ i ∈ S, ∑ k' : Fin 4, ((M ^ 2 : ℝ) : ℂ) * (l k k' i *
          (osc R (piece s θ g m k) (x i) *
            (starRingEnd ℂ) (osc R (piece s θ g' m k') (x i)))) := fun k ↦ Finset.sum_comm
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hMc : ((M : ℂ)) ≠ 0 := by exact_mod_cast hM0.ne'
      simp only [l]
      split_ifs with h
      · rw [he, he', map_sum, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [map_mul, Complex.conj_ofReal]
        push_cast
        field_simp
      · simp
    rw [expand]
    have term (k k' : Fin 4) : ‖((M ^ 2 : ℝ) : ℂ) * ∑ i ∈ S, l k k' i *
        (osc R (piece s θ g m k) (x i) * (starRingEnd ℂ) (osc R (piece s θ g' m k') (x i)))‖ ≤
        M ^ 2 * L ^ 2 * D * (√(level s g m) * √(level s g' m)) := by
      have h1 := H m _ (hl k k') _ _ (hp k).1 (hp' k').1
      have r1 : √(nsq (piece s θ g m k)) ≤ L * √(level s g m) := by
        rw [← Real.sqrt_sq hL0.le, ← Real.sqrt_mul (sq_nonneg L)]
        exact Real.sqrt_le_sqrt (hp k).2
      have r2 : √(nsq (piece s θ g' m k')) ≤ L * √(level s g' m) := by
        rw [← Real.sqrt_sq hL0.le, ← Real.sqrt_mul (sq_nonneg L)]
        exact Real.sqrt_le_sqrt (hp' k').2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ M ^ 2 * (D * ((L * √(level s g m)) * (L * √(level s g' m)))) := by
          gcongr
          exact h1.trans (by gcongr)
        _ = _ := by ring
    calc
      _ ≤ ∑ k : Fin 4, ∑ k' : Fin 4, M ^ 2 * L ^ 2 * D * (√(level s g m) * √(level s g' m)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k' _ ↦ term k k'))
      _ = _ := by simp; ring
  rw [← Finset.sum_fiberwise_of_maps_to (t := F) (g := q)
    (fun i hi ↦ Finset.mem_image_of_mem q hi)]
  calc
    _ ≤ ∑ m ∈ F, 16 * M ^ 2 * L ^ 2 * D * (√(level s g m) * √(level s g' m)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ one m)
    _ = 16 * M ^ 2 * L ^ 2 * D * ∑ m ∈ F, √(level s g m) * √(level s g' m) := by
      rw [Finset.mul_sum]
    _ ≤ 16 * M ^ 2 * L ^ 2 * D * (√(4 * Real.pi * nsq g) * √(4 * Real.pi * nsq g')) := by
      gcongr
      refine (Real.sum_sqrt_mul_sqrt_le F (lev g) (lev g')).trans ?_
      gcongr
      · exact sumlev hg
      · exact sumlev hg'
    _ = _ := by
      rw [Real.sqrt_mul (show 0 ≤ 4 * Real.pi by positivity) (nsq g),
        Real.sqrt_mul (show 0 ≤ 4 * Real.pi by positivity) (nsq g')]
      have := Real.mul_self_sqrt (show 0 ≤ 4 * Real.pi by positivity)
      linear_combination (16 * M ^ 2 * L ^ 2 * D * (√(nsq g) * √(nsq g'))) * this

/-- A thin box is covered by balls whose radius is comparable with its width. -/
private theorem thin_mass {ι : Type*} (S : Finset ι) (x : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {K α δ : ℝ}
    (hF : ∀ (y : ℂ) (ρ : ℝ), δ ≤ ρ → ∑ i ∈ S with ‖x i - y‖ < ρ, w i ≤ K * ρ ^ α)
    {ρ : ℝ} (hρ : 0 < ρ) (hδ : δ ≤ ρ) (hK : 0 ≤ K) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u v : ℝ) (P : ι → Prop)
    [DecidablePred P] (hP : ∀ i ∈ S, P i →
      (u ≤ (x i).re ∧ (x i).re ≤ u + ℓ) ∧ (v ≤ (x i).im ∧ (x i).im ≤ v + ρ)) :
    ∑ i ∈ S with P i, w i ≤ (ℓ / ρ + 1) * (K * (2 * ρ) ^ α) := by
  classical
  let q (i : ι) : ℕ := ⌊((x i).re - u) / ρ⌋₊
  let N := ⌊ℓ / ρ⌋₊ + 1
  have hq (i) (hi : i ∈ S.filter P) : q i ∈ Finset.range N := by
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
    gcongr
    linarith [(hP i hi hi').1.2]
  rw [← Finset.sum_fiberwise_of_maps_to hq]
  have cell (k : ℕ) : ∑ i ∈ (S.filter P).filter (fun i ↦ q i = k), w i ≤ K * (2 * ρ) ^ α := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ ↦
      hw i (Finset.mem_filter.mp hi).1) (hF ⟨u + k * ρ, v⟩ (2 * ρ) (by linarith))
    intro i hi
    obtain ⟨hi, hk⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hP i hi hi'
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    have a1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr h1) hρ.le)
    have a2 := Nat.lt_floor_add_one (((x i).re - u) / ρ)
    change (q i : ℝ) ≤ _ at a1
    change _ < (q i : ℝ) + 1 at a2
    rw [hk, le_div_iff₀ hρ] at a1
    rw [hk, div_lt_iff₀ hρ] at a2
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.sub_im]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have h0 : 0 ≤ K * (2 * ρ) ^ α := by positivity
  calc
    _ ≤ ∑ k ∈ Finset.range N, K * (2 * ρ) ^ α := Finset.sum_le_sum fun k _ ↦ cell k
    _ = (N : ℝ) * (K * (2 * ρ) ^ α) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      gcongr
      simp only [N]
      push_cast
      gcongr
      exact Nat.floor_le (by positivity)

/-- Polar coordinates for nonnegative integrands. -/
private theorem lintegral_polar {Ψ : ℂ → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ *
      ∫⁻ ω in Set.Ioo (-Real.pi) Real.pi, Ψ (circ ρ ω) = ∫⁻ ξ, Ψ ξ := by
  have hpt : Measurable (fun p : ℝ × ℝ ↦ circ p.1 p.2) := by
    simp only [circ]
    fun_prop
  have e (p : ℝ × ℝ) : ENNReal.ofReal p.1 • Ψ (Complex.polarCoord.symm p) =
      ENNReal.ofReal p.1 * Ψ (circ p.1 p.2) := by
    rw [smul_eq_mul, Complex.polarCoord_symm_apply]
    simp only [circ]
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * Ψ (circ p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hΨ.comp hpt)
  rw [← Complex.lintegral_comp_polarCoord_symm]
  simp only [e]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun ρ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- On the short arc `[0, 1]`, differences of two circle points are polar coordinates with
Jacobian bounded below when `η ≤ t' - t ≤ 1`. -/
private theorem lintegral_chord_le {R η : ℝ} (hR : 0 < R) (hη : 0 < η) {Ψ : ℂ → ℝ≥0∞}
    (hΨ : Measurable Ψ) :
    ∫⁻ t in Set.Icc (0 : ℝ) 1, ∫⁻ t' in Set.Icc (0 : ℝ) 1,
      (if η ≤ t' - t then Ψ (circ R t - circ R t') else 0) ≤
        ENNReal.ofReal (4 / (R ^ 2 * η)) * ∫⁻ ξ, Ψ ξ := by
  have hpi := Real.pi_pos
  let r (d : ℝ) : ℝ := 2 * R * Real.sin (d / 2)
  let pt (ρ ω : ℝ) : ℂ := (ρ : ℂ) * Complex.exp (ω * Complex.I)
  have hpt : Measurable (fun p : ℝ × ℝ ↦ pt p.1 p.2) := by
    simp only [pt]
    fun_prop
  have hr : Continuous r := by fun_prop
  have chord (t d : ℝ) : circ R t - circ R (t + d) = pt (r d) (t + (d / 2 - Real.pi / 2)) := by
    apply Complex.ext
    · rw [Complex.sub_re, circ_re, circ_re]
      simp only [pt, r]
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have e1 : t = (t + d / 2) - d / 2 := by ring
      have e2 : t + d = (t + d / 2) + d / 2 := by ring
      have e3 : t + (d / 2 - Real.pi / 2) = (t + d / 2) - Real.pi / 2 := by ring
      rw [e2, e3, Real.cos_sub_pi_div_two, Real.cos_add]
      nth_rewrite 1 [e1]
      rw [Real.cos_sub]
      ring
    · rw [Complex.sub_im, circ_im, circ_im]
      simp only [pt, r]
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have e1 : t = (t + d / 2) - d / 2 := by ring
      have e2 : t + d = (t + d / 2) + d / 2 := by ring
      have e3 : t + (d / 2 - Real.pi / 2) = (t + d / 2) - Real.pi / 2 := by ring
      rw [e2, e3, Real.sin_sub_pi_div_two, Real.sin_add]
      nth_rewrite 1 [e1]
      rw [Real.sin_sub]
      ring
  let Φ (ρ : ℝ) : ℝ≥0∞ := ∫⁻ ω in Set.Ioo (-Real.pi) Real.pi, Ψ (pt ρ ω)
  have hΦ : Measurable Φ := (hΨ.comp hpt).lintegral_prod_right'
  let J (p : ℝ × ℝ) : ℝ≥0∞ := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc η 1).indicator
    (fun p ↦ Ψ (pt (r p.2) (p.1 + (p.2 / 2 - Real.pi / 2)))) p
  have hJ : Measurable J := by
    refine Measurable.indicator ?_ (measurableSet_Icc.prod measurableSet_Icc)
    exact hΨ.comp (hpt.comp ((hr.measurable.comp measurable_snd).prodMk (by fun_prop)))
  have step1 : ∫⁻ t in Set.Icc (0 : ℝ) 1, ∫⁻ t' in Set.Icc (0 : ℝ) 1,
      (if η ≤ t' - t then Ψ (circ R t - circ R t') else 0) ≤ ∫⁻ t, ∫⁻ d, J (t, d) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, ← lintegral_indicator measurableSet_Icc,
        ← lintegral_sub_right_eq_self (fun d ↦ J (t, d)) t]
      refine lintegral_mono fun t' ↦ ?_
      by_cases ht' : t' ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht']
        split_ifs with h
        · have hm : (t, t' - t) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc η 1 :=
            ⟨ht, h, by linarith [ht.1, ht'.2]⟩
          simp only [J, Set.indicator_of_mem hm]
          rw [← chord, add_sub_cancel]
        · exact zero_le
      · rw [Set.indicator_of_notMem ht']
        exact zero_le
    · rw [Set.indicator_of_notMem ht]
      exact zero_le
  have step2 (d : ℝ) : ∫⁻ t, J (t, d) ≤ (Set.Icc η 1).indicator (fun d ↦ Φ (r d)) d := by
    by_cases hd : d ∈ Set.Icc η 1
    · rw [Set.indicator_of_mem hd]
      simp only [Φ]
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_add_right_eq_self
        (fun ω ↦ (Set.Ioo (-Real.pi) Real.pi).indicator (fun ω ↦ Ψ (pt (r d) ω)) ω)
        (d / 2 - Real.pi / 2)]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · have h1 : t + (d / 2 - Real.pi / 2) ∈ Set.Ioo (-Real.pi) Real.pi :=
          ⟨by linarith [ht.1, hd.1], by linarith [ht.2, hd.2, Real.two_le_pi]⟩
        have hm : (t, d) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc η 1 := ⟨ht, hd⟩
        rw [Set.indicator_of_mem h1]
        simp only [J, Set.indicator_of_mem hm, le_refl]
      · have hm : (t, d) ∉ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc η 1 := fun h ↦ ht h.1
        simp only [J, Set.indicator_of_notMem hm]
        exact zero_le
    · have hm (t : ℝ) : (t, d) ∉ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc η 1 := fun h ↦ hd h.2
      simp only [J, Set.indicator_of_notMem (hm _), lintegral_zero]
      exact zero_le
  have hrd (d : ℝ) : HasDerivAt r (R * Real.cos (d / 2)) d := by
    have := (((hasDerivAt_id d).div_const 2).sin).const_mul (2 * R)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have hcos (d : ℝ) (hd : d ∈ Set.Icc η 1) : 1 / 2 ≤ Real.cos (d / 2) := by
    have := Real.one_sub_sq_div_two_le_cos (x := d / 2)
    nlinarith [hd.1, hd.2]
  have hinj : Set.InjOn r (Set.Icc η 1) := by
    intro d hd e he h
    have h' : Real.sin (d / 2) = Real.sin (e / 2) := by
      have : 2 * R ≠ 0 := by positivity
      exact mul_left_cancel₀ this h
    have := Real.injOn_sin ⟨by linarith [hd.1], by linarith [hd.2, Real.two_le_pi]⟩
      ⟨by linarith [he.1], by linarith [he.2, Real.two_le_pi]⟩ h'
    linarith
  have himg : r '' Set.Icc η 1 ⊆ Set.Ici (R * η / 2) := by
    rintro _ ⟨d, hd, rfl⟩
    have h1 := Real.mul_le_sin (x := d / 2) (by linarith [hd.1])
      (by linarith [hd.2, Real.two_le_pi])
    have h2 : 1 / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) hpi]
      linarith [Real.pi_le_four]
    have h3 : d / 4 ≤ Real.sin (d / 2) := by
      refine le_trans ?_ h1
      have : 0 ≤ d / 2 := by linarith [hd.1]
      nlinarith
    change R * η / 2 ≤ 2 * R * Real.sin (d / 2)
    nlinarith [hd.1, mul_le_mul_of_nonneg_left h3 hR.le, mul_le_mul_of_nonneg_left hd.1 hR.le]
  have himgm : MeasurableSet (r '' Set.Icc η 1) :=
    (isCompact_Icc.image hr).isClosed.measurableSet
  have step3 : ∫⁻ d in Set.Icc η 1, Φ (r d) ≤
      ENNReal.ofReal (2 / R) * ∫⁻ ρ in r '' Set.Icc η 1, Φ ρ := by
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun d _ ↦ (hrd d).hasDerivWithinAt) hinj, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun d hd ↦ ?_
    have h1 := hcos d hd
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left zero_le ?_
    rw [ENNReal.one_le_ofReal, abs_of_nonneg (by positivity)]
    have : 2 / R * (R * Real.cos (d / 2)) = 2 * Real.cos (d / 2) := by field_simp
    rw [this]
    linarith
  have step4 : ∫⁻ ρ in r '' Set.Icc η 1, Φ ρ ≤
      ENNReal.ofReal (2 / (R * η)) * ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * Φ ρ := by
    have hsub : r '' Set.Icc η 1 ⊆ Set.Ioi (0 : ℝ) := himg.trans fun ρ hρ ↦
      lt_of_lt_of_le (by positivity) (Set.mem_Ici.mp hρ)
    refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set hsub) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' himgm fun ρ hρ ↦ ?_
    have h1 : R * η / 2 ≤ ρ := himg hρ
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left zero_le ?_
    rw [ENNReal.one_le_ofReal, div_mul_eq_mul_div, one_le_div (by positivity)]
    linarith
  have step5 : ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * Φ ρ = ∫⁻ ξ, Ψ ξ :=
    lintegral_polar hΨ
  calc
    _ ≤ ∫⁻ t, ∫⁻ d, J (t, d) := step1
    _ = ∫⁻ d, ∫⁻ t, J (t, d) := lintegral_lintegral_swap hJ.aemeasurable
    _ ≤ ∫⁻ d in Set.Icc η 1, Φ (r d) := by
      rw [← lintegral_indicator measurableSet_Icc]
      exact lintegral_mono step2
    _ ≤ ENNReal.ofReal (2 / R) * (ENNReal.ofReal (2 / (R * η)) * ∫⁻ ξ, Ψ ξ) := by
      refine step3.trans ?_
      gcongr
      exact step4.trans (by rw [step5])
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
      norm_num

private theorem integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) (hf2 : MemLp f 2 μ)
    (hg2 : MemLp g 2 μ) : ∫ t, f t * g t ∂μ ≤ √(∫ t, f t ^ 2 ∂μ) * √(∫ t, g t ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := f) (g := g)
    Real.HolderConjugate.two_two (Filter.Eventually.of_forall hf)
    (Filter.Eventually.of_forall hg) (by simpa using hf2) (by simpa using hg2)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h

private structure Spread {ι : Type*} (S : Finset ι) (x : ι → ℂ) (w : ι → ℝ) (K α δ M : ℝ) :
    Prop where
  nonneg : ∀ i ∈ S, 0 ≤ w i
  bound : ∀ i ∈ S, ‖x i‖ ≤ M
  growth : ∀ (y : ℂ) (ρ : ℝ), δ ≤ ρ → ∑ i ∈ S with ‖x i - y‖ < ρ, w i ≤ K * ρ ^ α
  one_le : 1 ≤ M
  pos : 0 ≤ K
  exponent : 0 ≤ α

private theorem Spread.strip {ι : Type*} {S : Finset ι} {x : ι → ℂ} {w : ι → ℝ} {K α δ M : ℝ}
    (h : Spread S x w K α δ M) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : δ ≤ θ) (m : ℤ) :
    ∑ i ∈ S, (if ⌊(x i).im / θ⌋ = m then w i else 0) ≤ 3 * M / θ * (K * (2 * θ) ^ α) := by
  classical
  rw [← Finset.sum_filter]
  have hM := h.one_le
  have hK := h.pos
  refine (thin_mass S x w h.nonneg h.growth hθ hδ h.pos (ℓ := 2 * M) (by linarith) (-M) (m * θ)
    (fun i ↦ ⌊(x i).im / θ⌋ = m) fun i hi hm ↦ ?_).trans ?_
  · have h1 := Int.floor_eq_iff.mp hm
    rw [le_div_iff₀ hθ, div_lt_iff₀ hθ] at h1
    have h2 := abs_le.mp ((Complex.abs_re_le_norm (x i)).trans (h.bound i hi))
    exact ⟨⟨h2.1, by linarith [h2.2]⟩, h1.1, by linarith [h1.2]⟩
  · gcongr
    rw [div_add_one hθ.ne']
    gcongr
    linarith

private theorem Nice.norm_osc_le {A : ℝ → ℂ} {a b c : ℝ} (hA : Nice A a b) (ha : 0 ≤ a)
    (hb : b ≤ c) (hc : 0 ≤ c) (R : ℝ) (y : ℂ) : ‖osc R A y‖ ≤ √c * √(nsq A) := by
  have hm2 : MemLp (fun t ↦ ‖A t‖) 2 (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq hA.meas.norm.aestronglyMeasurable).mpr hA.integrable_sq
  let u : ℝ → ℝ := (Set.Icc 0 c).indicator fun _ ↦ 1
  have hu2 (t : ℝ) : u t ^ 2 = u t := by
    by_cases ht : t ∈ Set.Icc 0 c <;> simp [u, ht]
  have hum : Measurable u := measurable_const.indicator measurableSet_Icc
  have hui : ∫ t, u t = c := by
    simp only [u]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hc]
    simp
  have hu : MemLp u 2 (volume : Measure ℝ) := by
    refine (memLp_two_iff_integrable_sq hum.aestronglyMeasurable).mpr ?_
    simp only [hu2]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have h := integral_mul_le_sqrt (μ := volume) (f := u) (g := fun t ↦ ‖A t‖)
    (fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t) (fun t ↦ norm_nonneg _) hu hm2
  simp only [hu2, hui] at h
  refine le_trans (le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)) h
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only
  rw [norm_mul, norm_wv, mul_one]
  by_cases ht : A t = 0
  · simp [ht]
  · have := hA.supp t ht
    have ht' : t ∈ Set.Icc 0 c := ⟨ha.trans this.1, this.2.trans hb⟩
    simp only [u]
    rw [Set.indicator_of_mem ht', one_mul]

/-- The trivial estimate on one strip. -/
private theorem strip_trivial {ι : Type*} {S : Finset ι} {x : ι → ℂ} {w : ι → ℝ} {K α δ M : ℝ}
    (h : Spread S x w K α δ M) {R θ L : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : δ ≤ θ) (hL : 1 ≤ L)
    (m : ℤ) (l : ι → ℂ) (hl : ∀ i ∈ S, ‖l i‖ ≤ if ⌊(x i).im / θ⌋ = m then w i else 0)
    {A A' : ℝ → ℂ} {a b a' b' : ℝ} (hA : Nice A a b) (hA' : Nice A' a' b') (ha : 0 ≤ a)
    (hb : b ≤ L * θ) (ha' : 0 ≤ a') (hb' : b' ≤ L * θ) :
    ‖∑ i ∈ S, l i * (osc R A (x i) * (starRingEnd ℂ) (osc R A' (x i)))‖ ≤
      3 * M * K * L * 2 ^ α * θ ^ α * (√(nsq A) * √(nsq A')) := by
  have hLθ : 0 ≤ L * θ := by positivity
  have hK := h.pos
  have hM := h.one_le
  calc
    _ ≤ ∑ i ∈ S, (if ⌊(x i).im / θ⌋ = m then w i else 0) *
        ((√(L * θ) * √(nsq A)) * (√(L * θ) * √(nsq A'))) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      have h1 := hA.norm_osc_le ha hb hLθ R (x i)
      have h2 := hA'.norm_osc_le ha' hb' hLθ R (x i)
      have h3 := hl i hi
      have h4 := (norm_nonneg _).trans h3
      gcongr
    _ ≤ 3 * M / θ * (K * (2 * θ) ^ α) *
        ((√(L * θ) * √(nsq A)) * (√(L * θ) * √(nsq A'))) := by
      rw [← Finset.sum_mul]
      gcongr
      exact h.strip hθ hθ1 hδ m
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) hθ.le]
      have := Real.mul_self_sqrt hLθ
      calc
        _ = 3 * M / θ * (K * (2 ^ α * θ ^ α)) * (√(L * θ) * √(L * θ)) *
            (√(nsq A) * √(nsq A')) := by ring
        _ = _ := by
          rw [this]
          field_simp

private theorem hat_chord_sq {ι : Type*} {S : Finset ι} {x : ι → ℂ} {w : ι → ℝ} {K α δ M : ℝ}
    (h : Spread S x w K α δ M) {R θ L : ℝ} (hθ : 0 < θ) (hL : 1 ≤ L) (hLθ : L * θ ≤ 1)
    (hRδ : δ * R ≤ 1) (hRθ : 1 ≤ R * θ) (hR : 0 < R)
    (m : ℤ) (l : ι → ℂ) (hl : ∀ i ∈ S, ‖l i‖ ≤ if ⌊(x i).im / θ⌋ = m then w i else 0)
    {Ξ : Set ℂ} (hΞ : MeasurableSet Ξ)
    (hΞ' : ∀ ξ ∈ Ξ, |ξ.re| ≤ L ^ 2 * R * θ ^ 2 ∧ |ξ.im| ≤ L * R * θ) :
    ENNReal.ofReal (4 / (R ^ 2 * (θ / 2))) * ∫⁻ ξ in Ξ, ENNReal.ofReal (‖hat S x l ξ‖ ^ 2) ≤
      ENNReal.ofReal (2 ^ 18 * 4 ^ α * L ^ 3 * M * K ^ 2 * R ^ (-α)) := by
  classical
  have hK := h.pos
  have hM := h.one_le
  have hα := h.exponent
  have hL0 : 0 < L := one_pos.trans_le hL
  have hθ1 : θ ≤ 1 := (le_mul_of_one_le_left hθ.le hL).trans hLθ
  have hδR : δ ≤ 1 / R := (le_div_iff₀ hR).mpr hRδ
  have hRθ' : 1 / R ≤ θ := (div_le_iff₀ hR).mpr (by linarith)
  have hR1 : 1 / R ≤ 1 / (R * θ) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_right hR.le hθ1)
  let w' (i : ι) : ℝ := if ⌊(x i).im / θ⌋ = m then w i else 0
  have hw' (i) (hi : i ∈ S) : 0 ≤ w' i := by
    simp only [w']
    split_ifs
    · exact h.nonneg i hi
    · exact le_rfl
  have hww (i) (hi : i ∈ S) : w' i ≤ w i := by
    simp only [w']
    split_ifs
    · exact le_rfl
    · exact h.nonneg i hi
  have hgrow (y : ℂ) (ρ : ℝ) (hρ : δ ≤ ρ) :
      ∑ i ∈ S with ‖x i - y‖ < ρ, w' i ≤ K * ρ ^ α :=
    (Finset.sum_le_sum fun i hi ↦ hww i (Finset.mem_filter.mp hi).1).trans (h.growth y ρ hρ)
  let p : ℝ := 1 / (16 * L ^ 2 * R * θ ^ 2)
  let q : ℝ := 1 / (16 * L * R * θ)
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  let A : ℝ := 2 / θ * (K * (2 * (1 / (R * θ))) ^ α)
  have hA : 0 ≤ A := by positivity
  have hbox (y : ℂ) : ∑ i ∈ S with |y.re - (x i).re| < p ∧ |y.im - (x i).im| < q, w' i ≤ A := by
    refine (thin_mass S x w' hw' hgrow (ρ := 1 / (R * θ)) (by positivity) (hδR.trans hR1) hK
      (ℓ := 2 * p) (by positivity) (y.re - p) (y.im - q)
      (fun i ↦ |y.re - (x i).re| < p ∧ |y.im - (x i).im| < q) fun i _ hi ↦ ?_).trans ?_
    · rw [abs_lt, abs_lt] at hi
      have : 2 * q ≤ 1 / (R * θ) := by
        simp only [q]
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hR hθ, mul_le_mul_of_nonneg_right hL (mul_pos hR hθ).le]
      exact ⟨⟨by linarith [hi.1.2], by linarith [hi.1.1]⟩, by linarith [hi.2.2],
        by linarith [hi.2.1]⟩
    · simp only [A]
      gcongr
      have e : 2 * p / (1 / (R * θ)) = 1 / (8 * L ^ 2 * θ) := by
        simp only [p]
        field_simp
        norm_num
      have e1 : 1 / (8 * L ^ 2 * θ) ≤ 1 / θ := by
        apply one_div_le_one_div_of_le hθ
        nlinarith [one_le_pow₀ hL (n := 2)]
      have e2 : 1 ≤ 1 / θ := (one_le_div hθ).mpr hθ1
      rw [e, show 2 / θ = 1 / θ + 1 / θ by ring]
      linarith
  have hsum : ∑ i ∈ S, w' i ≤ 3 * M / θ * (K * (2 * θ) ^ α) :=
    h.strip hθ hθ1 (hδR.trans hRθ') m
  have hm := hat_box S x w' l hl hp hq hA hbox hΞ fun ξ hξ ↦ by
    obtain ⟨h1, h2⟩ := hΞ' ξ hξ
    have e1 : p * |ξ.re| ≤ 1 / 16 := by
      calc
        _ ≤ p * (L ^ 2 * R * θ ^ 2) := by gcongr
        _ = 1 / 16 := by simp only [p]; field_simp
    have e2 : q * |ξ.im| ≤ 1 / 16 := by
      calc
        _ ≤ q * (L * R * θ) := by gcongr
        _ = 1 / 16 := by simp only [q]; field_simp
    have h3 : p * |ξ.re| + q * |ξ.im| ≤ 1 / 8 := by linarith
    calc
      _ ≤ 2 * Real.pi * (1 / 8) := by gcongr
      _ ≤ 1 := by linarith [Real.pi_le_four]
  refine (mul_le_mul_right hm _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ ≤ 4 / (R ^ 2 * (θ / 2)) * (16 * A * (3 * M / θ * (K * (2 * θ) ^ α)) / (p * q)) := by gcongr
    _ = (3 * 2 ^ 16) * 4 ^ α * L ^ 3 * M * K ^ 2 * R ^ (-α) := by
      have e1 : (2 * (1 / (R * θ))) ^ α * (2 * θ) ^ α = 4 ^ α * R ^ (-α) := by
        rw [← Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg hR.le,
          ← Real.inv_rpow hR.le, ← Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        field_simp
        norm_num
      calc
        _ = 3 * 2 ^ 16 * L ^ 3 * M * K ^ 2 *
            ((2 * (1 / (R * θ))) ^ α * (2 * θ) ^ α) := by
          simp only [A, p, q]
          field_simp
          norm_num
        _ = _ := by rw [e1]; ring
    _ ≤ _ := by gcongr; norm_num

/-- The transversal estimate on one strip. -/
private theorem strip_transversal {ι : Type*} {S : Finset ι} {x : ι → ℂ} {w : ι → ℝ}
    {K α δ M : ℝ} (h : Spread S x w K α δ M) {R θ L : ℝ} (hθ : 0 < θ) (hL : 1 ≤ L)
    (hLθ : L * θ ≤ 1) (hRδ : δ * R ≤ 1) (hRθ : 1 ≤ R * θ) (hR : 0 < R)
    (m : ℤ) (l : ι → ℂ) (hl : ∀ i ∈ S, ‖l i‖ ≤ if ⌊(x i).im / θ⌋ = m then w i else 0)
    {A A' : ℝ → ℂ} {a b a' b' : ℝ} (hA : Nice A a b) (hA' : Nice A' a' b') (ha : 0 ≤ a)
    (hb : b ≤ L * θ) (ha' : 0 ≤ a') (hb' : b' ≤ L * θ) (hsep : b + θ / 2 ≤ a') :
    ‖∑ i ∈ S, l i * (osc R A (x i) * (starRingEnd ℂ) (osc R A' (x i)))‖ ≤
      √(2 ^ 18 * 4 ^ α * L ^ 3 * M * K ^ 2 * R ^ (-α)) * (√(nsq A) * √(nsq A')) := by
  classical
  have hK := h.pos
  have hM := h.one_le
  let Z (p : ℝ × ℝ) : ℂ := hat S x l (circ R p.1 - circ R p.2)
  have hZc : Continuous Z := (continuous_hat S x l).comp
    (((continuous_circ R).comp continuous_fst).sub ((continuous_circ R).comp continuous_snd))
  let U : Set (ℝ × ℝ) := {p | (p.1 ∈ Set.Icc 0 (L * θ) ∧ p.2 ∈ Set.Icc 0 (L * θ)) ∧
    θ / 2 ≤ p.2 - p.1}
  have hU : MeasurableSet U := by
    have h1 : MeasurableSet {p : ℝ × ℝ | θ / 2 ≤ p.2 - p.1} :=
      measurableSet_le measurable_const (measurable_snd.sub measurable_fst)
    have h2 : MeasurableSet (Set.Icc 0 (L * θ) ×ˢ Set.Icc 0 (L * θ)) :=
      measurableSet_Icc.prod measurableSet_Icc
    exact h2.inter h1
  have hUv : volume U ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (t := Set.Icc 0 (L * θ) ×ˢ Set.Icc 0 (L * θ))
      fun p hp ↦ hp.1)
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  let u (p : ℝ × ℝ) : ℝ := U.indicator (fun p ↦ ‖Z p‖) p
  have hum : Measurable u := hZc.norm.measurable.indicator hU
  have hZb (p : ℝ × ℝ) : ‖Z p‖ ≤ ∑ i ∈ S, ‖l i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_wv, mul_one]
  have hu2 : MemLp u 2 (volume : Measure (ℝ × ℝ)) := by
    refine (memLp_two_iff_integrable_sq hum.aestronglyMeasurable).mpr ?_
    refine integrable_of_box (hum.pow_const 2).aestronglyMeasurable
      (B := (∑ i ∈ S, ‖l i‖) ^ 2) (fun p ↦ ?_) hUv fun p hp ↦ ?_
    · rw [norm_pow]
      gcongr
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_norm]
      exact hZb p
    · by_contra h'
      simp [u, h'] at hp
  have hsq : ∫ p, u p ^ 2 ≤ 2 ^ 18 * 4 ^ α * L ^ 3 * M * K ^ 2 * R ^ (-α) := by
    let Ξ : Set ℂ := {ξ | |ξ.re| ≤ L ^ 2 * R * θ ^ 2} ∩ {ξ | |ξ.im| ≤ L * R * θ}
    have hΞ : MeasurableSet Ξ := by
      refine MeasurableSet.inter ?_ ?_
      · exact (isClosed_le (by fun_prop) continuous_const).measurableSet
      · exact (isClosed_le (by fun_prop) continuous_const).measurableSet
    let Ψ : ℂ → ℝ≥0∞ := Ξ.indicator fun ξ ↦ ENNReal.ofReal (‖hat S x l ξ‖ ^ 2)
    have hΨ : Measurable Ψ :=
      (((continuous_hat S x l).norm.pow 2).measurable.ennreal_ofReal).indicator hΞ
    have hmem {t t' : ℝ} (h : (t, t') ∈ U) : circ R t - circ R t' ∈ Ξ := by
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [Set.mem_Icc] at h1 h2 h3
      constructor
      · change |(circ R t - circ R t').re| ≤ _
        rw [Complex.sub_re, circ_re, circ_re, ← mul_sub, abs_mul, abs_of_pos hR]
        have c (r : ℝ) (hr : 0 ≤ r ∧ r ≤ L * θ) : 1 - (L * θ) ^ 2 / 2 ≤ Real.cos r := by
          have := Real.one_sub_sq_div_two_le_cos (x := r)
          have := pow_le_pow_left₀ hr.1 hr.2 2
          linarith
        have : |Real.cos t - Real.cos t'| ≤ (L * θ) ^ 2 := by
          have := sq_nonneg (L * θ)
          rw [abs_le]
          constructor <;>
            linarith [c t h1, c t' h2, Real.cos_le_one t, Real.cos_le_one t']
        calc
          _ ≤ R * (L * θ) ^ 2 := by gcongr
          _ = _ := by ring
      · change |(circ R t - circ R t').im| ≤ _
        rw [Complex.sub_im, circ_im, circ_im, ← mul_sub, abs_mul, abs_of_pos hR]
        have : |Real.sin t - Real.sin t'| ≤ L * θ := by
          have h4 := Real.abs_sin_sub_sin_le t t'
          refine h4.trans ?_
          rw [abs_le]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        calc
          _ ≤ R * (L * θ) := by gcongr
          _ = _ := by ring
    have hle : ∫⁻ p, ENNReal.ofReal (u p ^ 2) ≤
        ENNReal.ofReal (2 ^ 18 * 4 ^ α * L ^ 3 * M * K ^ 2 * R ^ (-α)) := by
      rw [Measure.volume_eq_prod, lintegral_prod _ (hum.pow_const 2).ennreal_ofReal.aemeasurable]
      refine le_trans ?_ ((lintegral_chord_le hR (half_pos hθ) hΨ).trans ?_)
      · rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem ht, ← lintegral_indicator measurableSet_Icc]
          refine lintegral_mono fun t' ↦ ?_
          by_cases hp : (t, t') ∈ U
          · have ht' : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.2.1, hp.1.2.2.trans hLθ⟩
            rw [Set.indicator_of_mem ht', ite_eq_left hp.2]
            simp only [Ψ, u, Z, Set.indicator_of_mem hp, Set.indicator_of_mem (hmem hp), le_refl]
          · simp [u, Set.indicator_of_notMem hp]
        · have (t' : ℝ) : (t, t') ∉ U := fun hp ↦ ht ⟨hp.1.1.1, hp.1.1.2.trans hLθ⟩
          simp [u, Set.indicator_of_notMem (this _)]
      · simp only [Ψ]
        rw [lintegral_indicator hΞ]
        exact hat_chord_sq h hθ hL hLθ hRδ hRθ hR m l hl hΞ fun ξ hξ ↦ hξ
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p ↦ by positivity)
      (hum.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  let f (p : ℝ × ℝ) : ℝ := ‖A p.1‖ * ‖A' p.2‖
  have hf2 : MemLp f 2 (volume : Measure (ℝ × ℝ)) := by
    have hfm : Measurable f :=
      (hA.meas.norm.comp measurable_fst).mul (hA'.meas.norm.comp measurable_snd)
    refine (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mpr ?_
    have := hA.integrable_sq.mul_prod hA'.integrable_sq
    refine this.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [f, mul_pow]
  have hfi : ∫ p, f p ^ 2 = nsq A * nsq A' := by
    unfold nsq
    rw [← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [f, mul_pow]
  have key : ∑ i ∈ S, l i * (osc R A (x i) * (starRingEnd ℂ) (osc R A' (x i))) =
      ∫ p : ℝ × ℝ, (A p.1 * (starRingEnd ℂ) (A' p.2)) * Z p := by
    have one (y : ℂ) : osc R A y * (starRingEnd ℂ) (osc R A' y) =
        ∫ p : ℝ × ℝ, (A p.1 * (starRingEnd ℂ) (A' p.2)) * wv y (circ R p.1 - circ R p.2) := by
      unfold osc
      rw [← integral_conj, ← integral_prod_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only
      rw [map_mul, ← wv_sub_right]
      ring
    have int (y : ℂ) : Integrable fun p : ℝ × ℝ ↦
        (A p.1 * (starRingEnd ℂ) (A' p.2)) * wv y (circ R p.1 - circ R p.2) := by
      have h1 : Integrable fun t ↦ (starRingEnd ℂ) (A' t) :=
        hA'.integrable.congr'
          (Complex.continuous_conj.measurable.comp hA'.meas).aestronglyMeasurable (by simp)
      refine (hA.integrable.mul_prod h1).mul_bdd (c := 1) ?_
        (Filter.Eventually.of_forall fun t ↦ (norm_wv _ _).le)
      exact ((continuous_wv y).comp (((continuous_circ R).comp continuous_fst).sub
        ((continuous_circ R).comp continuous_snd))).aestronglyMeasurable
    simp only [one, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ ↦ (int (x i)).const_mul _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Z, hat, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [key]
  calc
    _ ≤ ∫ p, f p * u p := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [f]
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      by_cases h1 : A p.1 = 0
      · simp [h1]
      by_cases h2 : A' p.2 = 0
      · simp [h2]
      have s1 := hA.supp _ h1
      have s2 := hA'.supp _ h2
      have hp : p ∈ U := ⟨⟨⟨ha.trans s1.1, s1.2.trans hb⟩, ha'.trans s2.1, s2.2.trans hb'⟩,
        by linarith [s1.2, s2.1]⟩
      simp only [u, Set.indicator_of_mem hp]
    _ ≤ √(nsq A * nsq A') * √(2 ^ 18 * 4 ^ α * L ^ 3 * M * K ^ 2 * R ^ (-α)) := by
      rw [← hfi]
      refine (integral_mul_le_sqrt (fun p ↦ by positivity)
        (fun p ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) p) hf2 hu2).trans ?_
      gcongr
    _ = _ := by rw [Real.sqrt_mul (nsq_nonneg A)]; ring

private noncomputable def quad {ι : Type*} (S : Finset ι) (x : ι → ℂ) (w : ι → ℝ) (R : ℝ)
    (g g' : ℝ → ℂ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * (osc R g (x i) * (starRingEnd ℂ) (osc R g' (x i)))

private noncomputable def turn (c : ℝ) (y : ℂ) : ℂ := y * Complex.exp ((-c : ℝ) * Complex.I)

private theorem wv_turn (c R t : ℝ) (y : ℂ) :
    wv y (circ R (c + t)) = wv (turn c y) (circ R t) := by
  unfold wv turn
  congr 3
  rw [circ_re, circ_im, circ_re, circ_im, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
    Real.cos_add, Real.sin_add]
  ring

private theorem Spread.turn {ι : Type*} {S : Finset ι} {x : ι → ℂ} {w : ι → ℝ} {K α δ M : ℝ}
    (h : Spread S x w K α δ M) (c : ℝ) : Spread S (fun i ↦ turn c (x i)) w K α δ M where
  nonneg := h.nonneg
  bound i hi := by
    unfold FalconerDistanceSetWanted.turn
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact h.bound i hi
  growth y ρ hρ := by
    refine le_trans (le_of_eq ?_) (h.growth (y * Complex.exp ((c : ℝ) * Complex.I)) ρ hρ)
    refine Finset.sum_congr (Finset.filter_congr fun i _ ↦ ?_) fun _ _ ↦ rfl
    have e : Complex.exp ((c : ℝ) * Complex.I) * Complex.exp ((-c : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    have : FalconerDistanceSetWanted.turn c (x i) - y =
        (x i - y * Complex.exp ((c : ℝ) * Complex.I)) * Complex.exp ((-c : ℝ) * Complex.I) := by
      unfold FalconerDistanceSetWanted.turn
      linear_combination y * e
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  one_le := h.one_le
  pos := h.pos
  exponent := h.exponent

private theorem osc_shift (c R : ℝ) (g : ℝ → ℂ) (y : ℂ) :
    osc R g y = osc R (fun t ↦ g (c + t)) (turn c y) := by
  unfold osc
  rw [← integral_add_left_eq_self _ c]
  simp only [wv_turn]

private theorem nsq_shift (c : ℝ) (g : ℝ → ℂ) : nsq (fun t ↦ g (c + t)) = nsq g :=
  integral_add_left_eq_self (fun t ↦ ‖g t‖ ^ 2) c

private theorem Nice.shift {g : ℝ → ℂ} {a b : ℝ} (c : ℝ) (hg : Nice g (c + a) (c + b)) :
    Nice (fun t ↦ g (c + t)) a b where
  meas := hg.meas.comp (measurable_const_add c)
  bdd := hg.bdd.imp fun _ h t ↦ h _
  supp t ht := by
    have := hg.supp _ ht
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

private theorem Nice.mono {g : ℝ → ℂ} {a b a' b' : ℝ} (hg : Nice g a b) (ha : a' ≤ a)
    (hb : b ≤ b') : Nice g a' b' :=
  ⟨hg.meas, hg.bdd, fun t ht ↦ ⟨ha.trans (hg.supp t ht).1, (hg.supp t ht).2.trans hb⟩⟩

private theorem Nice.split {g : ℝ → ℂ} {a b : ℝ} (hg : Nice g a b) (c : ℝ) :
    ∃ g₁ g₂, Nice g₁ a c ∧ Nice g₂ c b ∧ nsq g₁ + nsq g₂ = nsq g ∧
      ∀ R y, osc R g y = osc R g₁ y + osc R g₂ y := by
  obtain ⟨B, hB⟩ := hg.bdd
  have h1 : Nice ((Set.Iic c).indicator g) a c := by
    refine ⟨hg.meas.indicator measurableSet_Iic, ⟨B, fun t ↦
      (norm_indicator_le_norm_self _ _).trans (hB t)⟩, fun t ht ↦ ?_⟩
    have ht' := Set.mem_of_indicator_ne_zero ht
    rw [Set.indicator_of_mem ht'] at ht
    exact ⟨(hg.supp t ht).1, ht'⟩
  have h2 : Nice ((Set.Ioi c).indicator g) c b := by
    refine ⟨hg.meas.indicator measurableSet_Ioi, ⟨B, fun t ↦
      (norm_indicator_le_norm_self _ _).trans (hB t)⟩, fun t ht ↦ ?_⟩
    have ht' := Set.mem_of_indicator_ne_zero ht
    rw [Set.indicator_of_mem ht'] at ht
    exact ⟨le_of_lt ht', (hg.supp t ht).2⟩
  refine ⟨_, _, h1, h2, ?_, fun R y ↦ ?_⟩
  · unfold nsq
    rw [← integral_add h1.integrable_sq h2.integrable_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ≤ c
    · simp [Set.indicator, ht, not_lt.mpr ht]
    · simp [Set.indicator, ht, not_le.mp ht]
  · unfold osc
    rw [← integral_add (osc_integrable h1 y) (osc_integrable h2 y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ≤ c
    · simp [Set.indicator, ht, not_lt.mpr ht]
    · simp [Set.indicator, ht, not_le.mp ht]

private noncomputable def farC (K α M : ℝ) : ℝ :=
  1600 * Real.pi * M ^ 2 * √(2 ^ 18 * 4 ^ α * 125 * M * K ^ 2)

private noncomputable def nearC (K α M : ℝ) : ℝ :=
  1600 * Real.pi * M ^ 2 * (15 * M * K * 2 ^ α)

/-- The estimate for two arcs of comparable length, separated or very short. -/
private theorem quad_base {ι : Type*} {S : Finset ι} {x : ι → ℂ} {w : ι → ℝ} {K α δ M : ℝ}
    (h : Spread S x w K α δ M) {R θ : ℝ} (hθ : 0 < θ) (hθ1 : 5 * θ ≤ 1) (hRδ : δ * R ≤ 1)
    (hRθ : 1 ≤ R * θ ^ 2) (hR : 0 < R) {g g' : ℝ → ℂ} {c a b a' b' : ℝ}
    (hg : Nice g (c + a) (c + b)) (hg' : Nice g' (c + a') (c + b')) (ha : 0 ≤ a)
    (hb : b ≤ 4 * θ) (ha' : 0 ≤ a') (hb' : b' ≤ 4 * θ) :
    ‖quad S x w R g g'‖ ≤ nearC K α M * θ ^ α * (√(nsq g) * √(nsq g')) ∧
    (b + θ ≤ a' → ‖quad S x w R g g'‖ ≤
      farC K α M * √(R ^ (-α)) * (√(nsq g) * √(nsq g'))) := by
  have hK := h.pos
  have hM := h.one_le
  have hpi := Real.two_le_pi
  have hθ2 : θ ≤ 1 := by linarith
  have hRθ1 : 1 ≤ R * θ := hRθ.trans (by nlinarith [mul_pos hR hθ])
  let s : ℝ := 1 / (2 * Real.pi * R * θ)
  have hs : 0 < s := by positivity
  have hsθ : 2 * Real.pi * R * (s * θ) = 1 := by
    simp only [s]
    field_simp
  have hs2 : s ≤ θ / 2 := by
    simp only [s]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hRθ Real.pi_pos.le]
  have hδθ : δ ≤ θ := by
    have h1 : δ ≤ 1 / R := (le_div_iff₀ hR).mpr hRδ
    exact h1.trans ((div_le_iff₀ hR).mpr (by linarith))
  have h' := h.turn c
  have e : quad S x w R g g' = ∑ i ∈ S, (w i : ℂ) *
      (osc R (fun t ↦ g (c + t)) (turn c (x i)) *
        (starRingEnd ℂ) (osc R (fun t ↦ g' (c + t)) (turn c (x i)))) := by
    unfold quad
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [osc_shift c R g, osc_shift c R g']
  have red (D : ℝ) (hD : 0 ≤ D) := strip_reduction S (fun i ↦ turn c (x i)) w h'.nonneg hM
    h'.bound hs hθ hsθ (L := 5) (by norm_num) hθ1 hD (hg.shift c) (hg'.shift c) ha
    (by linarith) ha' (by linarith)
  rw [← e, nsq_shift, nsq_shift] at red
  constructor
  · refine (red (3 * M * K * 5 * 2 ^ α * θ ^ α) (by positivity) fun m l hl A A' hA hA' ↦
      strip_trivial h' hθ hθ2 hδθ (by norm_num) m l hl hA hA' ha (by linarith) ha'
        (by linarith)).trans (le_of_eq ?_)
    unfold nearC
    ring
  · intro hsep
    refine (red (√(2 ^ 18 * 4 ^ α * 5 ^ 3 * M * K ^ 2 * R ^ (-α))) (by positivity)
      fun m l hl A A' hA hA' ↦ strip_transversal h' hθ (by norm_num) hθ1 hRδ hRθ1 hR m l hl hA hA'
        ha (by linarith) ha' (by linarith) (by linarith)).trans (le_of_eq ?_)
    unfold farC
    rw [Real.sqrt_mul (by positivity), show (5 : ℝ) ^ 3 = 125 by norm_num]
    ring

private theorem quad_split {ι : Type*} (S : Finset ι) (x : ι → ℂ) (w : ι → ℝ) (R : ℝ)
    {g g₁ g₂ g' g₁' g₂' : ℝ → ℂ} (h : ∀ y, osc R g y = osc R g₁ y + osc R g₂ y)
    (h' : ∀ y, osc R g' y = osc R g₁' y + osc R g₂' y) :
    quad S x w R g g' = quad S x w R g₁ g₁' + quad S x w R g₁ g₂' +
      quad S x w R g₂ g₁' + quad S x w R g₂ g₂' := by
  unfold quad
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h, h', map_add]
  ring

private theorem quad_swap {ι : Type*} (S : Finset ι) (x : ι → ℂ) (w : ι → ℝ) (R : ℝ)
    (g g' : ℝ → ℂ) : ‖quad S x w R g' g‖ = ‖quad S x w R g g'‖ := by
  rw [← RCLike.norm_conj (quad S x w R g g')]
  unfold quad
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

private theorem quad_adj {ι : Type*} {S : Finset ι} {x : ι → ℂ} {w : ι → ℝ} {K α δ M : ℝ}
    (h : Spread S x w K α δ M) {R θ D : ℝ} (hθ : 0 < θ) (hRδ : δ * R ≤ 1)
    (hRθ : 1 ≤ R * θ ^ 2) (hR : 0 < R) (hD1 : nearC K α M * θ ^ α ≤ D)
    (hD2 : farC K α M * √(R ^ (-α)) ≤ D) (hD : 0 ≤ D) (m : ℕ) :
    5 * (2 ^ m * θ) ≤ 1 → ∀ (c : ℝ) (g g' : ℝ → ℂ), Nice g c (c + 2 ^ m * θ) →
      Nice g' (c + 2 ^ m * θ) (c + 2 * (2 ^ m * θ)) →
      ‖quad S x w R g g'‖ ≤ (3 * m + 1) * D * (√(nsq g) * √(nsq g')) := by
  induction m with
  | zero =>
    intro hm c g g' hg hg'
    simp only [pow_zero, one_mul] at hm hg hg'
    have h1 := (quad_base h hθ hm hRδ hRθ hR (c := c) (a := 0) (b := θ) (a' := θ) (b' := 2 * θ)
      (by simpa using hg) hg' le_rfl (by linarith) hθ.le (by linarith)).1
    refine h1.trans ?_
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    gcongr
  | succ m ih =>
    intro hm c g g' hg hg'
    let ℓ := 2 ^ m * θ
    have hℓ : 0 < ℓ := by positivity
    have hℓθ : θ ≤ ℓ := le_mul_of_one_le_left hθ.le (one_le_pow₀ (by norm_num))
    have e : 2 ^ (m + 1) * θ = 2 * ℓ := by
      simp only [ℓ]
      ring
    rw [e] at hm hg hg'
    have hm' : 5 * ℓ ≤ 1 := by linarith
    have hRℓ : 1 ≤ R * ℓ ^ 2 := hRθ.trans (by gcongr)
    obtain ⟨g₁, g₂, n1, n2, ns, no⟩ := hg.split (c + ℓ)
    obtain ⟨g₁', g₂', n1', n2', ns', no'⟩ := hg'.split (c + 3 * ℓ)
    have z1 := nsq_nonneg g₁
    have z2 := nsq_nonneg g₂
    have z1' := nsq_nonneg g₁'
    have z2' := nsq_nonneg g₂'
    have far {f f' : ℝ → ℂ} {a a' : ℝ} (hf : Nice f (c + a) (c + (a + ℓ)))
        (hf' : Nice f' (c + a') (c + (a' + ℓ))) (ha : 0 ≤ a) (haa : a + ℓ + ℓ ≤ a')
        (ha' : a' + ℓ ≤ 4 * ℓ) (q : nsq f ≤ nsq g) (q' : nsq f' ≤ nsq g') :
        ‖quad S x w R f f'‖ ≤ D * (√(nsq g) * √(nsq g')) := by
      refine ((quad_base h hℓ hm' hRδ hRℓ hR hf hf' ha (by linarith) (by linarith) ha').2
        haa).trans ?_
      gcongr
    have b1 := far (a := 0) (a' := 2 * ℓ) (n1.mono (by linarith) (by linarith))
      (n1'.mono (by linarith) (by linarith)) le_rfl (by linarith) (by linarith)
      (by linarith) (by linarith)
    have b2 := far (a := 0) (a' := 3 * ℓ) (n1.mono (by linarith) (by linarith))
      (n2'.mono (by linarith) (by linarith)) le_rfl (by linarith) (by linarith)
      (by linarith) (by linarith)
    have b3 := far (a := ℓ) (a' := 3 * ℓ) (n2.mono (by linarith) (by linarith))
      (n2'.mono (by linarith) (by linarith)) hℓ.le (by linarith) (by linarith)
      (by linarith) (by linarith)
    have b4 : ‖quad S x w R g₂ g₁'‖ ≤ (3 * m + 1) * D * (√(nsq g) * √(nsq g')) := by
      refine (ih hm' (c + ℓ) g₂ g₁' (n2.mono le_rfl (by linarith))
        (n1'.mono (by linarith) (by linarith))).trans ?_
      gcongr <;> linarith
    rw [quad_split S x w R (no R) (no' R)]
    refine (norm_add₄_le).trans ?_
    push_cast
    linarith

private theorem quad_self {ι : Type*} {S : Finset ι} {x : ι → ℂ} {w : ι → ℝ} {K α δ M : ℝ}
    (h : Spread S x w K α δ M) {R θ D : ℝ} (hθ : 0 < θ) (hRδ : δ * R ≤ 1)
    (hRθ : 1 ≤ R * θ ^ 2) (hR : 0 < R) (hD1 : nearC K α M * θ ^ α ≤ D)
    (hD2 : farC K α M * √(R ^ (-α)) ≤ D) (hD : 0 ≤ D) (m : ℕ) :
    5 * (2 ^ m * θ) ≤ 1 → ∀ (c : ℝ) (g : ℝ → ℂ), Nice g c (c + 2 ^ m * θ) →
      ‖quad S x w R g g‖ ≤ (m + 1) * (3 * m + 1) * D * nsq g := by
  induction m with
  | zero =>
    intro hm c g hg
    simp only [pow_zero, one_mul] at hm hg
    have hg0 : Nice g (c + 0) (c + θ) := by simpa using hg
    have h1 := (quad_base h hθ hm hRδ hRθ hR hg0 hg0 le_rfl (by linarith) le_rfl
      (by linarith)).1
    rw [Real.mul_self_sqrt (nsq_nonneg g)] at h1
    refine h1.trans ?_
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    exact mul_le_mul_of_nonneg_right hD1 (nsq_nonneg g)
  | succ m ih =>
    intro hm c g hg
    let ℓ := 2 ^ m * θ
    have hℓ : 0 < ℓ := by positivity
    have e : 2 ^ (m + 1) * θ = 2 * ℓ := by
      simp only [ℓ]
      ring
    rw [e] at hm hg
    have hm' : 5 * ℓ ≤ 1 := by linarith
    obtain ⟨g₁, g₂, n1, n2, ns, no⟩ := hg.split (c + ℓ)
    have z1 := nsq_nonneg g₁
    have z2 := nsq_nonneg g₂
    have b1 := ih hm' c g₁ n1
    have b2 := ih hm' (c + ℓ) g₂ (n2.mono le_rfl (by linarith))
    have b3 := quad_adj h hθ hRδ hRθ hR hD1 hD2 hD m hm' c g₁ g₂ n1 n2
    have b4 := quad_swap S x w R g₁ g₂
    have am : 2 * (√(nsq g₁) * √(nsq g₂)) ≤ nsq g := by
      rw [← ns]
      nlinarith [sq_nonneg (√(nsq g₁) - √(nsq g₂)), Real.sq_sqrt z1, Real.sq_sqrt z2]
    have am' := mul_le_mul_of_nonneg_left am (show 0 ≤ (3 * (m : ℝ) + 1) * D by positivity)
    have z : 0 ≤ D * nsq g := mul_nonneg hD (nsq_nonneg g)
    rw [quad_split S x w R (no R) (no R)]
    refine (norm_add₄_le).trans ?_
    calc
      _ ≤ (m + 1) * (3 * m + 1) * D * (nsq g₁ + nsq g₂) + (3 * m + 1) * D * nsq g := by
        linarith
      _ = (m + 2) * (3 * m + 1) * (D * nsq g) := by rw [ns]; ring
      _ ≤ (m + 2) * (3 * m + 4) * (D * nsq g) := by gcongr; norm_num
      _ = _ := by push_cast; ring

/-- Duality turns the estimate for the quadratic form into one for the transform on an arc. -/
private theorem arc_bound {ι : Type*} {S : Finset ι} {x : ι → ℂ} {w : ι → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1) {R c ℓ B : ℝ} (hB : 0 ≤ B)
    (H : ∀ g, Nice g c (c + ℓ) → ‖quad S x w R g g‖ ≤ B * nsq g) :
    ∫⁻ t in Set.Icc c (c + ℓ), ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) (circ R t)‖ ^ 2) ≤
      ENNReal.ofReal B := by
  classical
  let Z (t : ℝ) : ℂ := hat S x (fun i ↦ (w i : ℂ)) (circ R t)
  have hZ : Continuous Z := (continuous_hat S x _).comp (continuous_circ R)
  have hZb (t : ℝ) : ‖Z t‖ ≤ ∑ i ∈ S, ‖(w i : ℂ)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_wv, mul_one]
  let G : ℝ → ℂ := (Set.Icc c (c + ℓ)).indicator fun t ↦ (starRingEnd ℂ) (Z t)
  have hG : Nice G c (c + ℓ) := by
    refine ⟨(Complex.continuous_conj.comp hZ).measurable.indicator measurableSet_Icc,
      ⟨∑ i ∈ S, ‖(w i : ℂ)‖, fun t ↦ ?_⟩, fun t ht ↦ Set.mem_of_indicator_ne_zero ht⟩
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [RCLike.norm_conj]
    exact hZb t
  have e1 : ∑ i ∈ S, (w i : ℂ) * osc R G (x i) = (nsq G : ℂ) := by
    unfold osc nsq
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ ↦ (osc_integrable hG (x i)).const_mul _,
      ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only
    have : ∑ i ∈ S, (w i : ℂ) * (G t * wv (x i) (circ R t)) = G t * Z t := by
      simp only [Z, hat, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this]
    by_cases ht : t ∈ Set.Icc c (c + ℓ)
    · simp only [G, Set.indicator_of_mem ht]
      rw [Complex.conj_mul', RCLike.norm_conj]
      push_cast
      rfl
    · simp [G, Set.indicator_of_notMem ht]
  have e2 : ‖quad S x w R G G‖ = ∑ i ∈ S, w i * ‖osc R G (x i)‖ ^ 2 := by
    have : quad S x w R G G = ((∑ i ∈ S, w i * ‖osc R G (x i)‖ ^ 2 : ℝ) : ℂ) := by
      unfold quad
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.mul_conj']
    rw [this, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have e3 : nsq G ≤ ∑ i ∈ S, w i * ‖osc R G (x i)‖ := by
    have h1 : ‖(nsq G : ℂ)‖ = nsq G := by
      rw [Complex.norm_real, Real.norm_of_nonneg (nsq_nonneg G)]
    rw [← h1, ← e1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi)]
  have e4 : (∑ i ∈ S, w i * ‖osc R G (x i)‖) ^ 2 ≤
      (∑ i ∈ S, w i) * ∑ i ∈ S, w i * ‖osc R G (x i)‖ ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S hw
      (fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)) fun i _ ↦ le_of_eq (by ring)
  have h0 := nsq_nonneg G
  have e5 : nsq G ^ 2 ≤ B * nsq G := by
    refine ((pow_le_pow_left₀ h0 e3 2).trans e4).trans ?_
    rw [hw1, one_mul, ← e2]
    exact H G hG
  have e6 : nsq G ≤ B := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      exact hB
    · rw [sq] at e5
      exact le_of_mul_le_mul_right e5 h
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal e6)
  unfold nsq
  rw [ofReal_integral_eq_lintegral_ofReal hG.integrable_sq
    (Filter.Eventually.of_forall fun _ ↦ by positivity), ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ Set.Icc c (c + ℓ)
  · simp only [G, Set.indicator_of_mem ht, RCLike.norm_conj, Z]
  · simp [G, Set.indicator_of_notMem ht]

private theorem norm_hat_le {S : Finset ℕ} {x : ℕ → ℂ} {w : ℕ → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hw1 : ∑ i ∈ S, w i = 1) (ξ : ℂ) : ‖hat S x (fun i ↦ (w i : ℂ)) ξ‖ ≤ 1 := by
  rw [← hw1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_wv, mul_one, Complex.norm_real, Real.norm_of_nonneg (hw i hi)]

private theorem circle_trivial {S : Finset ℕ} {x : ℕ → ℂ} {w : ℕ → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hw1 : ∑ i ∈ S, w i = 1) (r : ℝ) : ∫⁻ t in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) (circ r t)‖ ^ 2) ≤ ENNReal.ofReal 8 := by
  calc
    _ ≤ ∫⁻ _t in Set.Ioo (-Real.pi) Real.pi, 1 := by
      refine lintegral_mono fun t ↦ ?_
      rw [ENNReal.ofReal_le_one]
      exact pow_le_one₀ (norm_nonneg _) (norm_hat_le hw hw1 _)
    _ ≤ _ := by
      rw [setLIntegral_one, Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_le_four])

private theorem lintegral_circle_le (f : ℝ → ℝ≥0∞) {B : ℝ≥0∞}
    (H : ∀ c, ∫⁻ t in Set.Icc c (c + 1 / 8), f t ≤ B) :
    ∫⁻ t in Set.Ioo (-Real.pi) Real.pi, f t ≤ 64 * B := by
  let T (i : Fin 64) : Set ℝ := Set.Icc (-Real.pi + i / 8) (-Real.pi + i / 8 + 1 / 8)
  have hsub : Set.Ioo (-Real.pi) Real.pi ⊆ ⋃ i, T i := by
    intro t ht
    have h0 : 0 ≤ (t + Real.pi) * 8 := by linarith [ht.1]
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((t + Real.pi) * 8)
    have h3 : ⌊(t + Real.pi) * 8⌋₊ < 64 := by
      rw [Nat.floor_lt h0]
      push_cast
      linarith [ht.2, Real.pi_le_four]
    refine Set.mem_iUnion.mpr ⟨⟨_, h3⟩, ?_, ?_⟩
    · change -Real.pi + (⌊(t + Real.pi) * 8⌋₊ : ℝ) / 8 ≤ t
      linarith
    · change t ≤ -Real.pi + (⌊(t + Real.pi) * 8⌋₊ : ℝ) / 8 + 1 / 8
      linarith
  calc
    _ ≤ ∫⁻ t in ⋃ i, T i, f t := lintegral_mono_set hsub
    _ ≤ ∑' i, ∫⁻ t in T i, f t := lintegral_iUnion_le _ _
    _ ≤ ∑ _i : Fin 64, B := by
      rw [tsum_fintype]
      exact Finset.sum_le_sum fun i _ ↦ H _
    _ = 64 * B := by simp

private noncomputable def rate (α : ℝ) : ℝ := √(1 / 2) ^ α

private theorem rate_pos (α : ℝ) : 0 < rate α := by
  unfold rate
  positivity

private theorem rate_le {α : ℝ} (hα : 0 ≤ α) : rate α ≤ 1 :=
  Real.rpow_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by norm_num)) hα

private theorem sqrt_rpow_neg {R : ℝ} (hR : 0 < R) (α : ℝ) : √(R ^ (-α)) = √(R⁻¹) ^ α := by
  rw [Real.rpow_neg hR.le, ← Real.inv_rpow hR.le, Real.sqrt_eq_rpow, ← Real.rpow_mul
    (inv_nonneg.mpr hR.le), mul_comm, Real.rpow_mul (inv_nonneg.mpr hR.le), ← Real.sqrt_eq_rpow]

private theorem sqrt_rpow_le {R α : ℝ} (hα : 0 ≤ α) {j : ℕ} (hj : 2 ^ j ≤ R) :
    √(R ^ (-α)) ≤ rate α ^ j := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hj
  have h1 : √(R⁻¹) ≤ √(1 / 2) ^ j := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num), one_div, inv_pow]
    exact inv_anti₀ (by positivity) hj
  rw [sqrt_rpow_neg hR]
  refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 hα).trans (le_of_eq ?_)
  unfold rate
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
    ← Real.rpow_mul (Real.sqrt_nonneg _), mul_comm]

/-- For `R ∈ [2^j, 2^(j+1)]` with `δ * R ≤ 1`, the circular integral of `‖hat ...‖ ^ 2` is
bounded by `C * (j + 1) ^ 2 * rate α ^ j`. -/
private theorem circle_bound {K α M : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α) (hM : 1 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ (S : Finset ℕ) (x : ℕ → ℂ) (w : ℕ → ℝ) (δ : ℝ), Spread S x w K α δ M →
      ∑ i ∈ S, w i = 1 → ∀ (j : ℕ) (R : ℝ), 2 ^ j ≤ R → R ≤ 2 ^ (j + 1) → δ * R ≤ 1 →
        ∫⁻ t in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) (circ R t)‖ ^ 2) ≤
            ENNReal.ofReal (C * (j + 1) ^ 2 * rate α ^ j) := by
  have hq := rate_pos α
  have hq1 := rate_le hα
  have hfar : 0 ≤ farC K α M := by
    unfold farC
    positivity
  have hnear : 0 ≤ nearC K α M := by
    unfold nearC
    positivity
  let C₀ := farC K α M + nearC K α M * 2 ^ α
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨192 * C₀ + 8 / rate α ^ 6, by positivity, fun S x w δ h hw1 j R hj hj' hRδ ↦ ?_⟩
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hj
  have hj1 : (1 : ℝ) ≤ (j + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  rcases lt_or_ge j 6 with hj6 | hj6
  · calc
      _ ≤ ENNReal.ofReal 8 := circle_trivial h.nonneg hw1 _
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : rate α ^ 6 ≤ rate α ^ j := pow_le_pow_of_le_one hq.le hq1 hj6.le
        have h2 : 8 ≤ 8 / rate α ^ 6 * rate α ^ j := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          gcongr
        calc
          (8 : ℝ) ≤ 8 / rate α ^ 6 * rate α ^ j := h2
          _ ≤ 8 / rate α ^ 6 * (j + 1) ^ 2 * rate α ^ j := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hj1
          _ ≤ _ := by
            gcongr
            linarith [mul_nonneg (show (0 : ℝ) ≤ 192 by norm_num) hC₀]
  · obtain ⟨m, hm⟩ : ∃ m, j / 2 = m + 3 := ⟨j / 2 - 3, by omega⟩
    let θ : ℝ := (1 / 2) ^ (m + 3)
    have hθ : 0 < θ := by positivity
    have hθ2 : θ ^ 2 * 2 ^ (2 * (m + 3)) = 1 := by
      simp only [θ]
      rw [← pow_mul, mul_comm (m + 3) 2, ← mul_pow]
      norm_num
    have r1 : (2 : ℝ) ^ (2 * (m + 3)) ≤ R :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans hj
    have r2 : R ≤ 4 * 2 ^ (2 * (m + 3)) := by
      refine hj'.trans ((pow_le_pow_right₀ (by norm_num)
        (show j + 1 ≤ 2 * (m + 3) + 2 by omega)).trans (le_of_eq ?_))
      ring
    have hRθ : 1 ≤ R * θ ^ 2 := by nlinarith [sq_nonneg θ]
    have hRθ' : R * θ ^ 2 ≤ 4 := by nlinarith [sq_nonneg θ]
    have hℓ : 2 ^ m * θ = 1 / 8 := by
      simp only [θ]
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    have hr : θ ^ α ≤ 2 ^ α * √(R ^ (-α)) := by
      rw [sqrt_rpow_neg hR, ← Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]
      refine Real.rpow_le_rpow hθ.le ?_ hα
      have : θ / 2 ≤ √(R⁻¹) := by
        rw [Real.le_sqrt' (by positivity), ← one_div, le_div_iff₀ hR]
        linarith
      linarith
    let D := C₀ * √(R ^ (-α))
    have hD : 0 ≤ D := by positivity
    have hD1 : nearC K α M * θ ^ α ≤ D := by
      calc
        _ ≤ nearC K α M * (2 ^ α * √(R ^ (-α))) := by gcongr
        _ ≤ D := by
          simp only [D, C₀]
          rw [add_mul, ← mul_assoc]
          exact le_add_of_nonneg_left (by positivity)
    have hD2 : farC K α M * √(R ^ (-α)) ≤ D := by
      simp only [D, C₀]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    have key (c : ℝ) := arc_bound (x := x) h.nonneg hw1 (R := R) (c := c) (ℓ := 1 / 8)
      (B := (m + 1) * (3 * m + 1) * D) (by positivity) fun g hg ↦
        quad_self h hθ hRδ hRθ hR hD1 hD2 hD m (by rw [hℓ]; norm_num) c g (by rwa [hℓ])
    refine (lintegral_circle_le _ key).trans ?_
    rw [show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmj : (m : ℝ) ≤ j := by exact_mod_cast (by omega : m ≤ j)
    have hs := sqrt_rpow_le hα hj
    calc
      _ ≤ 64 * ((j + 1) * (3 * j + 3) * (C₀ * rate α ^ j)) := by
        simp only [D]
        gcongr
        norm_num
      _ = 192 * C₀ * (j + 1) ^ 2 * rate α ^ j := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)

private theorem norm_circ {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖circ r t‖ = r := by
  unfold circ
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- A radial weight against a function with bounded circular averages. -/
private theorem annulus_le {V h : ℂ → ℝ≥0∞} (hV : Measurable V) (hh : Measurable h)
    (hr : ∀ ξ, V ξ = V (‖ξ‖ : ℂ)) {T : Set ℝ} (hT : MeasurableSet T) {Λ s : ℝ≥0∞} (hΛ : Λ ≠ 0)
    (hΛ' : Λ ≠ ⊤)
    (hS : ∀ r ∈ T, 0 < r → ∫⁻ t in Set.Ioo (-Real.pi) Real.pi, h (circ r t) ≤ s) :
    ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ T}, V ξ * h ξ ≤
      Λ * (∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ T}, V ξ ^ 2) + s / Λ * ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ T}, h ξ := by
  have hU : MeasurableSet {ξ : ℂ | ‖ξ‖ ∈ T} := measurable_norm hT
  let P : ℂ → ℝ≥0∞ := {ξ : ℂ | ‖ξ‖ ∈ T}.indicator fun ξ ↦ V ξ * h ξ
  let Q : ℂ → ℝ≥0∞ := {ξ : ℂ | ‖ξ‖ ∈ T}.indicator fun ξ ↦ Λ * V ξ ^ 2 + s / Λ * h ξ
  have hP : Measurable P := (hV.mul hh).indicator hU
  have hV2 : Measurable fun ξ ↦ Λ * V ξ ^ 2 := (hV.pow_const 2).const_mul Λ
  have hQ : Measurable Q := (hV2.add (hh.const_mul _)).indicator hU
  have e1 : ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ T}, V ξ * h ξ = ∫⁻ ξ, P ξ := (lintegral_indicator hU _).symm
  have e2 : Λ * (∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ T}, V ξ ^ 2) + s / Λ * ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ T}, h ξ =
      ∫⁻ ξ, Q ξ := by
    have e3 : Λ * ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ T}, V ξ ^ 2 =
        ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ T}, Λ * V ξ ^ 2 := (lintegral_const_mul _ (hV.pow_const 2)).symm
    have e4 : s / Λ * ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ T}, h ξ =
        ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ T}, s / Λ * h ξ := (lintegral_const_mul _ hh).symm
    rw [e3, e4]
    exact (lintegral_add_left hV2 _).symm.trans (lintegral_indicator hU _).symm
  rw [e1, e2, ← lintegral_polar hP, ← lintegral_polar hQ]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr0 ↦ ?_
  have hr0' : 0 < r := hr0
  gcongr ENNReal.ofReal r * ?_
  by_cases hrT : r ∈ T
  · have hm (t : ℝ) : circ r t ∈ {ξ : ℂ | ‖ξ‖ ∈ T} := by
      change ‖circ r t‖ ∈ T
      rwa [norm_circ hr0'.le]
    have hv (t : ℝ) : V (circ r t) = V (r : ℂ) := by rw [hr, norm_circ hr0'.le]
    have hhc : Measurable fun t ↦ h (circ r t) := hh.comp (continuous_circ r).measurable
    simp only [P, Q, Set.indicator_of_mem (hm _), hv]
    rw [lintegral_const_mul _ hhc, lintegral_add_left measurable_const, lintegral_const_mul _ hhc,
      setLIntegral_const]
    rcases le_total (V (r : ℂ)) (s / Λ) with hc | hc
    · exact le_add_of_nonneg_of_le zero_le (by gcongr)
    · refine le_add_of_le_of_nonneg ?_ zero_le
      rw [ENNReal.div_le_iff hΛ hΛ'] at hc
      have hvol : 1 ≤ volume (Set.Ioo (-Real.pi) Real.pi) := by
        rw [Real.volume_Ioo, ENNReal.one_le_ofReal]
        linarith [Real.two_le_pi]
      calc
        _ ≤ V (r : ℂ) * (V (r : ℂ) * Λ) := by
          gcongr
          exact (hS r hrT hr0').trans hc
        _ = Λ * V (r : ℂ) ^ 2 := by ring
        _ ≤ _ := le_mul_of_one_le_right zero_le hvol
  · have hm (t : ℝ) : circ r t ∉ {ξ : ℂ | ‖ξ‖ ∈ T} := by
      change ‖circ r t‖ ∉ T
      rwa [norm_circ hr0'.le]
    simp only [P, Q, Set.indicator_of_notMem (hm _), lintegral_zero, le_refl]

/-- The mass of the transform on a disc of frequencies. -/
private theorem disc_mass {S : Finset ℕ} {x : ℕ → ℂ} {w : ℕ → ℝ} {K α δ M : ℝ}
    (h : Spread S x w K α δ M) (hw1 : ∑ i ∈ S, w i = 1) {r : ℝ} (hr : 0 < r)
    (hδ : δ * (8 * r) ≤ 1) :
    ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ≤ r}, ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) ξ‖ ^ 2) ≤
      ENNReal.ofReal (4096 * K * r ^ 2 * √(r ^ (-α)) ^ 2) := by
  have hK := h.pos
  have hα := h.exponent
  let a : ℝ := 1 / (16 * r)
  have ha : 0 < a := by positivity
  have h2a : 2 * a = 1 / (8 * r) := by
    simp only [a]
    field_simp
    norm_num
  have hδ' : δ ≤ 2 * a := by
    rw [h2a]
    exact (le_div_iff₀ (by positivity)).mpr hδ
  have hsq : √(r ^ (-α)) ^ 2 = (1 / r) ^ α := by
    rw [Real.sq_sqrt (by positivity), Real.rpow_neg hr.le, ← Real.inv_rpow hr.le, one_div]
  refine (hat_box S x w _ (A := K * (2 * a) ^ α) (fun i hi ↦ ?_) ha ha (by positivity)
    (fun y ↦ ?_) (isClosed_le continuous_norm continuous_const).measurableSet
    fun ξ hξ ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [Complex.norm_real, Real.norm_of_nonneg (h.nonneg i hi)]
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ ↦
      h.nonneg i (Finset.mem_filter.mp hi).1) (h.growth y (2 * a) hδ')
    intro i hi
    obtain ⟨hi, h1, h2⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    rw [norm_sub_rev]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im]
    linarith
  · have hξ' : ‖ξ‖ ≤ r := hξ
    have h1 := (Complex.abs_re_le_norm ξ).trans hξ'
    have h2 := (Complex.abs_im_le_norm ξ).trans hξ'
    calc
      _ ≤ 2 * Real.pi * (a * r + a * r) := by gcongr
      _ = Real.pi / 4 := by
        simp only [a]
        field_simp
        norm_num
      _ ≤ 1 := by linarith [Real.pi_le_four]
  · rw [hw1, hsq, h2a]
    calc
      _ = 4096 * K * r ^ 2 * (1 / (8 * r)) ^ α := by
        simp only [a]
        field_simp
        ring
      _ ≤ _ := by
        gcongr
        linarith

/-- A smooth radial function equal to one over a compact null set of radii, with small square
mass. -/
private theorem exists_test {D : Set ℝ} (hD : IsCompact D) (h0 : volume D = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ u : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧
      (∀ z, ‖z‖ ∈ D → u z = 1) ∧ (∀ z z', ‖z‖ = ‖z'‖ → u z = u z') ∧
      ∫⁻ z, ENNReal.ofReal (u z ^ 2) ≤ ENNReal.ofReal ε := by
  let D' : Set ℝ := (fun r : ℝ ↦ r ^ 2) '' D
  have hD' : IsCompact D' := hD.image (by fun_prop)
  have h0' : volume D' = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (by fun_prop) h0
  obtain ⟨V, hDV, hVo, hV⟩ := D'.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal (ε / 8))
    (by rw [h0']; exact ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨B, hB⟩ := hD'.isBounded.subset_ball 0
  obtain ⟨f, hf, hf1, hfs, hfo⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (hVo.inter Metric.isOpen_ball) hD'.isClosed (Set.subset_inter hDV hB)
  have hf01 (t : ℝ) : 0 ≤ f t ∧ f t ≤ 1 := hf1 (Set.mem_range_self t)
  have hfV (t : ℝ) (ht : f t ≠ 0) : t ∈ V ∧ |t| < B := by
    have : t ∈ Function.support f := ht
    rw [hfs] at this
    exact ⟨this.1, by simpa using this.2⟩
  refine ⟨fun z ↦ f (‖z‖ ^ 2), hf.comp (contDiff_norm_sq ℝ), ?_, fun z hz ↦
    (hfo _).mp ⟨_, hz, rfl⟩, fun z z' h ↦ by simp only [h], ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (B + 1)) fun z hz ↦ ?_
    by_contra h
    have h1 := (hfV _ h).2
    rw [abs_of_nonneg (by positivity)] at h1
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
  · have hfc : Continuous f := hf.continuous
    have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal (f (‖z‖ ^ 2) ^ 2) := by fun_prop
    rw [← lintegral_polar hm]
    let g : ℝ → ℝ≥0∞ := V.indicator fun _ ↦ 1
    have sub : (fun r : ℝ ↦ r ^ 2) '' Set.Ioi 0 ⊆ Set.univ := Set.subset_univ _
    have inj : Set.InjOn (fun r : ℝ ↦ r ^ 2) (Set.Ioi 0) := fun a ha b hb h ↦
      (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp h
    have cv := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun r : ℝ ↦ r ^ 2)
      (f' := fun r ↦ 2 * r) measurableSet_Ioi
      (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt) inj g
    have hgV : ∫⁻ t, g t = volume V := by
      simp only [g]
      rw [lintegral_indicator hVo.measurableSet, setLIntegral_one]
    calc
      _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), 8 * (ENNReal.ofReal |2 * r| * g (r ^ 2)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
        have hr0 : 0 < r := hr
        have hc (ω : ℝ) : ENNReal.ofReal (f (‖circ r ω‖ ^ 2) ^ 2) ≤ g (r ^ 2) := by
          rw [norm_circ hr0.le]
          by_cases h : f (r ^ 2) = 0
          · simp [h]
          · simp only [g, Set.indicator_of_mem (hfV _ h).1]
            rw [ENNReal.ofReal_le_one]
            exact pow_le_one₀ (hf01 _).1 (hf01 _).2
        calc
          _ ≤ ENNReal.ofReal r * ∫⁻ _ω in Set.Ioo (-Real.pi) Real.pi, g (r ^ 2) := by
            gcongr
            exact hc _
          _ ≤ ENNReal.ofReal |2 * r| * (g (r ^ 2) * 8) := by
            rw [setLIntegral_const, Real.volume_Ioo]
            gcongr
            · rw [abs_of_pos (by positivity)]
              linarith
            · rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp]
              exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_le_four])
          _ = _ := by ring
      _ = 8 * ∫⁻ t in (fun r : ℝ ↦ r ^ 2) '' Set.Ioi 0, g t := by
        rw [cv, lintegral_const_mul' _ _ (by simp)]
      _ ≤ 8 * ENNReal.ofReal (ε / 8) := by
        gcongr
        exact ((lintegral_mono_set sub).trans (by simp [hgV])).trans hV.le
      _ = ENNReal.ofReal ε := by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

private theorem wv_comm (y ξ : ℂ) : wv y ξ = wv ξ y := by
  unfold wv
  congr 3
  ring

/-- Fourier inversion for a pair correlation. -/
private theorem one_le_pairing {S : Finset ℕ} {x : ℕ → ℂ} {w : ℕ → ℝ}
    (hw1 : ∑ i ∈ S, w i = 1) (F : SchwartzMap ℂ ℂ) (hF : ∀ i j, F (x i - x j) = 1) :
    1 ≤ ∫⁻ ξ, ENNReal.ofReal ‖FourierTransform.fourier F ξ‖ *
      ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) ξ‖ ^ 2) := by
  let F' : SchwartzMap ℂ ℂ := FourierTransform.fourier F
  have inv (z : ℂ) : F z = ∫ v, wv z v * F' v := by
    have h1 : FourierTransformInv.fourierInv (F' : ℂ → ℂ) z = F z := by
      simp only [F']
      rw [SchwartzMap.fourier_coe]
      refine congrFun (F.continuous.fourierInv_fourier_eq F.integrable ?_) z
      rw [← SchwartzMap.fourier_coe]
      exact SchwartzMap.integrable _
    rw [← h1, fourierInv_eq_wv]
    simp only [wv_comm z]
  have int (z : ℂ) : Integrable fun v ↦ wv z v * F' v :=
    F'.integrable.bdd_mul (c := 1) (continuous_wv z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ (norm_wv z v).le)
  have key : (1 : ℂ) = ∫ v, F' v * (‖hat S x (fun i ↦ (w i : ℂ)) v‖ ^ 2 : ℝ) := by
    have e1 : (1 : ℂ) = ∑ i ∈ S, ∑ j ∈ S, ((w i : ℂ) * (w j : ℂ)) * F (x i - x j) := by
      simp only [hF, mul_one]
      rw [← Finset.sum_mul_sum]
      exact_mod_cast (by rw [hw1, one_mul] : (1 : ℝ) = (∑ i ∈ S, w i) * ∑ j ∈ S, w j)
    rw [e1]
    simp only [inv, ← integral_const_mul]
    have e2 (i : ℕ) : ∑ j ∈ S, ∫ v, (w i : ℂ) * (w j : ℂ) * (wv (x i - x j) v * F' v) =
        ∫ v, ∑ j ∈ S, (w i : ℂ) * (w j : ℂ) * (wv (x i - x j) v * F' v) :=
      (integral_finsetSum _ fun j _ ↦ (int _).const_mul _).symm
    simp only [e2]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (int _).const_mul _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only
    push_cast
    rw [← Complex.mul_conj']
    unfold hat
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, wv_comm (x i - x j), ← wv_sub_right, wv_comm (x i),
      wv_comm (x j)]
    ring
  have h1 : ENNReal.ofReal ‖(1 : ℂ)‖ = 1 := by simp
  rw [← h1, key, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun ξ ↦ ?_
  rw [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private theorem fourier_radial (F : SchwartzMap ℂ ℂ) (hF : ∀ z z', ‖z‖ = ‖z'‖ → F z = F z')
    (ξ : ℂ) : FourierTransform.fourier F ξ = FourierTransform.fourier F (‖ξ‖ : ℂ) := by
  let A : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp ξ.arg)
  have hA : A (‖ξ‖ : ℂ) = ξ := by
    simp only [A]
    rw [rotation_apply, Circle.coe_exp, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have hFA : (F : ℂ → ℂ) ∘ A = F := by
    ext z
    exact hF _ _ (A.norm_map z)
  have h := Real.fourier_comp_linearIsometry A (F : ℂ → ℂ) (‖ξ‖ : ℂ)
  rw [hFA, hA] at h
  rw [SchwartzMap.fourier_coe]
  exact h.symm

private theorem lintegral_fourier_sq (F : SchwartzMap ℂ ℂ) :
    ∫⁻ ξ, ENNReal.ofReal ‖FourierTransform.fourier F ξ‖ ^ 2 =
      ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) := by
  have hsq (H : SchwartzMap ℂ ℂ) : ENNReal.ofReal (∫ ξ, ‖H ξ‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (‖H ξ‖ ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm H.continuous.aestronglyMeasurable).mp (H.memLp 2))
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
  rw [← hsq F, ← SchwartzMap.integral_norm_sq_fourier, hsq]
  exact lintegral_congr fun ξ ↦ (ENNReal.ofReal_pow (norm_nonneg _) 2).symm

/-- The high-frequency part of a Schwartz function is small. -/
private theorem tail_le (F : SchwartzMap ℂ ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ Set.Ici ((2 : ℝ) ^ J)}, ENNReal.ofReal ‖F ξ‖ ≤
      ENNReal.ofReal ε := by
  have hi := F.integrable_pow_mul volume 1
  let A : ℝ := ∫ ξ, ‖ξ‖ ^ 1 * ‖F ξ‖
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (A / ε) (one_lt_two (α := ℝ))
  refine ⟨J, ?_⟩
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  have hU : MeasurableSet {ξ : ℂ | ‖ξ‖ ∈ Set.Ici ((2 : ℝ) ^ J)} :=
    measurable_norm measurableSet_Ici
  calc
    _ ≤ ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ Set.Ici ((2 : ℝ) ^ J)},
        ENNReal.ofReal ((2 ^ J)⁻¹ * (‖ξ‖ ^ 1 * ‖F ξ‖)) := by
      refine setLIntegral_mono' hU fun ξ hξ ↦ ENNReal.ofReal_le_ofReal ?_
      have hξ' : 2 ^ J ≤ ‖ξ‖ := hξ
      rw [pow_one, ← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rw [inv_mul_eq_div, one_le_div hp]
      exact hξ'
    _ ≤ ∫⁻ ξ, ENNReal.ofReal ((2 ^ J)⁻¹ * (‖ξ‖ ^ 1 * ‖F ξ‖)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((2 ^ J)⁻¹ * A) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
        (Filter.Eventually.of_forall fun _ ↦ by positivity), integral_const_mul]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_mul_le_iff₀ hp]
      rw [div_lt_iff₀ hε] at hJ
      exact hJ.le

private noncomputable def dyad (K α C : ℝ) (j : ℕ) : ℝ :=
  (C * (j + 1) ^ 2 * rate α ^ j) * (4096 * K * (2 ^ (j + 1)) ^ 2 * (rate α ^ (j + 1)) ^ 2)

private theorem rate_cube_lt {α : ℝ} (hα : 4 / 3 < α) : rate α ^ 3 < 1 / 4 := by
  have h1 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h2 : √(1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have h4 : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have e : √(1 / 2 : ℝ) ^ ((4 : ℕ) : ℝ) = 1 / 4 := by
    rw [Real.rpow_natCast, show √(1 / 2 : ℝ) ^ 4 = (√(1 / 2 : ℝ) ^ 2) ^ 2 by ring, h4]
    norm_num
  have e' : rate α ^ 3 = √(1 / 2 : ℝ) ^ (α * ((3 : ℕ) : ℝ)) := by
    unfold rate
    rw [Real.rpow_mul h1.le, Real.rpow_natCast]
  rw [← e, e']
  refine Real.rpow_lt_rpow_of_exponent_gt h1 h2 ?_
  push_cast
  linarith

private theorem dyad_eq (K α C : ℝ) (j : ℕ) : dyad K α C j =
    4096 * K * C / rate α * (((j + 1 : ℕ) : ℝ) ^ 2 * (4 * rate α ^ 3) ^ (j + 1)) := by
  have hq := (rate_pos α).ne'
  have e4 : ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 ^ (j + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have e5 : (4 * rate α ^ 3) ^ (j + 1) = 4 ^ (j + 1) * (rate α ^ j * rate α) ^ 3 := by
    rw [mul_pow, ← pow_mul, mul_comm 3, pow_mul, pow_succ (rate α)]
  unfold dyad
  rw [e4, e5, pow_succ (rate α), Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div, eq_div_iff hq]
  ring

/-- The dyadic contributions are summable exactly because the exponent exceeds four thirds. -/
private theorem dyad_summable {α : ℝ} (hα : 4 / 3 < α) (K C : ℝ) : Summable (dyad K α C) := by
  have hq := rate_pos α
  have hp : ‖4 * rate α ^ 3‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    linarith [rate_cube_lt hα]
  have h1 : Summable fun j : ℕ ↦ (j : ℝ) ^ 2 * (4 * rate α ^ 3) ^ j :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hp
  have h2 : Summable fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ 2 * (4 * rate α ^ 3) ^ (j + 1) :=
    h1.comp_injective (add_left_injective 1)
  rw [funext (dyad_eq K α C)]
  exact h2.mul_left _

/-- The low-frequency part of the pairing, one dyadic annulus at a time. -/
private theorem low_freq {S : Finset ℕ} {x : ℕ → ℂ} {w : ℕ → ℝ} {K α δ M C : ℝ}
    (h : Spread S x w K α δ M) (hw1 : ∑ i ∈ S, w i = 1) (hδ : 0 ≤ δ) (hC0 : 0 ≤ C)
    (hC : ∀ (j : ℕ) (R : ℝ), 2 ^ j ≤ R → R ≤ 2 ^ (j + 1) → δ * R ≤ 1 →
      ∫⁻ t in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) (circ R t)‖ ^ 2) ≤
          ENNReal.ofReal (C * (j + 1) ^ 2 * rate α ^ j))
    {V : ℂ → ℝ≥0∞} (hV : Measurable V) (hr : ∀ ξ, V ξ = V (‖ξ‖ : ℂ)) {Λ : ℝ} (hΛ : 0 < Λ)
    (J : ℕ) : δ * (8 * 2 ^ J) ≤ 1 →
    ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ Set.Iio ((2 : ℝ) ^ J)},
        V ξ * ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) ξ‖ ^ 2) ≤
      ENNReal.ofReal Λ * (∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ Set.Iio ((2 : ℝ) ^ J)}, V ξ ^ 2) +
        ENNReal.ofReal ((8 * (4096 * K) + ∑ j ∈ Finset.range J, dyad K α C j) / Λ) := by
  have hK := h.pos
  have hα := h.exponent
  have hq := rate_pos α
  have hhm : Measurable fun ξ ↦ ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) ξ‖ ^ 2) :=
    ((continuous_hat S x _).norm.pow 2).measurable.ennreal_ofReal
  have hΛ0 : ENNReal.ofReal Λ ≠ 0 := (ENNReal.ofReal_pos.mpr hΛ).ne'
  have hdiv {a b : ℝ} (ha : 0 ≤ a) : ENNReal.ofReal a / ENNReal.ofReal Λ * ENNReal.ofReal b =
      ENNReal.ofReal (a * b / Λ) := by
    rw [← ENNReal.ofReal_div_of_pos hΛ, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hd (j : ℕ) : 0 ≤ dyad K α C j := by
    unfold dyad
    positivity
  induction J with
  | zero =>
    intro hJ
    refine (annulus_le hV hhm hr measurableSet_Iio hΛ0 ENNReal.ofReal_ne_top
      (s := ENNReal.ofReal 8) fun r _ _ ↦ circle_trivial h.nonneg hw1 r).trans ?_
    gcongr
    have h1 := disc_mass h hw1 one_pos (by simpa using hJ)
    have h2 : ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ Set.Iio ((2 : ℝ) ^ 0)},
        ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) ξ‖ ^ 2) ≤ ENNReal.ofReal (4096 * K) := by
      refine (lintegral_mono_set fun ξ hξ ↦ ?_).trans (h1.trans (le_of_eq (by simp)))
      have : ‖ξ‖ < 2 ^ 0 := hξ
      rw [pow_zero] at this
      exact this.le
    refine (mul_le_mul_right h2 _).trans ?_
    rw [hdiv (by norm_num)]
    simp
  | succ J ih =>
    intro hJ
    have hJ' : δ * (8 * 2 ^ J) ≤ 1 := by
      refine le_trans ?_ hJ
      gcongr <;> norm_num
    have hU : {ξ : ℂ | ‖ξ‖ ∈ Set.Iio ((2 : ℝ) ^ (J + 1))} =
        {ξ : ℂ | ‖ξ‖ ∈ Set.Iio ((2 : ℝ) ^ J)} ∪
          {ξ : ℂ | ‖ξ‖ ∈ Set.Ico ((2 : ℝ) ^ J) (2 ^ (J + 1))} := by
      have h12 : (2 : ℝ) ^ J ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ico]
      constructor
      · intro hξ
        rcases lt_or_ge ‖ξ‖ (2 ^ J) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', hξ⟩
      · rintro (h' | h')
        · exact h'.trans_le h12
        · exact h'.2
    have hdis : Disjoint {ξ : ℂ | ‖ξ‖ ∈ Set.Iio ((2 : ℝ) ^ J)}
        {ξ : ℂ | ‖ξ‖ ∈ Set.Ico ((2 : ℝ) ^ J) (2 ^ (J + 1))} := by
      rw [Set.disjoint_left]
      intro ξ h1 h2
      exact absurd h2.1 (not_le.mpr h1)
    have hms : MeasurableSet {ξ : ℂ | ‖ξ‖ ∈ Set.Ico ((2 : ℝ) ^ J) (2 ^ (J + 1))} :=
      measurable_norm measurableSet_Ico
    have step := annulus_le hV hhm hr (T := Set.Ico ((2 : ℝ) ^ J) (2 ^ (J + 1)))
      measurableSet_Ico hΛ0 ENNReal.ofReal_ne_top
      (s := ENNReal.ofReal (C * (J + 1) ^ 2 * rate α ^ J)) fun r hrT hr0 ↦
        hC J r hrT.1 hrT.2.le (by
          refine le_trans ?_ hJ
          gcongr
          linarith [hrT.2])
    have mass : ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ Set.Ico ((2 : ℝ) ^ J) (2 ^ (J + 1))},
        ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) ξ‖ ^ 2) ≤
          ENNReal.ofReal (4096 * K * (2 ^ (J + 1)) ^ 2 * (rate α ^ (J + 1)) ^ 2) := by
      refine (lintegral_mono_set fun ξ hξ ↦ ?_).trans
        ((disc_mass h hw1 (r := 2 ^ (J + 1)) (by positivity) hJ).trans ?_)
      · have : ‖ξ‖ < 2 ^ (J + 1) := hξ.2
        exact this.le
      · refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        exact sqrt_rpow_le hα le_rfl
    have hsum : 0 ≤ ∑ j ∈ Finset.range J, dyad K α C j := Finset.sum_nonneg fun j _ ↦ hd j
    have last : ENNReal.ofReal (C * (J + 1) ^ 2 * rate α ^ J) / ENNReal.ofReal Λ *
        (∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ Set.Ico ((2 : ℝ) ^ J) (2 ^ (J + 1))},
          ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) ξ‖ ^ 2)) ≤
        ENNReal.ofReal (dyad K α C J / Λ) :=
      (mul_le_mul_right mass _).trans (le_of_eq (hdiv (by positivity)))
    have split : ENNReal.ofReal
        ((8 * (4096 * K) + ∑ j ∈ Finset.range (J + 1), dyad K α C j) / Λ) =
        ENNReal.ofReal ((8 * (4096 * K) + ∑ j ∈ Finset.range J, dyad K α C j) / Λ) +
          ENNReal.ofReal (dyad K α C J / Λ) := by
      rw [← ENNReal.ofReal_add (by positivity) (div_nonneg (hd J) hΛ.le), ← add_div,
        Finset.sum_range_succ, add_assoc]
    rw [hU, lintegral_union hms hdis, lintegral_union hms hdis, split, mul_add]
    refine (add_le_add (ih hJ') (step.trans (add_le_add le_rfl last))).trans (le_of_eq ?_)
    exact add_add_add_comm _ _ _ _

/-- The planar estimate for a compact subset of the complex plane. -/
private theorem volume_pos_of_dimH {E : Set ℂ} (hE : IsCompact E) {s : ℝ} (hs : 4 / 3 < s)
    (hd : ENNReal.ofReal s < dimH E) {D : Set ℝ} (hD : IsCompact D)
    (hED : ∀ z ∈ E, ∀ z' ∈ E, ‖z - z'‖ ∈ D) : 0 < volume D := by
  by_contra hvol
  have h0 : volume D = 0 := by simpa using hvol
  obtain ⟨K, hK, hKs⟩ := exists_spread hE (by linarith) hd
  obtain ⟨M₀, hM₀⟩ := hE.isBounded.exists_norm_le
  obtain ⟨C, hC, hCb⟩ := circle_bound hK.le (α := s) (by linarith) (le_max_right M₀ 1)
  have hdy (j : ℕ) : 0 ≤ dyad K s C j := by
    have := rate_pos s
    unfold dyad
    positivity
  have hsum := dyad_summable hs K C
  let T : ℝ := 8 * (4096 * K) + ∑' j, dyad K s C j
  have hT : 0 ≤ T := add_nonneg (by positivity) (tsum_nonneg hdy)
  let Λ : ℝ := 4 * T + 4
  have hΛ : 0 < Λ := by positivity
  obtain ⟨u, hu, huc, hu1, hur, hui⟩ := exists_test hD h0 (ε := 1 / (4 * Λ)) (by positivity)
  let F : SchwartzMap ℂ ℂ := (huc.comp_left (g := fun t : ℝ ↦ (t : ℂ)) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hu)
  have hF (z : ℂ) : F z = (u z : ℂ) := rfl
  let F' : SchwartzMap ℂ ℂ := FourierTransform.fourier F
  obtain ⟨J, hJ⟩ := tail_le F' (ε := 1 / 4) (by norm_num)
  obtain ⟨N, x, w, hx, hw, hw1, hg⟩ := hKs (J + 3)
  let S := Finset.range N
  have hδ : (1 / 2 : ℝ) ^ (J + 3) * (8 * 2 ^ J) = 1 := by
    rw [pow_add]
    have : (1 / 2 : ℝ) ^ J * 2 ^ J = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination this
  have hSp : Spread S x w K s ((1 / 2) ^ (J + 3)) (max M₀ 1) :=
    ⟨fun i _ ↦ hw i, fun i _ ↦ (hM₀ _ (hx i)).trans (le_max_left _ _), hg, le_max_right _ _,
      hK.le, by linarith⟩
  let V (ξ : ℂ) : ℝ≥0∞ := ENNReal.ofReal ‖F' ξ‖
  have hV : Measurable V := F'.continuous.norm.measurable.ennreal_ofReal
  have hVr (ξ : ℂ) : V ξ = V (‖ξ‖ : ℂ) := by
    simp only [V, F']
    rw [fourier_radial F fun z z' h ↦ by rw [hF, hF, hur z z' h]]
  have hpair := one_le_pairing hw1 F fun i j ↦ by
    rw [hF, hu1 _ (hED _ (hx i) _ (hx j)), Complex.ofReal_one]
  have hlow := low_freq hSp hw1 (by positivity) hC (hCb S x w _ hSp hw1) hV hVr hΛ J hδ.le
  have hV2 : ∫⁻ ξ, V ξ ^ 2 ≤ ENNReal.ofReal (1 / (4 * Λ)) := by
    refine (le_of_eq (lintegral_fourier_sq F)).trans (le_trans (le_of_eq ?_) hui)
    refine lintegral_congr fun z ↦ ?_
    rw [hF, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hA : MeasurableSet {ξ : ℂ | ‖ξ‖ ∈ Set.Iio ((2 : ℝ) ^ J)} :=
    measurable_norm measurableSet_Iio
  have hAc : {ξ : ℂ | ‖ξ‖ ∈ Set.Iio ((2 : ℝ) ^ J)}ᶜ = {ξ : ℂ | ‖ξ‖ ∈ Set.Ici ((2 : ℝ) ^ J)} := by
    ext ξ
    simp
  have hhigh : ∫⁻ ξ in {ξ : ℂ | ‖ξ‖ ∈ Set.Iio ((2 : ℝ) ^ J)}ᶜ,
      V ξ * ENNReal.ofReal (‖hat S x (fun i ↦ (w i : ℂ)) ξ‖ ^ 2) ≤ ENNReal.ofReal (1 / 4) := by
    rw [hAc]
    refine (lintegral_mono fun ξ ↦ ?_).trans hJ
    refine mul_le_of_le_one_right zero_le ?_
    rw [ENNReal.ofReal_le_one]
    exact pow_le_one₀ (norm_nonneg _) (norm_hat_le (fun i _ ↦ hw i) hw1 ξ)
  have hfin : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 4) := by
    refine hpair.trans ?_
    rw [← lintegral_add_compl _ hA]
    calc
      _ ≤ (ENNReal.ofReal Λ * ENNReal.ofReal (1 / (4 * Λ)) + ENNReal.ofReal (T / Λ)) +
          ENNReal.ofReal (1 / 4) := by
        refine add_le_add (hlow.trans (add_le_add ?_ ?_)) hhigh
        · gcongr
          exact (setLIntegral_le_lintegral _ _).trans hV2
        · refine ENNReal.ofReal_le_ofReal ?_
          exact div_le_div_of_nonneg_right
            (add_le_add le_rfl (hsum.sum_le_tsum _ fun j _ ↦ hdy j)) hΛ.le
      _ = ENNReal.ofReal (Λ * (1 / (4 * Λ)) + T / Λ + 1 / 4) := by
        rw [← ENNReal.ofReal_mul hΛ.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Λ * (1 / (4 * Λ)) = 1 / 4 := by field_simp
        have h2 : T / Λ ≤ 1 / 4 := by
          rw [div_le_iff₀ hΛ]
          simp only [Λ]
          linarith
        linarith
  rw [ENNReal.one_le_ofReal] at hfin
  norm_num at hfin

/-- **Wolff's planar distance set condition, as a proposition.** The proposition that every
compact set $E \subseteq \mathbb{R}^2$ with Hausdorff dimension greater than $4/3$ has a distance
set $\{|x - y| : x, y \in E\}$ of positive Lebesgue measure.

Source: GIOW, arXiv:1808.09346v1, introduction line 78, reporting Wolff (1999). -/
def wolff1999PlanarSufficiency : Prop :=
  FalconerDistanceSet.planarThresholdProperty ((4 : ℝ≥0∞) / 3)

/-- **Wolff's planar distance set theorem.** Every compact set $E \subseteq \mathbb{R}^2$ with
Hausdorff dimension greater than $4/3$ has a distance set $\{|x - y| : x, y \in E\}$ of positive
Lebesgue measure.

Source: GIOW, arXiv:1808.09346v1, line 78, reporting Wolff (1999). -/
public theorem wolff1999PlanarSufficiency_holds : wolff1999PlanarSufficiency := by
  intro E hE hdim
  obtain ⟨s, hs, hsd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
  have hs' : (4 : ℝ) / 3 < s := by
    have hr := (ENNReal.toReal_lt_toReal hs.ne_top ENNReal.coe_ne_top).2 hs
    simpa using hr
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  refine volume_pos_of_dimH (E := e '' E) (hE.image e.continuous) hs' ?_
    (FalconerDistanceSet.distanceSet_isCompact hE) ?_
  · rw [e.isometry.dimH_image, ENNReal.ofReal_coe_nnreal]
    exact hsd
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x, hx, y, hy, by rw [← dist_eq_norm, e.dist_map]⟩

end FalconerDistanceSetWanted
