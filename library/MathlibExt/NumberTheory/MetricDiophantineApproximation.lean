/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Pairing
public import MathlibExt.NumberTheory.LurothDiophantineApproximation
import Mathlib.NumberTheory.Transcendental.Liouville.Measure
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Metric Diophantine approximation

An interval cover of finite `s`-cost defines a finite singular measure: place the cost of each
interval at its center. Its density is zero at almost every point for Lebesgue measure. Near
such a point outside the cover, an inflated approximation interval yields an original interval
which still has positive length outside the cover. Nesting these intervals produces a point of
the original limsup missed by the cover.

For power-law rational approximation, Dirichlet’s theorem gives full measure for the inflated
intervals. Mass transference gives the lower dimension bound; summing the costs of the rational
intervals gives the matching upper bound. For an antitone approximation function, the lower
order controls the upper bound. For the reverse inequality take Dirichlet approximants at scales
where the lower order is approached: outside the null set of numbers with approximation exponent
above two, their denominators cannot be too small compared with these scales.
-/

namespace MetaMathlibExt

open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology

@[expose] public section

/-- **Well approximable numbers.** For a function $\psi : \mathbb{N} \to \mathbb{R}$, the set
$W(\psi)$ of $\psi$-well approximable numbers consists of the real numbers $x \in [0, 1)$ such
that for infinitely many natural numbers $q$ there is an integer $p$ with
$|x - p/q| < \psi(q)/q$.

The fractions $p/q$ need not be in lowest terms, unlike Mathlib's well approximable sets,
which use points of exact additive order $q$. The value $\psi(0)$ is irrelevant.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, equation (1). -/
public def wellApproximableSet (ψ : ℕ → ℝ) : Set ℝ :=
  {x | x ∈ Set.Ico 0 1 ∧ ∃ᶠ q : ℕ in atTop, ∃ p : ℤ, |x - p / q| < ψ q / q}

/-- **Well approximable numbers lie in $[0, 1)$.** For every function
$\psi : \mathbb{N} \to \mathbb{R}$, every point of the set $W(\psi)$ of $\psi$-well approximable
numbers lies in the interval $[0, 1)$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, equation (1). -/
public theorem wellApproximableSet_subset_Ico (ψ : ℕ → ℝ) :
    wellApproximableSet ψ ⊆ Set.Ico 0 1 :=
  fun _ hx => hx.1

/-- **Upper order at infinity.** For a function $\psi$ from the natural numbers to the reals, the
upper order at infinity of $\psi$ is the element
$$\bar\tau_\psi = \limsup_{q \to \infty} \max\left(0, \frac{-\log \psi(q)}{\log q}\right)$$
of $[0, \infty]$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, equation (11). -/
public noncomputable def upperOrderAtInfinity (ψ : ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun q : ℕ => ENNReal.ofReal (-Real.log (ψ q) / Real.log q)) atTop

end

private noncomputable def coverMass (b d : ℕ → ℝ) (s : ℝ) : Measure ℝ :=
  Measure.sum fun j => ENNReal.ofReal (d j ^ s) • Measure.dirac (b j)

private theorem coverMass_apply (b d : ℕ → ℝ) (s : ℝ) (B : Set ℝ) [DecidablePred (· ∈ B)] :
    coverMass b d s B = ∑' j, if b j ∈ B then ENNReal.ofReal (d j ^ s) else 0 := by
  simp [coverMass, Measure.sum_apply_of_countable, Set.indicator, apply_ite]

private theorem density_coverMass (b d : ℕ → ℝ) (s : ℝ)
    (hfin : (∑' j, ENNReal.ofReal (d j ^ s)) ≠ ∞) :
    ∀ᵐ y : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      coverMass b d s (closedBall y (3 * t)) < ENNReal.ofReal t := by
  classical
  let μ := coverMass b d s
  have : IsFiniteMeasure μ := ⟨by simpa [μ, coverMass_apply] using hfin.lt_top⟩
  have hsing : μ ⟂ₘ (volume : Measure ℝ) := by
    refine ⟨(range b)ᶜ, (countable_range b).measurableSet.compl, ?_, ?_⟩
    · simp [μ, coverMass_apply]
    · simpa using (countable_range b).measure_zero (volume : Measure ℝ)
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1
    ).ae_eventually_measure_zero_of_singular hsing] with y hy
  have ht : Tendsto (fun t : ℝ => 3 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ => 3 * t) (𝓝 0) (𝓝 (3 * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos (by norm_num) ht
  have hB := IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt (volume : Measure ℝ)
    (K := 1) (x := y) (fun _ : ℝ => y) (fun t => 3 * t) ht (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simpa [mem_closedBall] using (by positivity : 0 ≤ 3 * t))
  have hlim := (hy.comp hB).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 6))
  filter_upwards [hlim, self_mem_nhdsWithin] with t h (ht : 0 < t)
  change μ (closedBall y (3 * t)) / volume (closedBall y (3 * t)) < 1 / 6 at h
  rw [Real.volume_closedBall] at h
  have h' := (ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).mp h
  convert h' using 1
  rw [show 2 * (3 * t) = 6 * t by ring, ENNReal.ofReal_mul (by norm_num)]
  norm_num [← mul_assoc, ENNReal.inv_mul_cancel]

private theorem length_le_cost {s D r : ℝ} (hs : s < 1) (hr : 0 ≤ r) (h : r ≤ D) :
    2 * r ≤ (2 * D ^ (1 - s)) * r ^ s := by
  have hpow := Real.rpow_le_rpow hr h (by linarith : 0 ≤ 1 - s)
  have hid : r ^ (1 - s) * r ^ s = r := by
    rw [← Real.rpow_add' hr (by ring_nf; norm_num), sub_add_cancel, Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr s)]

private theorem volume_cover_inter_le (b d : ℕ → ℝ) (s : ℝ) (hs : s < 1)
    (hd : ∀ j, 0 ≤ d j) {V B : Set ℝ} {R : ℝ} (hR : 0 ≤ R)
    (htouch : ∀ j, (V ∩ closedBall (b j) (d j)).Nonempty → d j ≤ R ∧ b j ∈ B) :
    volume (V ∩ ⋃ j, closedBall (b j) (d j)) ≤
      ENNReal.ofReal (2 * R ^ (1 - s)) * coverMass b d s B := by
  classical
  rw [inter_iUnion, coverMass_apply, ← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun j => ?_)
  by_cases hj : (V ∩ closedBall (b j) (d j)).Nonempty
  · obtain ⟨hjr, hjB⟩ := htouch j hj
    rw [ite_eq_left hjB, ← ENNReal.ofReal_mul (by positivity)]
    exact (measure_mono inter_subset_right).trans (by
      rw [Real.volume_closedBall]; exact ENNReal.ofReal_le_ofReal (length_le_cost hs (hd j) hjr))
  · simp [not_nonempty_iff_eq_empty.mp hj]

private theorem uncovered_ball (b d : ℕ → ℝ) {s : ℝ} (hs : s < 1) (hd : ∀ j, 0 ≤ d j)
    {y a r : ℝ} (hr : 0 < r) (hm : coverMass b d s (closedBall y (3 * r ^ s)) <
      ENNReal.ofReal (r ^ s)) (hr1 : r ≤ 1) (ha : dist y a ≤ r ^ s)
    (hsmall : ∀ j, (ball a r ∩ closedBall (b j) (d j)).Nonempty → d j ≤ r) :
    volume (ball a r \ ⋃ j, closedBall (b j) (d j)) ≠ 0 := by
  have hrr := Real.self_le_rpow_of_le_one hr.le hr1 hs.le
  have hbound := volume_cover_inter_le b d s hs hd hr.le (B := closedBall y (3 * r ^ s)) (by
    intro j hj
    obtain ⟨x, hx, hx'⟩ := hj
    have hdj := hsmall j ⟨x, hx, hx'⟩
    refine ⟨hdj, ?_⟩
    rw [mem_closedBall] at hx' ⊢
    rw [mem_ball] at hx
    linarith [dist_triangle_left (b j) y x, dist_triangle_right x y a, dist_comm y a,
      dist_comm x (b j)])
  intro hz
  have h := measure_le_inter_add_sdiff volume (ball a r) (⋃ j, closedBall (b j) (d j))
  rw [hz, add_zero, Real.volume_ball] at h
  have hlt := (h.trans hbound).trans_lt (ENNReal.mul_lt_mul_right (by positivity)
    ENNReal.ofReal_ne_top hm)
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add hr, sub_add_cancel,
    Real.rpow_one] at hlt
  exact hlt.false

private theorem ae_eventually_avoid (b d : ℕ → ℝ) (s : ℝ)
    (hfin : (∑' j, ENNReal.ofReal (d j ^ s)) ≠ ∞) :
    ∀ᵐ y : ℝ, ∀ᶠ j : ℕ in atTop, y ∉ closedBall (b j) (3 * d j ^ s) := by
  have hsum : (∑' j, volume (closedBall (b j) (3 * d j ^ s))) ≠ ∞ := by
    simp_rw [Real.volume_closedBall, show ∀ t : ℝ, 2 * (3 * t) = 6 * t by intro t; ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have h := measure_limsup_atTop_eq_zero hsum
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with y hy
  simpa [mem_limsup_iff_frequently_mem, not_frequently] using hy

private theorem small_touching (b d : ℕ → ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hd : ∀ j, 0 ≤ d j) (hd1 : ∀ j, d j ≤ 1) {y : ℝ}
    (hy : ∀ j, y ∉ closedBall (b j) (d j))
    (havoid : ∀ᶠ j in atTop, y ∉ closedBall (b j) (3 * d j ^ s)) :
    ∃ ε > 0, ∀ a r : ℝ, r + r ^ s < ε → 0 ≤ r → dist y a ≤ r ^ s →
      ∀ j, (ball a r ∩ closedBall (b j) (d j)).Nonempty → d j ≤ r := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp havoid
  have hopen := isOpen_biInter_finset (s := Finset.range N)
    (fun j _ => (isClosed_closedBall (x := b j) (ε := d j)).isOpen_compl)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen y (by simpa using fun j (_ : j < N) => hy j)
  refine ⟨ε, hε, fun a r har hr ha j ⟨x, hx, hx'⟩ => ?_⟩
  have hxy : dist x y < ε := by
    rw [mem_ball] at hx
    linarith [dist_triangle_right x y a, dist_comm y a]
  by_cases hj : j < N
  · exact False.elim ((mem_iInter₂.mp (hsub hxy) j (Finset.mem_range.mpr hj)) hx')
  · by_contra! h
    apply hN j (by omega)
    rw [mem_closedBall] at hx' ⊢
    rw [mem_ball] at hx
    have hpow := Real.rpow_le_rpow hr h.le hs0.le
    have hdp := Real.self_le_rpow_of_le_one (hd j) (hd1 j) hs1.le
    linarith [dist_triangle y x (b j), dist_triangle_right x y a, dist_comm y a, dist_comm x y]

private theorem select_ball (b d c r : ℕ → ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hd : ∀ j, 0 ≤ d j) (hd1 : ∀ j, d j ≤ 1) (hr : Tendsto r atTop (𝓝 0))
    (hr0 : ∀ n, 0 ≤ r n) (hfin : (∑' j, ENNReal.ofReal (d j ^ s)) ≠ ∞)
    (hfull : ∀ᵐ y : ℝ, y ∈ Icc 0 1 → ∃ᶠ n in atTop, y ∈ closedBall (c n) (r n ^ s))
    (V : Set ℝ) (hV : IsOpen V) (hVsub : V ⊆ Icc 0 1)
    (hpos : volume (V \ ⋃ j, closedBall (b j) (d j)) ≠ 0) (N : ℕ) :
    ∃ n ≥ N, closedBall (c n) (r n) ⊆ V ∧
      volume (ball (c n) (r n) \ ⋃ j, closedBall (b j) (d j)) ≠ 0 := by
  have hc := (countable_range c).ae_notMem (volume : Measure ℝ)
  obtain ⟨y, ⟨hy, hyU⟩, hden, hav, hfreq, hnc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae ((density_coverMass b d s hfin).and
      ((ae_eventually_avoid b d s hfin).and (hfull.and hc))))
  obtain ⟨ε, hε, he⟩ := small_touching b d hs0 hs1 hd hd1
    (fun j hj => hyU (mem_iUnion.mpr ⟨j, hj⟩)) hav
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV y hy
  have hpow : Tendsto (fun n => r n ^ s) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hs0.ne'] using hr.rpow_const (Or.inr hs0.le)
  have hsum : Tendsto (fun n => r n + r n ^ s) atTop (𝓝 0) := by simpa using hr.add hpow
  have hevd := eventually_nhdsWithin_iff.mp hden
  obtain ⟨n, hn, hnN, h1, h2, h3, h4⟩ := (((hfreq (hVsub hy)).and_eventually
    ((eventually_ge_atTop N).and ((hr.eventually (gt_mem_nhds zero_lt_one)).and
    ((hsum.eventually (gt_mem_nhds hε)).and ((hsum.eventually (gt_mem_nhds hδ)).and
    (hpow.eventually hevd))))))).exists
  have hrn : 0 < r n := by
    refine (hr0 n).lt_of_ne' fun hz => hnc ⟨n, ?_⟩
    simpa [hz, Real.zero_rpow hs0.ne', eq_comm] using hn
  refine ⟨n, hnN, ?_, uncovered_ball b d hs1 hd hrn (h4 (Real.rpow_pos_of_pos hrn _)) h1.le hn
    (he _ _ h2 hrn.le hn)⟩
  intro z hz
  apply hδV
  change dist z y < δ
  exact (dist_triangle_right z y (c n)).trans_lt (add_le_add hz hn |>.trans_lt h3)

private theorem escape_cover (b d c r : ℕ → ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hd : ∀ j, 0 ≤ d j) (hd1 : ∀ j, d j ≤ 1) (hr : Tendsto r atTop (𝓝 0))
    (hr0 : ∀ n, 0 ≤ r n) (hI : ∀ n, closedBall (c n) (r n) ⊆ Icc 0 1)
    (hfin : (∑' j, ENNReal.ofReal (d j ^ s)) ≠ ∞)
    (hfull : ∀ᵐ y : ℝ, y ∈ Icc 0 1 → ∃ᶠ n in atTop, y ∈ closedBall (c n) (r n ^ s))
    (hpos : volume (Ioo (0 : ℝ) 1 \ ⋃ j, closedBall (b j) (d j)) ≠ 0) :
    ¬ limsup (fun n => closedBall (c n) (r n)) atTop ⊆ ⋃ j, closedBall (b j) (d j) := by
  let U := ⋃ j, closedBall (b j) (d j)
  let S := {n : ℕ // volume (ball (c n) (r n) \ U) ≠ 0}
  have pick := select_ball b d c r hs0 hs1 hd hd1 hr hr0 hfin hfull
  obtain ⟨n, _, _, hn⟩ := pick _ isOpen_Ioo Ioo_subset_Icc_self hpos 0
  have step (k : ℕ) (i : S) : ∃ j : S, k ≤ j.val ∧
      closedBall (c j) (r j) ⊆ ball (c i) (r i) \ closedBall (b k) (d k) := by
    let V := ball (c i) (r i) \ closedBall (b k) (d k)
    have heq : V \ U = ball (c i) (r i) \ U := by
      ext x
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, fun hk => h.2 (mem_iUnion.mpr ⟨k, hk⟩)⟩, h.2⟩
    obtain ⟨j, hj, hsub, hjpos⟩ := pick V (isOpen_ball.sdiff isClosed_closedBall)
      (sdiff_subset.trans (ball_subset_closedBall.trans (hI i))) (heq ▸ i.property) k
    exact ⟨⟨j, hjpos⟩, hj, hsub⟩
  choose next hnext using step
  let seq : ℕ → S := Nat.rec ⟨n, hn⟩ next
  let J (k : ℕ) := closedBall (c (seq k).val) (r (seq k).val)
  have hstep k : k ≤ (seq (k + 1)).val ∧
      J (k + 1) ⊆ ball (c (seq k).val) (r (seq k).val) \ closedBall (b k) (d k) := hnext k (seq k)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed J
    (fun k => (hstep k).2.trans (sdiff_subset.trans ball_subset_closedBall))
    (fun k => ⟨_, mem_closedBall_self (hr0 _)⟩) (isCompact_closedBall ..)
    (fun _ => isClosed_closedBall)
  have hxJ k : x ∈ J k := mem_iInter.mp hx k
  intro hcover
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover (mem_limsup_iff_frequently_mem.mpr
    (frequently_atTop.mpr fun k => ⟨_, (hstep k).1, hxJ (k + 1)⟩)))
  exact ((hstep k).2 (hxJ (k + 1))).2 hk

private theorem finite_cost_cover {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {L : Set ℝ}
    (h : μH[s] L ≠ ∞) : ∃ b d : ℕ → ℝ, (∀ j, 0 ≤ d j) ∧ (∀ j, d j ≤ 1) ∧
      (∑' j, ENNReal.ofReal (d j ^ s)) ≠ ∞ ∧ L ⊆ ⋃ j, closedBall (b j) (d j) ∧
      volume (Ioo (0 : ℝ) 1 \ ⋃ j, closedBall (b j) (d j)) ≠ 0 := by
  classical
  let K := (μH[s] L).toReal + 1
  have hK : μH[s] L < ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal h]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.2
    simp [K]
  have ht : Tendsto (fun t : ℝ => 2 * t ^ (1 - s) * K) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id.rpow_const_nhds_zero (sub_pos.mpr hs1)).const_mul 2).mul_const K
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hδpos, hδone, hδK⟩ := (hgt.and
    (((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      ((ht.eventually (gt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds))).exists
  have hδ : 0 < δ := hδpos
  rw [Measure.hausdorffMeasure_apply] at hK
  have hex := (le_iSup₂ (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)).trans_lt hK
  simp only [iInf_lt_iff] at hex
  obtain ⟨t, hLt, htd, htc⟩ := hex
  let b (j : ℕ) : ℝ := if hj : (t j).Nonempty then hj.choose else 0
  let d (j : ℕ) := diam (t j)
  have hdt j : ediam (t j) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htd j)
  have hd j : 0 ≤ d j := diam_nonneg
  have hdδ j : d j ≤ δ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (htd j)).trans_eq
    (ENNReal.toReal_ofReal hδ.le)
  have hterm j : ENNReal.ofReal (d j ^ s) = ⨆ _ : (t j).Nonempty, ediam (t j) ^ s := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (hd j) hs0.le]
    change ENNReal.ofReal (ediam (t j)).toReal ^ s = _
    rw [ENNReal.ofReal_toReal (hdt j)]
    by_cases hj : (t j).Nonempty
    · simp [hj]
    · simp [not_nonempty_iff_eq_empty.mp hj, ENNReal.zero_rpow_of_pos hs0]
  have hsum : (∑' j, ENNReal.ofReal (d j ^ s)) < ENNReal.ofReal K := by
    simpa only [hterm] using htc
  refine ⟨b, d, hd, fun j => (hdδ j).trans hδone.le, (hsum.trans_le le_top).ne, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hLt hx)
    have hne : (t j).Nonempty := ⟨x, hj⟩
    refine mem_iUnion.mpr ⟨j, ?_⟩
    simpa only [mem_closedBall, b, dite_eq_left hne] using
      dist_le_diam_of_mem' (hdt j) hj hne.choose_spec
  · intro hz
    have hbound := volume_cover_inter_le b d s hs1 hd hδ.le (V := Ioo 0 1) (B := univ)
      (fun j _ => ⟨hdδ j, mem_univ _⟩)
    simp only [coverMass_apply, mem_univ, ite_true] at hbound
    have hle := measure_le_inter_add_sdiff volume (Ioo (0 : ℝ) 1) (⋃ j, closedBall (b j) (d j))
    rw [hz, add_zero, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hle
    have hlt := (hle.trans hbound).trans (mul_le_mul_right hsum.le _)
    rw [← ENNReal.ofReal_mul (by positivity)] at hlt
    exact (ENNReal.ofReal_lt_one.mpr hδK).not_ge hlt

/-- **Mass transference principle for intervals.** Let $(c_n)$ and $(r_n)$ be real sequences with
$r_n \ge 0$ for every $n$ and $r_n \to 0$, and let $I_n = [c_n - r_n, c_n + r_n]$. Assume that
$I_n \subseteq [0, 1]$ for every $n$, let $0 < s < 1$, and let $I_n^s = [c_n - r_n^s, c_n + r_n^s]$.
If $[0, 1] \cap \limsup_{n \to \infty} I_n^s$ has Lebesgue measure $1$, then the $s$-dimensional
Hausdorff measure of $\limsup_{n \to \infty} I_n$ is infinite and the Hausdorff dimension of
$\limsup_{n \to \infty} I_n$ is at least $s$.

The endpoints $s = 0$ and $s = 1$ admitted by the printed statement are excluded. For $s = 0$, the
intervals $I_n = [1/2 - 1/(n+2), 1/2 + 1/(n+2)]$ satisfy the hypothesis, but $\limsup I_n$ is the
single point $1/2$, whose $0$-dimensional Hausdorff measure is $1$. For $s = 1$, the
$1$-dimensional Hausdorff measure of a subset of $[0, 1]$ is at most $1$. The paper's proof treats
$0 < s < 1$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Proposition 3. -/
public theorem hausdorffMeasure_limsup_closedBall_of_volume (c r : ℕ → ℝ) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (hr0 : ∀ n, 0 ≤ r n)
    (hI : ∀ n, Metric.closedBall (c n) (r n) ⊆ Set.Icc 0 1)
    (hr : Tendsto r atTop (nhds 0))
    (hfull : volume (Set.Icc 0 1 ∩
      limsup (fun n => Metric.closedBall (c n) (r n ^ s)) atTop) = 1) :
    μH[s] (limsup (fun n => Metric.closedBall (c n) (r n)) atTop) = ∞ ∧
      ENNReal.ofReal s ≤ dimH (limsup (fun n => Metric.closedBall (c n) (r n)) atTop) := by
  let L := limsup (fun n => Metric.closedBall (c n) (r n)) atTop
  let A := limsup (fun n => Metric.closedBall (c n) (r n ^ s)) atTop
  have hAm : MeasurableSet A := MeasurableSet.measurableSet_limsup fun _ => measurableSet_closedBall
  have hIA : volume (Icc (0 : ℝ) 1 ∩ A) = 1 := hfull
  have hnull : volume (Icc (0 : ℝ) 1 \ (Icc 0 1 ∩ A)) = 0 := by
    rw [measure_sdiff inter_subset_left (measurableSet_Icc.inter hAm).nullMeasurableSet
      (by rw [hIA]; simp), hIA, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, tsub_self]
  have hfull' : ∀ᵐ y : ℝ, y ∈ Icc 0 1 → ∃ᶠ n in atTop, y ∈ Metric.closedBall (c n) (r n ^ s) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy hyI
    apply mem_limsup_iff_frequently_mem.mp
    exact by_contra fun ha => hy ⟨hyI, fun h => ha h.2⟩
  have htop : μH[s] L = ∞ := by
    by_contra h
    obtain ⟨b, d, hd, hd1, hfin, hcov, hpos⟩ := finite_cost_cover hs0 hs1 h
    exact escape_cover b d c r hs0 hs1 hd hd1 hr hr0 hI hfin hfull' hpos hcov
  refine ⟨htop, ?_⟩
  let sn : ℝ≥0 := ⟨s, hs0.le⟩
  change ENNReal.ofReal (sn : ℝ) ≤ dimH L
  rw [ENNReal.ofReal_coe_nnreal]
  exact le_dimH_of_hausdorffMeasure_eq_top (d := sn) htop

private theorem power_window {q : ℕ} (hq : 0 < q) (τ : ℝ) :
    ((q : ℝ) ^ τ)⁻¹ / q = (q : ℝ) ^ (-(1 + τ)) := by
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_add (Nat.cast_pos.mpr hq), Real.rpow_one,
    mul_inv_rev, div_eq_mul_inv]

private theorem power_set_upper (τ : ℝ) (hτ : 0 ≤ τ) :
    dimH (wellApproximableSet (fun q => ((q : ℝ) ^ τ)⁻¹)) ≤ ENNReal.ofReal (2 / (1 + τ)) := by
  apply dimH_le
  intro s hs
  by_contra! h
  have hσ : 0 < 1 + τ := by linarith
  have hratio : 2 / (1 + τ) < (s : ℝ) := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at h
  have hsp : 0 < (s : ℝ) := (div_pos (by norm_num) hσ).trans hratio
  have he : 2 < (1 + τ) * (s : ℝ) := by linarith [(div_lt_iff₀ hσ).mp hratio]
  let R (q : ℕ) := (q : ℝ) ^ (-(1 + τ))
  let D (q : ℕ) := ENNReal.ofReal (2 * R q)
  let T (N : ℕ) (i : Σ q : ℕ, Fin (q + 1)) : Set ℝ :=
    if N ≤ i.1 then closedBall ((i.2.val : ℝ) / i.1) (R i.1) else ∅
  have hr0 q : 0 ≤ R q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdiam (a : ℝ) (q : ℕ) : ediam (closedBall a (R q)) = D q := by
    rw [Real.closedBall_eq_Icc, Real.ediam_Icc, show a + R q - (a - R q) = 2 * R q by ring]
  have hdom N (i : Σ q : ℕ, Fin (q + 1)) : ediam (T N i) ≤ D i.1 := by
    dsimp only [T]; split_ifs <;> simp [hdiam]
  have hlim : Tendsto R atTop (𝓝 0) := by
    simpa only [R, Real.rpow_neg (Nat.cast_nonneg _), Function.comp_def] using
      tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop)
  have hlimD : Tendsto D atTop (𝓝 0) := by
    simpa [D] using ENNReal.tendsto_ofReal (hlim.const_mul 2)
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ i, ediam (T N i) ≤ D N := by
    filter_upwards [eventually_ge_atTop 1] with N hN i
    dsimp only [T]; split_ifs with hq
    · rw [hdiam]; apply ENNReal.ofReal_le_ofReal; dsimp only [D, R]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hN)
        (by exact_mod_cast hq) (by linarith)) zero_le_two
    · simp
  have hcov N : wellApproximableSet (fun q => ((q : ℝ) ^ τ)⁻¹) ⊆ ⋃ i, T N i := by
    rintro x ⟨hx, hf⟩
    obtain ⟨q, hq, p, hp⟩ := frequently_atTop.mp hf (max N 1)
    have hq0 : 0 < q := lt_of_lt_of_le (by decide : 0 < 1) ((le_max_right N 1).trans hq)
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
    rw [power_window hq0] at hp
    change |x - (p : ℝ) / q| < R q at hp
    suffices h : ∃ a : Fin (q + 1), dist x ((a.val : ℝ) / q) ≤ R q by
      obtain ⟨a, ha⟩ := h
      exact mem_iUnion.mpr ⟨⟨q, a⟩, by simpa only [T, ite_eq_left ((le_max_left N 1).trans hq),
        mem_closedBall] using ha⟩
    by_cases hneg : p < 0
    · refine ⟨0, ?_⟩
      have hpn : (p : ℝ) / q ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg.le) hq'.le
      simpa [Real.dist_eq, abs_of_nonneg hx.1] using
        (show x ≤ R q by linarith [(abs_lt.mp hp).2])
    by_cases hbig : (q : ℤ) < p
    · refine ⟨⟨q, Nat.lt_succ_self q⟩, ?_⟩
      have hpq : (1 : ℝ) ≤ p / (q : ℝ) := (le_div_iff₀ hq').mpr (by
        rw [one_mul]; exact_mod_cast hbig.le)
      rw [Real.dist_eq, div_self hq'.ne', abs_of_nonpos (sub_nonpos.mpr hx.2.le)]
      linarith [(abs_lt.mp hp).1]
    have hp0 : 0 ≤ p := le_of_not_gt hneg
    have hpq : p.toNat ≤ q := by omega
    refine ⟨⟨p.toNat, Nat.lt_succ_of_le hpq⟩, ?_⟩
    simpa [Real.dist_eq, ← Int.cast_natCast (R := ℝ) p.toNat, Int.toNat_of_nonneg hp0] using hp.le
  let a := -(1 + τ) * (s : ℝ)
  have hseries : Summable (fun q : ℕ => (2 : ℝ) ^ (s : ℝ) *
      ((q : ℝ) ^ (1 + a) + (q : ℝ) ^ a)) :=
    ((Real.summable_nat_rpow.mpr (by dsimp [a]; linarith)).add
      (Real.summable_nat_rpow.mpr (by dsimp [a]; linarith))).mul_left _
  have hterm (q : ℕ) : (∑' _ : Fin (q + 1), D q ^ (s : ℝ)) = ENNReal.ofReal
      ((2 : ℝ) ^ (s : ℝ) * ((q : ℝ) ^ (1 + a) + (q : ℝ) ^ a)) := by
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : (↑(q + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((q : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]; simp
    rw [hcast, show D q ^ (s : ℝ) = ENNReal.ofReal ((2 * R q) ^ (s : ℝ)) from
      ENNReal.ofReal_rpow_of_nonneg (by have := hr0 q; positivity) s.2,
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) (hr0 q)]
    congr 1
    dsimp only [R]
    rw [← Real.rpow_mul (Nat.cast_nonneg q), Real.rpow_add' (Nat.cast_nonneg q)
      (by dsimp [a]; linarith : 1 + a ≠ 0), Real.rpow_one]
    dsimp [a]; ring
  have hsD : (∑' i : Σ q : ℕ, Fin (q + 1), D i.1 ^ (s : ℝ)) ≠ ∞ := by
    rw [tsum_sigma']; simp_rw [hterm]; exact hseries.tsum_ofReal_ne_top
  have hμ := Measure.hausdorffMeasure_le_liminf_tsum (s : ℝ) _ D hlimD T hbound (.of_forall hcov)
  apply hsD (top_unique ?_)
  rw [← hs]
  exact hμ.trans (liminf_le_of_frequently_le' (.of_forall fun N =>
    tsum_le_tsum fun i => ENNReal.rpow_le_rpow (hdom N i) s.2))

-- Enumerate exactly the fractions with positive numerator strictly below the denominator.
private def num (n : ℕ) := n.unpair.1 + 1
private def den (n : ℕ) := num n + (n.unpair.2 + 1)

private theorem tendsto_den : Tendsto den atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop ((k + 1) ^ 2)] with n hn
  have hp := Nat.pair_lt_max_add_one_sq n.unpair.1 n.unpair.2
  rw [Nat.pair_unpair] at hp
  dsimp [den, num]; by_contra! h
  have hmax : max n.unpair.1 n.unpair.2 + 1 ≤ k + 1 := by omega
  nlinarith [Nat.pow_le_pow_left hmax 2]

private theorem frequent_interior_fraction {x : ℝ} (hx : Irrational x) (hxI : x ∈ Ioo 0 1)
    (P : ℕ → Prop) (K : ℕ) (hgood : ∃ᶠ Q : ℕ in atTop, ∀ z : ℚ, K ≤ z.den → z.den ≤ Q →
      |x - z| ≤ 1 / (((Q : ℝ) + 1) * z.den) → P z.den) :
    ∃ᶠ n : ℕ in atTop, dist x ((num n : ℝ) / den n) < ((den n : ℝ) ^ (2 : ℕ))⁻¹ ∧
      P (den n) := by
  apply frequently_atTop.mpr
  intro N
  have hlim : Tendsto (fun Q : ℕ => 2 / ((Q : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hxI
  obtain ⟨Q, hgQ, hQ, hsep, hclose⟩ := (hgood.and_eventually
    ((eventually_gt_atTop 0).and ((hlim.eventually
    (hx.eventually_forall_le_dist_cast_rat_of_den_le (2 * N + 4 + K))).and
    (hlim.eventually (gt_mem_nhds hε))))).exists
  obtain ⟨z, hdist, hzQ⟩ := Real.exists_rat_abs_sub_le_and_den_le x hQ
  have hz1 : (1 : ℝ) ≤ z.den := by exact_mod_cast z.pos
  have hbound : dist x (z : ℝ) < 2 / ((Q : ℝ) + 1) := by
    rw [Real.dist_eq]; refine hdist.trans_lt ?_
    calc _ ≤ 1 / ((Q : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
         _ < _ := by gcongr; norm_num
  have hlarge : 2 * N + 4 + K < z.den := lt_of_not_ge fun h => (hsep z h).not_gt hbound
  have hzI : (z : ℝ) ∈ Ioo 0 1 := hball (by rw [mem_ball, dist_comm]; exact hbound.trans hclose)
  have hznum : (z.num : ℝ) / z.den = (z : ℝ) := by exact_mod_cast z.num_div_den
  have hp : 0 < z.num := by
    have := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < z.den)).mp (hznum.trans_gt hzI.1)
    exact_mod_cast this
  have hp' : z.num < (z.den : ℤ) := by
    have h := (div_lt_iff₀ (by linarith : (0 : ℝ) < z.den)).mp (hznum.trans_lt hzI.2)
    rw [one_mul] at h; exact_mod_cast h
  let n := Nat.pair (z.num.toNat - 1) (z.den - z.num.toNat - 1)
  have hnum : num n = z.num.toNat := by simp [num, n]; omega
  have hden : den n = z.den := by simp [den, n, hnum]; omega
  have hle : N ≤ n := by
    have := Nat.left_le_pair (z.num.toNat - 1) (z.den - z.num.toNat - 1)
    have := Nat.right_le_pair (z.num.toNat - 1) (z.den - z.num.toNat - 1)
    dsimp [n]; omega
  refine ⟨n, hle, ?_, hden ▸ hgQ z (by omega) hzQ hdist⟩
  rw [hnum, hden, ← Int.cast_natCast (R := ℝ) z.num.toNat, Int.toNat_of_nonneg hp.le, hznum,
    Real.dist_eq, ← one_div]
  refine hdist.trans_lt (one_div_lt_one_div_of_lt (by positivity) ?_)
  have hQ' : (z.den : ℝ) ≤ Q := by exact_mod_cast hzQ
  rw [sq]
  exact mul_lt_mul_of_pos_right (by linarith) (Nat.cast_pos.mpr z.pos)

private theorem power_set_lower (ψ : ℕ → ℝ) (hψpos : ∀ q > 0, 0 < ψ q) (τ : ℝ) (hτ : 1 ≤ τ)
    (hgood : ∀ᵐ y : ℝ, y ∈ Ioo 0 1 → ∃ᶠ n : ℕ in atTop,
      dist y ((num n : ℝ) / den n) < ((den n : ℝ) ^ (2 : ℕ))⁻¹ ∧
      ((den n : ℝ) ^ τ)⁻¹ ≤ ψ (den n)) :
    ENNReal.ofReal (2 / (1 + τ)) ≤ dimH (wellApproximableSet ψ) := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro t ht
  by_cases ht0 : t = 0
  · simp [ht0]
  let s : ℝ := t
  have hs0 : 0 < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  have hσ : 0 < 1 + τ := by linarith
  have hst : s < 2 / (1 + τ) := by
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (by norm_num) hσ)).mp
      (by simpa [s] using ht)
  have hs1 : s < 1 := hst.trans_le ((div_le_iff₀ hσ).mpr (by linarith))
  let c (n : ℕ) := (num n : ℝ) / den n
  let R (n : ℕ) := (den n : ℝ) ^ (-(1 + τ)) / 2
  let r (n : ℕ) := min (R n) (ψ (den n) / den n / 2)
  have hden n : 0 < den n := by simp [den]
  have hq n : (1 : ℝ) ≤ den n := by exact_mod_cast hden n
  have hp n : (1 : ℝ) ≤ num n := by exact_mod_cast Nat.succ_pos _
  have hgap n : (num n : ℝ) + 1 ≤ den n := by
    exact_mod_cast (by dsimp [den]; omega : num n + 1 ≤ den n)
  have hR0 n : 0 < R n := by
    dsimp [R]; have hq0 : (0 : ℝ) < den n := Nat.cast_pos.mpr (hden n); positivity
  have hr0 n : 0 < r n := lt_min (hR0 n) (half_pos (div_pos (hψpos _ (hden n))
    (Nat.cast_pos.mpr (hden n))))
  have hrR n : r n ≤ R n := min_le_left ..
  have hsub n : closedBall (c n) (r n) ⊆ Ioo 0 1 := by
    have hpw := Real.rpow_le_rpow_of_exponent_le (hq n) (by linarith : -(1 + τ) ≤ -1)
    rw [Real.rpow_neg_one] at hpw
    have hq0 : (0 : ℝ) < den n := Nat.cast_pos.mpr (hden n)
    have hr : r n < 1 / (den n : ℝ) := (hrR n).trans_lt (by
      dsimp [R]; rw [one_div]; linarith [inv_pos.mpr hq0])
    have h₁ : 1 / (den n : ℝ) ≤ c n := div_le_div_of_nonneg_right (hp n) hq0.le
    have h₂ : c n + 1 / (den n : ℝ) ≤ 1 := by
      dsimp [c]; rw [← add_div, div_le_one hq0]; exact hgap n
    intro y hy
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have h := (tendsto_rpow_atTop hσ).comp (tendsto_natCast_atTop_atTop.comp tendsto_den)
    simpa only [R, Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _), zero_div] using
      (tendsto_inv_atTop_zero.comp h).div_const 2
  have hR := squeeze_zero (fun n => (hr0 n).le) hrR hRlim
  have hbig : ∀ᶠ n in atTop, ((den n : ℝ) ^ (2 : ℕ))⁻¹ ≤ R n ^ s := by
    have hpos : 0 < 2 - (1 + τ) * s := by linarith [(lt_div_iff₀ hσ).mp hst]
    have hg := ((tendsto_rpow_atTop hpos).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_den)).eventually_ge_atTop ((2 : ℝ) ^ s)
    filter_upwards [hg] with n hn
    have hq0 : (0 : ℝ) < den n := Nat.cast_pos.mpr (hden n)
    dsimp only [Function.comp_apply] at hn
    dsimp only [R]; rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hq0.le,
      le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity)]
    convert hn using 1
    rw [← Real.rpow_natCast, ← Real.rpow_add hq0]; congr 1; push_cast; ring
  have hfull : volume (Icc (0 : ℝ) 1 ∩ limsup (fun n => closedBall (c n) (r n ^ s)) atTop) = 1 := by
    apply le_antisymm ((measure_mono inter_subset_left).trans_eq (by simp [Real.volume_Icc]))
    rw [← show volume (Ioo (0 : ℝ) 1) = 1 by simp [Real.volume_Ioo]]
    apply measure_mono_ae
    filter_upwards [hgood] with y hy hyI
    refine ⟨Ioo_subset_Icc_self hyI, mem_limsup_iff_frequently_mem.mpr
      (((hy hyI).and_eventually hbig).mono ?_)⟩
    rintro n ⟨⟨hclose, hψ⟩, hbig⟩
    have heq : r n = R n := min_eq_left (by
      dsimp [R]; rw [← power_window (hden n)]
      gcongr)
    change dist y (c n) ≤ r n ^ s
    rw [heq]; exact hclose.le.trans hbig
  have hmtp := (hausdorffMeasure_limsup_closedBall_of_volume c r s hs0 hs1 (fun i => (hr0 i).le)
    (fun n => (hsub n).trans Ioo_subset_Icc_self) hR hfull).2
  have hin : limsup (fun n => closedBall (c n) (r n)) atTop ⊆
      wellApproximableSet ψ := by
    intro x hx
    have hf := mem_limsup_iff_frequently_mem.mp hx
    obtain ⟨n, hn⟩ := hf.exists
    refine ⟨Ioo_subset_Ico_self (hsub n hn), frequently_atTop.mpr fun k => ?_⟩
    obtain ⟨m, hm, hkm⟩ := (hf.and_eventually (tendsto_den.eventually_ge_atTop k)).exists
    refine ⟨den m, hkm, (num m : ℤ), ?_⟩
    rw [Int.cast_natCast]
    change |x - c m| < ψ (den m) / den m
    change |x - c m| ≤ r m at hm
    exact hm.trans_lt ((min_le_right ..).trans_lt (half_lt_self
      (div_pos (hψpos _ (hden m)) (Nat.cast_pos.mpr (hden m)))))
  simpa only [s, ENNReal.ofReal_coe_nnreal] using hmtp.trans (dimH_mono hin)

/-- **Jarník–Besicovitch theorem.** For a real number $\tau \ge 1$, let $W(\tau)$ be the set of
$x \in [0, 1)$ such that for infinitely many natural numbers $q$ there is an integer $p$ with
$|x - p/q| < q^{-(1+\tau)}$; this is the set of $\psi$-well approximable numbers for
$\psi(q) = q^{-\tau}$. Then the Hausdorff dimension of $W(\tau)$ is $2/(1 + \tau)$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Theorem 2 (Jarník;
Besicovitch). -/
public theorem dimH_wellApproximableSet_rpow (τ : ℝ) (hτ : 1 ≤ τ) :
    dimH (wellApproximableSet (fun q => ((q : ℝ) ^ τ)⁻¹)) = ENNReal.ofReal (2 / (1 + τ)) := by
  apply le_antisymm (power_set_upper τ (by linarith))
  apply power_set_lower _ (fun q hq => inv_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _))
    τ hτ
  have hirr : ∀ᵐ y : ℝ, Irrational y := (countable_range ((↑) : ℚ → ℝ)).ae_notMem volume
  filter_upwards [hirr] with y hy hyI
  exact frequent_interior_fraction hy hyI (fun q => ((q : ℝ) ^ τ)⁻¹ ≤ ((q : ℝ) ^ τ)⁻¹) 0
    (.of_forall fun _ _ _ _ _ => le_rfl)

private theorem dodson_upper (ψ : ℕ → ℝ) (hψ : ∀ q, 0 < ψ q) {t : ℝ} (ht : 0 ≤ t)
    (h : ENNReal.ofReal t < lowerOrderAtInfinity ψ) :
    dimH (wellApproximableSet ψ) ≤ ENNReal.ofReal (2 / (1 + t)) := by
  apply le_trans (dimH_mono ?_) (power_set_upper t ht)
  have hle : ∀ᶠ q : ℕ in atTop, ψ q ≤ ((q : ℝ) ^ t)⁻¹ := by
    filter_upwards [eventually_lt_of_lt_liminf h, eventually_ge_atTop 2] with q he hq
    have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht, lt_div_iff₀ (Real.log_pos hq')] at he
    apply (Real.log_le_log_iff (hψ q) (by positivity)).mp
    rw [Real.log_inv, Real.log_rpow (zero_lt_one.trans hq')]; linarith
  rintro x ⟨hx, hf⟩
  exact ⟨hx, (hf.and_eventually hle).mono (by
    rintro q ⟨⟨p, hp⟩, hq⟩
    exact ⟨p, hp.trans_le (div_le_div_of_nonneg_right hq (Nat.cast_nonneg q))⟩)⟩

private theorem dodson_lower (ψ : ℕ → ℝ) (hψ0 : ∀ q, 0 < ψ q) (hψ1 : ∀ q, ψ q ≤ 1 / 2)
    (hψ : Antitone ψ) {v t : ℝ} (hv : 1 ≤ v) (hvt : v < t)
    (h : lowerOrderAtInfinity ψ < ENNReal.ofReal v) :
    ENNReal.ofReal (2 / (1 + t)) ≤ dimH (wellApproximableSet ψ) := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hfreq : ∃ᶠ Q : ℕ in atTop, ((Q : ℝ) ^ v)⁻¹ ≤ ψ Q := by
    apply ((frequently_lt_of_liminf_lt (by isBoundedDefault) h).and_eventually
      (eventually_ge_atTop 2)).mono
    rintro Q ⟨he, hQ⟩
    have hQ' : (1 : ℝ) < Q := by exact_mod_cast hQ
    have hlog : Real.log (ψ Q) ≤ 0 := Real.log_nonpos (hψ0 Q).le (by linarith [hψ1 Q])
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg (neg_nonneg.mpr hlog)
      (Real.log_pos hQ').le), div_lt_iff₀ (Real.log_pos hQ')] at he
    apply (Real.log_le_log_iff (by positivity) (hψ0 Q)).mp
    rw [Real.log_inv, Real.log_rpow (zero_lt_one.trans hQ')]; linarith
  let e := 1 + t / v
  have he : 2 < e := by dsimp [e]; linarith [(lt_div_iff₀ hv0).mpr (by linarith : 1 * v < t)]
  apply power_set_lower ψ (fun q _ => hψ0 q) t (hv.trans hvt.le)
  have hirr : ∀ᵐ y : ℝ, Irrational y := (countable_range ((↑) : ℚ → ℝ)).ae_notMem volume
  filter_upwards [hirr, ae_not_liouvilleWith] with y hy hL hyI
  have hbad : ∀ᶠ q : ℕ in atTop, ∀ m : ℤ, 1 / (q : ℝ) ^ e ≤ |y - m / q| := by
    have hnot : ¬ ∃ᶠ q : ℕ in atTop, ∃ m : ℤ, |y - m / q| < 1 / (q : ℝ) ^ e := by
      intro hf
      apply hL e he
      refine ⟨1, hf.mono ?_⟩
      rintro q ⟨m, hm⟩
      exact ⟨m, by simpa using hy.ne_rat ((m : ℚ) / q), hm⟩
    filter_upwards [not_frequently.mp hnot] with q hq m
    exact le_of_not_gt fun hh => hq ⟨m, hh⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hbad
  apply frequent_interior_fraction hy hyI (fun q => ((q : ℝ) ^ t)⁻¹ ≤ ψ q) K
  refine hfreq.mono ?_
  intro Q hgood z hk hzQ hdist
  have hq0 : (0 : ℝ) < z.den := Nat.cast_pos.mpr z.pos
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast z.pos.trans_le hzQ
  have hz : (z.num : ℝ) / z.den = (z : ℝ) := by exact_mod_cast z.num_div_den
  have hlow := hK z.den hk z.num
  rw [hz] at hlow
  have hh : ((Q : ℝ) + 1) * z.den ≤ (z.den : ℝ) ^ e :=
    (one_div_le_one_div (Real.rpow_pos_of_pos hq0 e) (by positivity)).mp (hlow.trans hdist)
  have hbound : (Q : ℝ) ≤ (z.den : ℝ) ^ (t / v) := by
    rw [show e = t / v + 1 by dsimp [e]; ring, Real.rpow_add hq0, Real.rpow_one] at hh
    linarith [(le_of_mul_le_mul_right hh hq0)]
  have hpow := Real.rpow_le_rpow hQ0.le hbound hv0.le
  rw [← Real.rpow_mul hq0.le, div_mul_cancel₀ t hv0.ne'] at hpow
  exact (inv_anti₀ (Real.rpow_pos_of_pos hQ0 v) hpow).trans (hgood.trans (hψ hzQ))

/-- **Dodson's theorem.** Let $\psi$ be a non-increasing function from the natural numbers to
$(0, 1/2]$, let $W(\psi)$ be the set of $x \in [0, 1)$ such that for infinitely many $q$ there
is an integer $p$ with $|x - p/q| < \psi(q)/q$, and let
$\tau_\psi = \liminf_{q \to \infty} (-\log \psi(q) / \log q)$, taken in $[0, \infty]$, be the
lower order at infinity of $1/\psi$. If $\tau_\psi \ge 1$, then the Hausdorff dimension of
$W(\psi)$ is $2/(1 + \tau_\psi)$, read as $0$ when $\tau_\psi = \infty$.

The paper allows $\psi(q) = 0$; here $\psi$ is assumed positive, so that $\log \psi(q)$ is
defined. Without the hypothesis $\tau_\psi \ge 1$ the formula fails: the constant
$\psi = 1/4$ has $\tau_\psi = 0$ and $\dim_H W(\psi) = 1$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Theorem 3 (Dodson). -/
public theorem dimH_wellApproximableSet_dodson (ψ : ℕ → ℝ)
    (hψ0 : ∀ q, 0 < ψ q) (hψ1 : ∀ q, ψ q ≤ 1 / 2) (hψ : Antitone ψ)
    (hτ : 1 ≤ lowerOrderAtInfinity ψ) :
    dimH (wellApproximableSet ψ) = 2 * (1 + lowerOrderAtInfinity ψ)⁻¹ := by
  let L := lowerOrderAtInfinity ψ
  have hupp (w : ℝ) (hw : 0 ≤ w) (hwL : ENNReal.ofReal w < L) := dodson_upper ψ hψ0 hw hwL
  by_cases htop : L = ∞
  · change dimH (wellApproximableSet ψ) = 2 * (1 + L)⁻¹
    simp only [htop, add_top, ENNReal.inv_top, mul_zero]
    apply bot_unique
    have ht : Tendsto (fun w : ℝ => ENNReal.ofReal (2 / (1 + w))) atTop (𝓝 0) := by
      have hAt : Tendsto (fun w : ℝ => 1 + w) atTop atTop :=
        Filter.tendsto_atTop.mpr fun b =>
          (eventually_ge_atTop b).mono fun _ hw => hw.trans (le_add_of_nonneg_left zero_le_one)
      have hinv := tendsto_inv_atTop_zero.comp hAt
      simpa [div_eq_mul_inv] using ENNReal.tendsto_ofReal (hinv.const_mul 2)
    exact ge_of_tendsto ht ((eventually_ge_atTop 0).mono fun w hw => hupp w hw (htop ▸
      ENNReal.ofReal_lt_top))
  let u := L.toReal
  have hu : ENNReal.ofReal u = L := ENNReal.ofReal_toReal htop
  have hu1 : 1 ≤ u := by simpa [u] using ENNReal.toReal_mono htop hτ
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  change _ = 2 * (1 + L)⁻¹
  have heq : ENNReal.ofReal (2 / (1 + u)) = 2 * (1 + L)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add zero_le_one hu0.le, hu]
    simp [div_eq_mul_inv]
  rw [← heq]
  have ht : Tendsto (fun w : ℝ => ENNReal.ofReal (2 / (1 + w))) (𝓝 u)
      (𝓝 (ENNReal.ofReal (2 / (1 + u)))) := by
    apply ENNReal.tendsto_ofReal
    exact tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by positivity)
  apply le_antisymm
  · apply ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds : 𝓝[<] u ≤ 𝓝 u))
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hu0).filter_mono nhdsWithin_le_nhds]
      with w (hw : w < u) hw0
    exact hupp w hw0.le (hu ▸ (ENNReal.ofReal_lt_ofReal_iff hu0).mpr hw)
  · apply le_of_tendsto (ht.mono_left (nhdsWithin_le_nhds : 𝓝[>] u ≤ 𝓝 u))
    filter_upwards [self_mem_nhdsWithin] with w (hw : u < w)
    obtain ⟨v, huv, hvw⟩ := exists_between hw
    apply dodson_lower ψ hψ0 hψ1 hψ (hu1.trans huv.le) hvw
    exact hu.symm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hu0.trans huv)).mpr huv)

end MetaMathlibExt
