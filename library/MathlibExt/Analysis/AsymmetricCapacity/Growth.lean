/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AsymmetricCapacity.ProjectedCuts
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From projected tails to an improved volume growth estimate

A maximal family of disjoint balls with centres on the unit sphere lies in a thin shell.
The resulting bound on its cardinality is one power better than packing in the full ball.
-/

open MeasureTheory Set Metric Filter
open scoped Pointwise ENNReal Topology RealInnerProductSpace

noncomputable section

namespace MathlibExt.Analysis.AsymmetricCapacity

variable {n : ℕ}

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma ball_vol [NeZero n] (x : V n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r ^ n * volume.real (ball (0 : V n) 1) := by
  rw [measureReal_def, Measure.addHaar_ball _ x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _), measureReal_def]

private lemma shell_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    b ^ n - a ^ n ≤ (b - a) * (n * 2 ^ (n - 1) : ℝ) := by
  have h := abs_pow_sub_pow_le b a n
  rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg ha,
    abs_of_nonneg (ha.trans hab), max_eq_left hab] at h
  refine ((le_abs_self _).trans h).trans ?_
  rw [mul_assoc]
  gcongr
  exact ha.trans hab

private lemma net (s : ℝ) (hs : 0 < s) :
    ∃ t : Finset (V n), (∀ u ∈ t, ‖u‖ = 1) ∧
      (↑t : Set (V n)).PairwiseDisjoint (fun u ↦ ball u s) ∧
      ∀ v : V n, ‖v‖ = 1 → ∃ u ∈ t, ‖u - v‖ < 4 * s := by
  classical
  obtain ⟨U, hU, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (sphere (0 : V n) 1) id (fun _ ↦ s) s (fun _ _ ↦ le_rfl) 4 (by norm_num)
  have hcov : sphere (0 : V n) 1 ⊆ ⋃ u ∈ U, ball u (4 * s) := by
    intro v hv
    obtain ⟨u, hu, h⟩ := hc v hv
    exact mem_iUnion₂.mpr ⟨u, hu, h (mem_ball_self hs)⟩
  obtain ⟨T, hTU, hT, hsub⟩ := (isCompact_sphere _ _).elim_finite_subcover_image
    (fun _ _ ↦ isOpen_ball) hcov
  refine ⟨hT.toFinset, ?_, ?_, ?_⟩
  · intro u hu
    simpa [mem_sphere] using hU (hTU (hT.mem_toFinset.mp hu))
  · rw [hT.coe_toFinset]
    exact fun _ hu _ hv hne ↦ hd (hTU hu) (hTU hv) hne
  · intro v hv
    obtain ⟨u, hu, h⟩ := mem_iUnion₂.mp (hsub (show v ∈ sphere (0 : V n) 1 by simpa using hv))
    exact ⟨u, hT.mem_toFinset.mpr hu, by rwa [← dist_eq_norm, dist_comm]⟩

private lemma net_bound [NeZero n] {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (t : Finset (V n)) (ht : ∀ u ∈ t, ‖u‖ = 1)
    (hd : (↑t : Set (V n)).PairwiseDisjoint (fun u ↦ ball u s)) :
    t.card * s ^ (n - 1) ≤ 2 * (n * 2 ^ (n - 1) : ℝ) := by
  let k := volume.real (ball (0 : V n) 1)
  have hk : 0 < k := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  have hsub : (⋃ u ∈ t, ball u s) ⊆
      ball (0 : V n) (1 + s) \ ball (0 : V n) (1 - s) := by
    intro x hx
    obtain ⟨u, hu, h⟩ := mem_iUnion₂.mp hx
    have hu' : dist u 0 = 1 := by simpa using ht u hu
    change dist x u < s at h
    exact ⟨show dist x 0 < 1 + s by linarith [dist_triangle x u 0],
      not_lt.mpr (show 1 - s ≤ dist x 0 by linarith [dist_triangle u x 0, dist_comm x u])⟩
  have hv := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset hd (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne), measureReal_sdiff (ball_subset_ball (by linarith))
    measurableSet_ball measure_ball_lt_top.ne, ball_vol _ (by positivity : 0 ≤ 1 + s),
    ball_vol _ (sub_nonneg.mpr hs')] at hv
  simp_rw [ball_vol _ hs.le, Finset.sum_const, nsmul_eq_mul] at hv
  have hp := shell_pow (n := n) (sub_nonneg.mpr hs')
    (show 1 - s ≤ 1 + s by linarith) (by linarith)
  have hpow : s ^ n = s ^ (n - 1) * s := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))]
  apply le_of_mul_le_mul_right _ hs
  apply le_of_mul_le_mul_right _ hk
  change t.card * (s ^ n * k) ≤ (1 + s) ^ n * k - (1 - s) ^ n * k at hv
  rw [hpow] at hv
  linarith only [hv, mul_le_mul_of_nonneg_right hp hk.le]

private lemma near_pole {x u : V n} {s : ℝ} (hx : 0 < ‖x‖) (hu : ‖u‖ = 1)
    (h : ‖u - ‖x‖⁻¹ • x‖ < 4 * s) :
    (1 - 8 * s ^ 2) * ‖x‖ ≤ ⟪u, x⟫ := by
  have hv : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hx.ne']
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h.le 2
  rw [norm_sub_sq_real, hu, hv] at hsq
  have hb : 1 - 8 * s ^ 2 ≤ ⟪u, ‖x‖⁻¹ • x⟫ := by linarith
  rw [real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hx] at hb
  exact hb

private lemma radial_tail [NeZero n] (hn : 3 ≤ n) {F : Set (V n)} (hF : IsCompact F)
    {c : V n} {s R S M : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hs'' : 0 ≤ 1 - 8 * s ^ 2)
    (hS : 0 < S) (hR : R ≤ (1 - 8 * s ^ 2) * S) (hM : 0 ≤ M)
    (h : ∀ u : V n, ‖u‖ = 1 → volume.real (F ∩ {z | R ≤ ⟪u, z - c⟫}) ≤
      2 * ((s ^ 2) ^ (n - 1) * M)) :
    volume.real (F \ ball c S) ≤ 4 * (n * 2 ^ (n - 1) : ℝ) * s ^ 2 * M := by
  obtain ⟨t, ht, hd, hc⟩ := net (n := n) s hs
  let D := fun u ↦ F ∩ {z | R ≤ ⟪u, z - c⟫}
  have hsub : F \ ball c S ⊆ ⋃ u ∈ t, D u := by
    rintro z ⟨hz, hz'⟩
    have hzx : S ≤ ‖z - c‖ := by simpa [mem_ball, dist_eq_norm] using hz'
    have hp := hS.trans_le hzx
    obtain ⟨u, hu, hu'⟩ := hc (‖z - c‖⁻¹ • (z - c)) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne'])
    exact mem_iUnion₂.mpr ⟨u, hu, hz, hR.trans ((mul_le_mul_of_nonneg_left hzx hs'').trans
      (near_pole hp (ht u hu) hu'))⟩
  have hb := net_bound hs hs' t ht hd
  have hp := pow_le_pow_of_le_one hs.le hs' (show 2 ≤ n - 1 by omega)
  calc
    _ ≤ volume.real (⋃ u ∈ t, D u) := measureReal_mono hsub
      (measure_ne_top_of_subset (iUnion₂_subset fun _ _ ↦ inter_subset_left) hF.measure_lt_top.ne)
    _ ≤ ∑ u ∈ t, volume.real (D u) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ t, 2 * ((s ^ 2) ^ (n - 1) * M) := Finset.sum_le_sum fun u hu ↦ h u (ht u hu)
    _ = 2 * (t.card * s ^ (n - 1)) * s ^ (n - 1) * M := by
      rw [Finset.sum_const, nsmul_eq_mul, ← pow_mul, mul_comm 2 (n - 1), pow_mul]; ring
    _ ≤ 2 * (2 * (n * 2 ^ (n - 1) : ℝ)) * s ^ 2 * M := by gcongr
    _ = _ := by ring

private lemma missing_bound [NeZero n] {E F : Set (V n)} (hE : IsCompact E)
    (hF : IsCompact F) (hEF : E ⊆ F) {c : V n} {r t A : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hV : volume.real (ball (0 : V n) r) = volume.real E)
    (ha : volume.real (F \ ball c ((1 + t) * r)) ≤ A) :
    volume.real (ball c r \ E) ≤ A + t * (n * 2 ^ (n - 1) : ℝ) * volume.real E := by
  let U := ball c r
  let W := ball c ((1 + t) * r)
  have hUW : U ⊆ W := ball_subset_ball (by nlinarith)
  have hU : volume.real U = volume.real E := by
    rw [← hV, ball_vol _ hr.le, ball_vol _ hr.le]
  have hm : volume.real (U \ E) = volume.real (E \ U) := by
    have h₁ := measureReal_inter_add_sdiff (μ := volume) (s := U) hE.measurableSet
      measure_ball_lt_top.ne
    have h₂ := measureReal_inter_add_sdiff (μ := volume) (s := E) (t := U)
      measurableSet_ball hE.measure_lt_top.ne
    rw [inter_comm] at h₁
    linarith
  have hsub : E \ U ⊆ (F \ W) ∪ (W \ U) := by
    rintro z ⟨hz, hz'⟩
    by_cases hw : z ∈ W
    · exact Or.inr ⟨hw, hz'⟩
    · exact Or.inl ⟨hEF hz, hw⟩
  rw [hm]
  refine (measureReal_mono hsub (measure_union_ne_top
    (measure_ne_top_of_subset sdiff_subset hF.measure_lt_top.ne)
    (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne))).trans
      ((measureReal_union_le _ _).trans (add_le_add ha ?_))
  rw [measureReal_sdiff hUW measurableSet_ball measure_ball_lt_top.ne, hU]
  have hW : volume.real W = (1 + t) ^ n * volume.real E := by
    unfold W
    rw [← hV, ball_vol _ (by positivity : 0 ≤ (1 + t) * r), ball_vol _ hr.le, mul_pow,
      mul_assoc]
  rw [hW]
  have hpow := shell_pow (n := n) zero_le_one (show 1 ≤ 1 + t by linarith) (by linarith)
  rw [one_pow, add_sub_cancel_left] at hpow
  linarith only [mul_le_mul_of_nonneg_right hpow
    (show 0 ≤ volume.real E from measureReal_nonneg)]

private lemma near_volume_aux {e p M W J l : ℝ} (he : 0 < e) (he' : e ≤ 1 / 100)
    (hJ : 2 * (l + 10) ≤ J) (hl : 0 ≤ l) (heJ : 2 * J * e ≤ 1)
    (hW : 0 < W) (hM : M ≤ (1 + e) * W) (hM' : 0 < M) (hp : 8 * e < p)
    {d : ℝ} (hd : d ≤ e * M) :
    0 < 1 - l * e ∧ e * M < M - d ∧ e * M < p * (W - 2 * d) ∧
    (1 + 4 * e) * M ≤ W * (1 + J * e) * (1 - l * e) ∧
    (1 + J * e) * (1 + e) ≤ (1 - 8 * e) * (1 + 2 * J * e) := by
  have hJ' : 20 ≤ J := by linarith
  have hle : l * e ≤ 1 / 4 := by linarith only [heJ, he, mul_le_mul_of_nonneg_right hJ he.le]
  have hm : M ≤ 2 * W := by nlinarith
  have hm' : e * M ≤ 2 * e * W := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_, ?_, ?_⟩
  · have hwd : W / 2 ≤ W - 2 * d := by nlinarith
    exact lt_of_lt_of_le (show e * M < p * (W / 2) by nlinarith)
      (mul_le_mul_of_nonneg_left hwd (by linarith))
  · have h₁ : (1 + 4 * e) * (1 + e) ≤ (1 + J * e) * (1 - l * e) := by
      have hh : J * e * (l * e) ≤ J * e / 4 := by
        linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ J * e from
          mul_nonneg (by linarith) he.le)]
      nlinarith [mul_le_mul_of_nonneg_right hJ he.le]
    linarith only [mul_le_mul_of_nonneg_left hM (show 0 ≤ 1 + 4 * e by positivity),
      mul_le_mul_of_nonneg_left h₁ hW.le]
  · linarith only [mul_le_mul_of_nonneg_right hJ' he.le,
      mul_le_mul_of_nonneg_right heJ he.le, he]

private lemma stability (hn : 3 ≤ n) {E F : Set (V n)} (hE : IsCompact E)
    (hF : IsCompact F) (hconv : Convex ℝ E) (hEF : E ⊆ F) (hV : 0 < volume.real E)
    {e r ρ J : ℝ} (he : 0 < e) (he' : e ≤ 1 / 100)
    (hJ : 2 * ((n + 3 : ℝ) + 10) ≤ J) (heJ : 2 * J * e ≤ 1)
    (hp : 8 * e < (2⁻¹ : ℝ) ^ n) (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ (1 + e) * r)
    (hrE : volume.real (ball (0 : V n) r) = volume.real E)
    (hρF : volume.real (closedBall (0 : V n) ρ) = volume.real F)
    (hM : volume.real F ≤ (1 + e) * volume.real E)
    (hexp : ∃ᶠ t in 𝓝[>] (0 : ℝ), volume.real (F + t • closedBall 0 ρ) ≤
      volume.real F + t * ((n + e ^ n) * volume.real F)) :
    ∃ c, volume.real (ball c r \ E) ≤
      (8 + 2 * J) * (n * 2 ^ (n - 1) : ℝ) * e * volume.real E := by
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  have hj : 0 < J := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hMF := hV.trans_le (measureReal_mono hEF hF.measure_lt_top.ne)
  let d := e ^ (n - 1) * volume.real F
  have hd : 0 < d := by unfold d; positivity
  have he1 : e ≤ 1 := by linarith
  have hd' : d ≤ e * (e * volume.real F) := by
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one he.le he1 (by omega)) hMF.le
  have hdM := hd'.trans (mul_le_of_le_one_left (mul_nonneg he.le hMF.le) he1)
  obtain ⟨hg, ha, hb, hc, hq⟩ := near_volume_aux he he' hJ (by positivity) heJ hV hM hMF hp hdM
  have hR : volume.real F * ρ + 4 * ρ * (e * volume.real F) ≤
      volume.real E * ((1 + J * e) * ρ) * (1 - (n + 3 : ℝ) * e) := by
    linarith only [mul_le_mul_of_nonneg_right hc hρ.le]
  have heq : (n : ℝ) * volume.real F + e * d = (n + e ^ n) * volume.real F := by
    unfold d
    rw [← mul_assoc e, ← pow_succ', Nat.sub_add_cancel hn']
    ring
  rw [← heq] at hexp
  obtain ⟨c, ht⟩ := projected_tail hn' hE hF hconv hEF hV hρ hρF he he1 hg hd hd' ha hb hR hexp
  have hS : (1 + J * e) * ρ ≤ (1 - 8 * e) * ((1 + 2 * J * e) * r) := by
    linarith only [mul_le_mul_of_nonneg_left hρ' (show 0 ≤ 1 + J * e by positivity),
      mul_le_mul_of_nonneg_right hq hr.le]
  have hs := Real.sqrt_pos_of_pos he
  have hrad := radial_tail hn hF (c := c) hs (Real.sqrt_le_one.mpr he1)
    (by rw [Real.sq_sqrt he.le]; linarith) (S := (1 + 2 * J * e) * r) (by positivity)
    (R := (1 + J * e) * ρ) (by rwa [Real.sq_sqrt he.le]) hMF.le (by
      rw [Real.sq_sqrt he.le]; exact ht)
  rw [Real.sq_sqrt he.le] at hrad
  refine ⟨c, (missing_bound hE hF hEF hr (by positivity) heJ hrE hrad).trans ?_⟩
  have h₂ : volume.real F ≤ 2 * volume.real E := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4 * (n * 2 ^ (n - 1) : ℝ) * e by
    positivity)]

private lemma scaled_growth (hn : 3 ≤ n) {E F : Set (V n)} (hE : IsCompact E)
    (hF : IsCompact F) (hconv : Convex ℝ E) (hEF : E ⊆ F) (hV : 0 < volume.real E)
    {e r J : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 100)
    (hJ : 2 * ((n + 3 : ℝ) + 10) ≤ J) (heJ : 2 * J * e ≤ 1)
    (hp : 8 * e < (2⁻¹ : ℝ) ^ n) (hr : 0 < r)
    (hrE : volume.real (ball (0 : V n) r) = volume.real E)
    (hmiss : 0 < e → ∀ c, (8 + 2 * J) * (n * 2 ^ (n - 1) : ℝ) * e * volume.real E <
      volume.real (ball c r \ E)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), volume.real F + t *
      (((n : ℝ) + if volume.real F / volume.real E ≤ 1 + e then e ^ n else 0) *
        (volume.real F / volume.real E) ^ (1 - (n : ℝ)⁻¹) * (volume.real E / r)) ≤
        volume.real (F + closedBall 0 t) := by
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  let v := volume.real F / volume.real E
  have hMF := hV.trans_le (measureReal_mono hEF hF.measure_lt_top.ne)
  have hv : 1 ≤ v := (one_le_div hV).mpr (measureReal_mono hEF hF.measure_lt_top.ne)
  have hv' : 0 < v := one_pos.trans_le hv
  let ρ := v ^ (n : ℝ)⁻¹ * r
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hm : volume.real (closedBall (0 : V n) ρ) = volume.real F := by
    change (volume _).toReal = _
    rw [Measure.addHaar_closedBall _ _ hρ.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hρ.le _)]
    unfold ρ
    rw [mul_pow, Real.rpow_inv_natCast_pow hv'.le hn'.ne', mul_assoc,
      ← measureReal_def, ← ball_vol _ hr.le, hrE]
    exact div_mul_cancel₀ _ hV.ne'
  let z := if v ≤ 1 + e then e ^ n else 0
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), volume.real F + t * ((n + z) * volume.real F) ≤
      volume.real (F + t • closedBall 0 ρ) := by
    by_cases h : 0 < e ∧ v ≤ 1 + e
    · simp only [z, h.2, ite_true]
      by_contra hbad
      have hρ' : ρ ≤ (1 + e) * r := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_self_of_one_le hv (inv_le_one_of_one_le₀ (by exact_mod_cast hn'))).trans
          h.2) hr.le
      obtain ⟨c, hc⟩ := stability hn hE hF hconv hEF hV h.1 he' hJ heJ hp hr hρ hρ'
        hrE hm ((div_le_iff₀ hV).mp h.2) (by
          rw [Filter.not_eventually] at hbad
          exact hbad.mono fun _ h' ↦ le_of_not_ge h')
      exact (hmiss h.1 c).not_ge hc
    · have hz : z = 0 := by
        unfold z
        split_ifs with h'
        · rw [le_antisymm (not_lt.mp (fun h'' ↦ h ⟨h'', h'⟩)) he, zero_pow hn'.ne']
        · rfl
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hbase := expansion hn' hF (isCompact_closedBall _ _) hMF (hm.symm ▸ hMF)
        (le_of_lt (show 0 < t from ht))
      rw [hm, div_self hMF.ne', Real.one_rpow, mul_one] at hbase
      simpa [hz] using hbase
  have hlim : Tendsto (fun t : ℝ ↦ t / ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const ρ).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht hρ
  filter_upwards [hlim.eventually h₁, self_mem_nhdsWithin] with t ht ht'
  rw [smul_closedBall _ _ hρ.le, smul_zero,
    Real.norm_of_nonneg (div_nonneg (le_of_lt ht') hρ.le), div_mul_cancel₀ _ hρ.ne'] at ht
  refine le_trans (le_of_eq ?_) ht
  change volume.real F + t * ((n + z) * v ^ (1 - (n : ℝ)⁻¹) * (volume.real E / r)) = _
  rw [Real.rpow_sub hv', Real.rpow_one]
  unfold ρ
  have hvM : v * volume.real E = volume.real F := div_mul_cancel₀ _ hV.ne'
  have hvp := Real.rpow_pos_of_pos hv' (n : ℝ)⁻¹
  congr 1
  field_simp
  rw [← hvM]
  ring

/-- In each dimension `n ≥ 3` there is `0 < c ≤ 1` with the following property.
Let `E` be compact convex of volume `V > 0` equal to that of a ball of radius `r > 0`.
Suppose every such ball has volume at least `δ V` outside `E`, with `0 ≤ δ ≤ 1`.
For any compact `F ⊇ E`, write `v = |F|/V`. For all sufficiently small `t > 0`,
adding the closed ball of radius `t` increases the volume of `F` by at least
`t (n + z) v^(1 - 1/n) V/r`, with `z = (c δ)^n` if `v ≤ 1 + c δ`, and `z = 0` otherwise. -/
public theorem exists_growth (hn : 3 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (E : Set (EuclideanSpace ℝ (Fin n))), IsCompact E →
      Convex ℝ E → 0 < volume.real E → ∀ r δ : ℝ, 0 < r → 0 ≤ δ → δ ≤ 1 →
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) = volume.real E →
        (∀ x, δ * volume.real E ≤ volume.real (ball x r \ E)) →
        ∀ F, IsCompact F → E ⊆ F → ∀ᶠ t in 𝓝[>] (0 : ℝ), volume.real F + t *
          (((n : ℝ) + if volume.real F / volume.real E ≤ 1 + c * δ then (c * δ) ^ n else 0) *
            (volume.real F / volume.real E) ^ (1 - (n : ℝ)⁻¹) * (volume.real E / r)) ≤
          volume.real (F + closedBall 0 t) := by
  have hn' : 0 < n := by omega
  let J := 2 * ((n + 3 : ℝ) + 10)
  let K := (8 + 2 * J) * (n * 2 ^ (n - 1) : ℝ)
  have hJ : 0 < J := by unfold J; positivity
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨c, hc, hc'⟩ := exists_between (show (0 : ℝ) <
    min (min (1 / 100) (1 / (2 * J))) (min ((2⁻¹ : ℝ) ^ n / 8) (1 / K)) by positivity)
  simp only [lt_min_iff] at hc'
  refine ⟨c, hc, by linarith [hc'.1.1], ?_⟩
  intro E hE hconv hV r δ hr hδ hδ' hrE hmiss F hF hEF
  have he := mul_le_of_le_one_right hc.le hδ'
  refine scaled_growth hn hE hF hconv hEF hV (mul_nonneg hc.le hδ)
    (he.trans hc'.1.1.le) (J := J) le_rfl ?_ ?_ hr hrE ?_
  · linarith only [(lt_div_iff₀ (show 0 < 2 * J by positivity)).mp (he.trans_lt hc'.1.2)]
  · linarith only [(lt_div_iff₀ (show (0 : ℝ) < 8 by norm_num)).mp (he.trans_lt hc'.2.1)]
  · intro hpos x
    have hδ0 : 0 < δ := lt_of_le_of_ne hδ (by
      intro h; rw [← h, mul_zero] at hpos; exact hpos.ne rfl)
    have hk := (lt_div_iff₀ hK).mp hc'.2.2
    apply lt_of_lt_of_le _ (hmiss x)
    apply mul_lt_mul_of_pos_right _ hV
    change K * (c * δ) < δ
    linarith only [mul_lt_mul_of_pos_right hk hδ0]

end MathlibExt.Analysis.AsymmetricCapacity
