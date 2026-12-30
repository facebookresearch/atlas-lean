/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.EntireHeatThreshold.Levels
import MathlibExt.Analysis.PDE.EntireHeatThreshold.Planes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iteration of the Gaussian dissipation bound

For a normalized solution the dissipation on any fixed window about `-log k` initially
grows at most as `k^(α/2)`. If an exponent `m` works on every such window, use a window
enlarged by three units to get the exponent `m/p`. At the center the normalized value
forces a fixed positive growth exponent, so finitely many iterations suffice.
-/

noncomputable section

open Metric Filter Topology MeasureTheory Set
open MathlibExt.Analysis.PDE.HeatKernel

namespace MathlibExt.Analysis.PDE.EntireHeatThreshold

variable {N : ℕ} {p α m M : ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
local notation "X" => EuclideanSpace ℝ (Fin N)
local notation "Z" => EuclideanSpace ℝ (Fin N) × ℝ

private def window (N : ℕ) (k R : ℝ) := strip N (-Real.log k - R) (-Real.log k + R)

private def cost (α : ℝ) (u : Z → ℝ) (k R : ℝ) :=
  ∫ z in window N k R, weighted (speedSq (profile α u k)) z

private def Growth (α : ℝ) (u : Z → ℝ) (m : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ A > (0 : ℝ), ∀ᶠ k : ℝ in atTop, cost α u k R ≤ A * k ^ m

private structure Normalized (α p M : ℝ) (u : Z → ℝ) : Prop where
  sol : Solution p u
  hp : 1 < p
  ha : 0 < α
  relation : α * (p - 1) = 2
  sub : p * (N - 2 : ℝ) < N + 2
  dim : (N : ℝ) < 2 * α + 2
  bound : 0 < M
  control : ∀ z, u z ≤ M ∧ ‖fderiv ℝ u z‖ ≤ M ∧ ‖spatial (spatial u) z‖ ≤ M
  origin : u 0 = 1

private lemma Normalized.upper (h : Normalized α p M u) (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ k > (0 : ℝ), ∀ z : Z, -Real.log k - R - 2 ≤ z.2 →
      profile α u k z ≤ B * k ^ (α / 2) := by
  have ha := h.ha
  have hm := h.bound
  refine ⟨Real.exp ((R + 2) / 2 * α) * M, by positivity, ?_⟩
  intro k hk z hz
  have hle : Real.exp (-z.2 / 2) ^ α ≤ Real.exp ((R + 2) / 2 * α) * k ^ (α / 2) := by
    rw [← Real.exp_mul, Real.rpow_def_of_pos hk, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hz ha.le]
  unfold profile
  dsimp only
  rw [mul_right_comm _ M]
  exact mul_le_mul hle (h.control _).1 (h.sol.nonneg _) (by positivity)

private lemma Normalized.initial (h : Normalized α p M u) : Growth α u (α / 2) := by
  intro R hR
  obtain ⟨A, hA, hw⟩ := profile_windows h.sol h.hp h.ha h.relation h.bound h.control
  obtain ⟨B, hB, hb⟩ := h.upper R
  refine ⟨2 + B * A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  let a := -Real.log k - R
  let d := -Real.log k + R
  let w := profile α u k
  let S := strip N (a - 2) a
  obtain ⟨_, hn, hi⟩ := hw k
  obtain ⟨_, h₁, h₂, _⟩ := hi (a - 2) a (by linarith)
  obtain ⟨_, _, _, hm, hD⟩ := hi a d (by unfold a d; linarith)
  have hk' := zero_lt_one.trans_le hk
  have ha := h.ha
  have hp := zero_lt_one.trans h.hp
  have hq : (∫ z in S, weighted (fun z => w z ^ (p + 1)) z) ≤
      B * k ^ (α / 2) * ∫ z in S, weighted (fun z => w z ^ p) z := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on h₂ (h₁.const_mul _) (MeasurableSet.univ.prod measurableSet_Icc) ?_
    intro z hz
    have hn' : 0 ≤ w z := hn z
    change heatKernel X 1 z.1 * w z ^ (p + 1) ≤ B * k ^ (α / 2) * (heatKernel X 1 z.1 * w z ^ p)
    rw [Real.rpow_add_of_nonneg hn' hp.le zero_le_one, Real.rpow_one, ← mul_assoc,
      mul_comm (B * _)]
    exact mul_le_mul_of_nonneg_left (hb k hk' z hz.2.1)
      (mul_nonneg (heatKernel_pos zero_lt_one _).le (Real.rpow_nonneg hn' _))
  apply hD.trans
  apply (add_le_add le_rfl (hq.trans (mul_le_mul_of_nonneg_left hm (by positivity)))).trans
  nlinarith [Real.one_le_rpow hk (by positivity : 0 ≤ α / 2)]

private lemma tail_kernel (N : ℕ) (q : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ x : EuclideanSpace ℝ (Fin N), Real.log k < ‖x‖ →
      heatKernel _ 1 x * k ^ q ≤ heatKernel _ 2 x := by
  let c := fun t : ℝ => (4 * Real.pi * t) ^ (-(N : ℝ) / 2)
  have hc (t : ℝ) (ht : 0 < t) : 0 < c t := by unfold c; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (c 1 / c 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8 * (q + 1)))] with k hk hkc hl
  intro x hx
  have hk0 := zero_lt_one.trans_le hk
  have h₁ := (div_le_iff₀ (hc 2 (by norm_num))).mp hkc
  have h₂ : k * (Real.exp (-‖x‖ ^ 2 / (4 * 1)) * k ^ q) ≤ Real.exp (-‖x‖ ^ 2 / (4 * 2)) := by
    rw [Real.rpow_def_of_pos hk0, ← Real.exp_add]
    conv_lhs => lhs; rw [← Real.exp_log hk0]
    rw [← Real.exp_add, Real.exp_le_exp]
    have hlog := Real.log_nonneg hk
    nlinarith [mul_le_mul_of_nonneg_right hl hlog, (sq_le_sq₀ hlog (norm_nonneg _)).mpr hx.le]
  simp only [heatKernel, finrank_euclideanSpace_fin]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity :
    0 ≤ Real.exp (-‖x‖ ^ 2 / (4 * 1)) * k ^ q)).trans ?_
  rw [mul_comm k, mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (hc 2 (by norm_num)).le

private lemma Normalized.tail (h : Normalized α p M u) (R : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ z ∈ strip N (-Real.log k - R - 2) (-Real.log k - R),
      Real.log k < ‖z.1‖ →
        weighted (fun z => profile α u k z ^ (p + 1)) z ≤ heatKernel X 2 z.1 := by
  obtain ⟨B, _, hb⟩ := h.upper R
  filter_upwards [tail_kernel N ((1 + α / 2) * (p + 1)), eventually_ge_atTop B,
    eventually_gt_atTop (0 : ℝ)] with k ht hk hk0
  intro z hz hz'
  apply le_trans _ (ht _ hz')
  apply mul_le_mul_of_nonneg_left _ (heatKernel_pos zero_lt_one _).le
  rw [Real.rpow_mul hk0.le, Real.rpow_add hk0, Real.rpow_one]
  have hp := h.hp
  exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) (h.sol.nonneg _))
    ((hb k hk0 z hz.2.1).trans (mul_le_mul_of_nonneg_right hk (by positivity))) (by linarith)

private lemma radius_small (ha : 0 < α) (hm : 0 < m) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ k : ℝ in atTop, C * (k ^ m) ^ (-α⁻¹) ≤ 1 ∧
      Real.log k * (C * (k ^ m) ^ (-α⁻¹)) ≤ 1 := by
  have he : 0 < m * α⁻¹ := by positivity
  have h₁ := (tendsto_rpow_atTop he).eventually (eventually_ge_atTop C)
  have h₂ := ((isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero).eventually_le_const
    (show 0 < 1 / C by positivity)
  filter_upwards [h₁, h₂, eventually_gt_atTop (0 : ℝ)] with k hk hlog hk0
  rw [Real.rpow_neg (by positivity), ← Real.rpow_mul hk0.le, ← div_eq_mul_inv]
  constructor
  · exact (div_le_one (by positivity)).mpr hk
  · rw [← mul_div_assoc, mul_comm (Real.log k), mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hlog hc.le).trans (by field_simp; exact le_rfl)

private lemma Normalized.improve (h : Normalized α p M u) (hm : 0 < m) (hg : Growth α u m) :
    Growth α u (m / p) := by
  intro R hR
  have hp := zero_lt_one.trans h.hp
  have ht := div_pos hm hp
  obtain ⟨A, hA, hw⟩ := profile_windows h.sol h.hp h.ha h.relation h.bound h.control
  obtain ⟨C, c, hC, hc, hl⟩ := high_point_dissipation h.ha h.dim
    (h.sol.zoomCompact h.hp h.relation) (noSteady_subcritical h.hp h.sub)
    (fun k => (hw k).1) (fun k => (hw k).2.1) ht
  obtain ⟨B, hB, hlevel⟩ := weighted_levels (N := N) h.hp h.ha h.relation hC hc
  obtain ⟨D, hD, hprev⟩ := hg (R + 3) (by linarith)
  refine ⟨4 + A + B * D, by positivity, ?_⟩
  filter_upwards [hl, hprev, radius_small h.ha ht hC, h.tail R,
    eventually_ge_atTop (1 : ℝ)] with k hk hprev' hrad htail hk1
  have hk0 := zero_lt_one.trans_le hk1
  let a := -Real.log k - R
  let d := -Real.log k + R
  let T := k ^ (m / p)
  have hT : 0 < T := by unfold T; positivity
  let w := profile α u k
  let U := window N k (R + 3)
  obtain ⟨hreg, hn, hi⟩ := hw k
  obtain ⟨_, _, _, hmass, hcost⟩ := hi a d (by unfold a d; linarith)
  obtain ⟨_, h₁, h₂, _⟩ := hi (a - 2) a (by linarith)
  have hU : strip N (a - 3) (a + 1) ⊆ U := by
    apply Set.prod_mono Subset.rfl
    apply Icc_subset_Icc <;> unfold a <;> linarith
  have hbig := (hi (-Real.log k - (R + 3)) (-Real.log k + (R + 3)) (by linarith)).1
  have hJ := hlevel w hreg.continuous hn a (Real.log k) T (Real.log_nonneg hk1) hT hrad.1 hrad.2
    U hU hbig h₁ h₂ htail hk
  have hscale : T ^ (1 - p) * k ^ m = T := by
    unfold T
    rw [← Real.rpow_mul hk0.le, ← Real.rpow_add hk0]
    congr 1
    field_simp
    ring
  have hstep : B * T ^ (1 - p) * cost α u k (R + 3) ≤ B * D * T := calc
    _ ≤ B * T ^ (1 - p) * (D * k ^ m) := mul_le_mul_of_nonneg_left hprev' (by positivity)
    _ = B * D * (T ^ (1 - p) * k ^ m) := by ring
    _ = _ := by rw [hscale]
  have h₂' := hJ.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hmass hT.le)) hstep)
  apply hcost.trans
  apply (add_le_add le_rfl h₂').trans
  change 2 + (2 + T * A + B * D * T) ≤ (4 + A + B * D) * T
  nlinarith [show 1 ≤ T from Real.one_le_rpow hk1 ht.le]

private lemma cost_lower {w : Z → ℝ} {s r : ℝ} (hr : r ≤ 1)
    (hi : IntegrableOn (weighted (speedSq w)) (strip N (s - 1) (s + 1))) (hr0 : 0 ≤ r) :
    (4 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-1 / 4) * dissipation w (0, s) r ≤
      ∫ z in strip N (s - 1) (s + 1), weighted (speedSq w) z := by
  let K := cylinder ((0, s) : Z) r
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hs : K ⊆ strip N (s - 1) (s + 1) := Set.prod_mono (subset_univ _)
    (Icc_subset_Icc (by dsimp; nlinarith) (by dsimp; nlinarith))
  have hn (z) : 0 ≤ weighted (speedSq w) z :=
    mul_nonneg (heatKernel_pos zero_lt_one _).le (sq_nonneg _)
  apply le_trans _ (setIntegral_mono_set hi (Eventually.of_forall hn)
    (Eventually.of_forall fun _ => @hs _))
  unfold dissipation
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg _ (hi.mono_set hs)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hnorm : ‖z.1‖ ≤ r := by simpa using mem_closedBall.mp hz.1
    change _ * speedSq w z ≤ heatKernel X 1 z.1 * speedSq w z
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simp only [heatKernel, finrank_euclideanSpace_fin, mul_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [norm_nonneg z.1])) (by positivity)
  · exact Eventually.of_forall fun z => mul_nonneg (by positivity) (sq_nonneg _)

private lemma Normalized.lower (h : Normalized α p M u) :
    ∃ B > (0 : ℝ), ∀ᶠ k : ℝ in atTop, B * k ^ ((2 * α + 2 - N) / 2) ≤ cost α u k 1 := by
  have ha := h.ha
  obtain ⟨A, _, hw⟩ := profile_windows h.sol h.hp h.ha h.relation h.bound h.control
  obtain ⟨C, c, hC, hc, hl⟩ := high_point_dissipation h.ha h.dim
    (h.sol.zoomCompact h.hp h.relation) (noSteady_subcritical h.hp h.sub)
    (fun k => (hw k).1) (fun k => (hw k).2.1) (ε := α / 2) (by positivity)
  let D := (4 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-1 / 4)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * c, by positivity, ?_⟩
  filter_upwards [hl, radius_small ha (show 0 < α / 2 by positivity) hC,
    eventually_ge_atTop (1 : ℝ)] with k hk hr hk1
  have hk0 := zero_lt_one.trans_le hk1
  let a := -Real.log k
  let w := profile α u k
  have heq : w (0, a) = k ^ (α / 2) := by
    have ht : Real.exp (-a / 2) ^ 2 = k := by
      unfold a
      rw [sq, ← Real.exp_add, show - -Real.log k / 2 + - -Real.log k / 2 = Real.log k by ring,
        Real.exp_log hk0]
    change Real.exp (-a / 2) ^ α * u (Real.exp (-a / 2) • 0, k - Real.exp (-a / 2) ^ 2) = _
    rw [ht, sub_self, smul_zero, show ((0, 0) : Z) = 0 from rfl, h.origin, mul_one,
      ← Real.exp_mul, Real.rpow_def_of_pos hk0]
    unfold a
    congr 1
    ring
  have hcost := hk _ le_rfl (0, a) (by simpa using Real.log_nonneg hk1) heq.ge
  rw [← Real.rpow_mul hk0.le, show α / 2 * ((2 * α + 2 - N) / α) =
    (2 * α + 2 - N) / 2 by field_simp] at hcost
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hcost hD.le).trans
    (cost_lower hr.1 ((hw k).2.2 (a - 1) (a + 1) (by linarith)).1 (by positivity))

private lemma Normalized.contradiction (h : Normalized α p M u) : False := by
  have hp := h.hp
  have ha := h.ha
  have hsub := h.dim
  have hi (n : ℕ) : Growth α u (α / 2 * p⁻¹ ^ n) := by
    induction n with
    | zero => simpa using h.initial
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← div_eq_mul_inv]
      have hp0 := zero_lt_one.trans hp
      exact h.improve (by positivity) ih
  let r := (2 * α + 2 - N) / 2
  have hr : 0 < r := by unfold r; linarith
  have hp0 := zero_lt_one.trans hp
  have ht : Tendsto (fun n : ℕ => α / 2 * p⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := α / 2)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp))
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hr).exists
  let m := α / 2 * p⁻¹ ^ n
  obtain ⟨A, hA, upper⟩ := hi n 1 le_rfl
  obtain ⟨B, hB, lower⟩ := h.lower
  have hpow := tendsto_rpow_atTop (show 0 < r - m from sub_pos.mpr hn)
  obtain ⟨k, hk, hu, hl, hgt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (upper.and (lower.and (hpow.eventually (eventually_gt_atTop (A / B)))))).exists
  have hle : B * k ^ r ≤ A * k ^ m := hl.trans hu
  rw [Real.rpow_sub hk, lt_div_iff₀ (by positivity), div_mul_eq_mul_div,
    div_lt_iff₀ hB, mul_comm _ B] at hgt
  exact hgt.not_ge hle

/-- A positive jointly `C²` entire solution of `u_t - Δu = u^p` with `p > 1` requires
`N + 2 ≤ p (N - 2)`, without a boundedness or growth hypothesis. -/
public theorem necessary_exponent (hp : 1 < p) (hu : ContDiff ℝ 2 u) (hn : ∀ z, 0 < u z)
    (he : ∀ z, heatOp u z = u z ^ p) : (N : ℝ) + 2 ≤ p * ((N : ℝ) - 2) := by
  by_contra! hs
  let α := 2 / (p - 1)
  have hpos : 0 < p - 1 := by linarith
  have ha : 0 < α := by unfold α; positivity
  have hα : α * (p - 1) = 2 := div_mul_cancel₀ _ hpos.ne'
  have hd : (N : ℝ) < 2 * α + 2 := by
    nlinarith [mul_lt_mul_of_pos_right hs ha, congrArg (fun x : ℝ => x * N) hα]
  obtain ⟨v, hv, hv0, hB, D, hD, hC⟩ := bounded_solution hp hα hu hn he
  let M := 2 ^ α + D
  have hnorm : Normalized α p M v := by
    refine ⟨hv, hp, ha, hα, hs, hd, by unfold M; positivity, ?_, hv0⟩
    intro z
    have hle : D ≤ M := le_add_of_nonneg_left (by positivity)
    exact ⟨(hB z).trans (le_add_of_nonneg_right hD.le), (hC z).1.trans hle, (hC z).2.trans hle⟩
  exact hnorm.contradiction

end MathlibExt.Analysis.PDE.EntireHeatThreshold
