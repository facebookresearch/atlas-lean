/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Dissipation near a high point of a backward similarity profile

The power `α` is the exponent for spatial scaling. We compare a magnification of the
similarity profile with a physical magnification of the original field. A nonzero time
oscillation of a limit already forces dissipation, by integration along time segments.
Only convergence of the values, not of their derivatives, is needed in this argument.
-/

noncomputable section

open Filter Topology Set Metric MeasureTheory Laplacian

namespace MathlibExt.Analysis.PDE.EntireHeatThreshold

variable {N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin N)
local notation "Z" => EuclideanSpace ℝ (Fin N) × ℝ

/-- At `(y,s)` the zoom takes the value `d^α u(q₁ + d y, q₂ + d² s)`. -/
@[expose] public def zoom (α : ℝ) (u : Z → ℝ) (q : Z) (d : ℝ) (z : Z) : ℝ :=
  d ^ α * u (q.1 + d • z.1, q.2 + d ^ 2 * z.2)

/-- For `a = exp(-s/2)`, the backward profile at `(y,s)` is `a^α u(a y, k - a²)`. -/
@[expose] public def profile (α : ℝ) (u : Z → ℝ) (k : ℝ) (z : Z) : ℝ :=
  let a := Real.exp (-z.2 / 2)
  a ^ α * u (a • z.1, k - a ^ 2)

/-- Closed spatial ball about the space coordinate of `q` times the closed time interval
about its time coordinate of half-length `R²`. -/
@[expose] public def cylinder (q : Z) (R : ℝ) : Set Z :=
  closedBall q.1 R ×ˢ Icc (q.2 - R ^ 2) (q.2 + R ^ 2)

/-- The integral of the squared time derivative of `w` over the cylinder of radius `R` at `q`. -/
@[expose] public def dissipation (w : Z → ℝ) (q : Z) (R : ℝ) : ℝ :=
  ∫ z in cylinder q R, deriv (fun t => w (z.1, t)) z.2 ^ 2

/-- Compactness input for `u` at spatial exponent `α`. Given centers and positive scales
whose zooms are eventually locally bounded above by a common `M`, a subsequence converges
locally to a nonnegative field `v` bounded by `M` with a `C²` spatial slice at time zero.
For every `x`, `deriv (t ↦ v(x,t)) 0` minus the spatial Laplacian at `(x,0)` equals `v(x,0)^p`.
The condition does not separately require time differentiability. -/
@[expose] public def ZoomCompact (α p : ℝ) (u : Z → ℝ) : Prop :=
  ∀ (q : ℕ → Z) (d : ℕ → ℝ), (∀ i, 0 < d i) → ∀ M : ℝ,
    (∀ z : Z, ∀ᶠ a in (atTop : Filter ℕ) ×ˢ 𝓝 z, zoom α u (q a.1) (d a.1) a.2 ≤ M) →
    ∃ (φ : ℕ → ℕ) (v : Z → ℝ), StrictMono φ ∧
      (∀ z : Z, Tendsto (fun a : ℕ × Z => zoom α u (q (φ a.1)) (d (φ a.1)) a.2)
        (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
      (∀ z, 0 ≤ v z ∧ v z ≤ M) ∧ ContDiff ℝ 2 (fun x => v (x, 0)) ∧
      ∀ x, deriv (fun t => v (x, t)) 0 - Δ (fun y => v (y, 0)) x = v (x, 0) ^ p

/-- Exclusion of bounded, nonnegative, entire `C²` solutions of `-Δv = v^p` with `v 0 = 1`. -/
@[expose] public def NoSteady (N : ℕ) (p : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 2 v → v 0 = 1 →
    (∀ x, 0 ≤ v x) → (∃ M, ∀ x, v x ≤ M) → (∀ x, -Δ v x = v x ^ p) → False

variable {α p : ℝ} {u w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

private def gauge (q z : Z) : ℝ := max (dist z.1 q.1) (Real.sqrt (dist z.2 q.2))

private lemma gauge_mem {q z : Z} {R : ℝ} (hR : 0 ≤ R) :
    gauge q z ≤ R ↔ z ∈ cylinder q R := by
  simp only [gauge, max_le_iff, Real.sqrt_le_iff, hR, true_and, Real.dist_eq, abs_le,
    cylinder, mem_prod, mem_closedBall, mem_Icc]
  exact and_congr_right fun _ => and_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith)

private lemma gauge_triangle (q x z : Z) : gauge q z ≤ gauge q x + gauge x z := by
  have ha : 0 ≤ gauge q x := le_max_of_le_left dist_nonneg
  have hb : 0 ≤ gauge x z := le_max_of_le_left dist_nonneg
  have h₁ : dist x.2 q.2 ≤ gauge q x ^ 2 := (Real.sqrt_le_iff.mp (le_max_right _ _)).2
  have h₂ : dist z.2 x.2 ≤ gauge x z ^ 2 := (Real.sqrt_le_iff.mp (le_max_right _ _)).2
  refine max_le ?_ (Real.sqrt_le_iff.mpr ⟨add_nonneg ha hb, ?_⟩)
  · apply (dist_triangle z.1 x.1 q.1).trans
    rw [add_comm]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · nlinarith [dist_triangle z.2 x.2 q.2, mul_nonneg ha hb]

private lemma zoom_mem (q z : Z) {d J : ℝ} (hd : 0 < d) (hz : z ∈ cylinder 0 J) :
    (q.1 + d • z.1, q.2 + d ^ 2 * z.2) ∈ cylinder q (J * d) := by
  simp only [cylinder, mem_prod, mem_closedBall, mem_Icc, Prod.fst_zero, Prod.snd_zero,
    dist_zero_right, zero_sub, zero_add] at hz
  refine ⟨mem_closedBall.mpr ?_, ?_, ?_⟩
  · rw [dist_eq_norm_sub, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hz.1 hd.le
  · nlinarith only [mul_le_mul_of_nonneg_left hz.2.1 (sq_nonneg d)]
  · nlinarith only [mul_le_mul_of_nonneg_left hz.2.2 (sq_nonneg d)]

/-- Given positive `α`, `J` and `H` and a continuous nonnegative field with `w q ≥ H`,
find a center `x` and a scale `0 < d ≤ H^(-1/α)` so the zoom has value one at zero and is
at most `2^α` in the cylinder of radius `J`. The center and its cylinder of radius `Jd`
stay in the original cylinder of radius `2J H^(-1/α)` at `q`. -/
public theorem select_zoom (ha : 0 < α) (hw : Continuous w) (hn : ∀ z, 0 ≤ w z)
    {q : Z} {J H : ℝ} (hJ : 0 < J) (hH : 0 < H) (hh : H ≤ w q) :
    let D := H ^ (-α⁻¹)
    ∃ (x : Z) (d : ℝ), 0 < d ∧ d ≤ D ∧ x ∈ cylinder q (2 * J * D) ∧
      cylinder x (J * d) ⊆ cylinder q (2 * J * D) ∧ zoom α w x d 0 = 1 ∧
      ∀ z ∈ cylinder 0 J, zoom α w x d z ≤ 2 ^ α := by
  intro D
  have hD : 0 < D := Real.rpow_pos_of_pos hH _
  let R := 2 * J * D
  have hR : 0 < R := by unfold R; positivity
  let M := fun z => w z ^ α⁻¹
  have hM : Continuous M := hw.rpow_const fun _ => Or.inr (by positivity)
  have hg : Continuous (gauge q) := by unfold gauge; fun_prop
  have hq : q ∈ cylinder q R := (gauge_mem hR.le).mp (by simpa [gauge] using hR.le)
  have compact : IsCompact (cylinder q R) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨x, hx, hmax⟩ := compact.exists_isMaxOn ⟨q, hq⟩
    ((((continuous_const (y := R)).sub hg).mul hM).continuousOn)
  have hqM : 1 ≤ D * M q := by
    unfold D M
    rw [Real.rpow_neg hH.le, inv_mul_eq_div, one_le_div (by positivity)]
    exact Real.rpow_le_rpow hH.le hh (by positivity)
  have hmx : 2 * J ≤ (R - gauge q x) * M x := calc
    _ ≤ 2 * J * (D * M q) := le_mul_of_one_le_right (by positivity) hqM
    _ = (R - gauge q q) * M q := by simp [R, gauge, mul_assoc]
    _ ≤ _ := hmax hq
  have hgx : 0 ≤ gauge q x := le_max_of_le_left dist_nonneg
  have hMx : 0 < M x := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hmx)
    (sub_nonneg.mpr ((gauge_mem hR.le).mpr hx))
  let d := (M x)⁻¹
  have hd : 0 < d := inv_pos.mpr hMx
  have margin : 2 * J * d ≤ R - gauge q x := by
    rw [show d = (M x)⁻¹ from rfl, ← div_eq_mul_inv]
    exact (div_le_iff₀ hMx).mpr hmx
  have hle : d ≤ D := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * J by positivity)
    exact margin.trans (sub_le_self _ hgx)
  have hnear : ∀ z ∈ cylinder x (J * d), gauge q z ≤ gauge q x + J * d := fun z hz =>
    (gauge_triangle q x z).trans (add_le_add le_rfl ((gauge_mem (by positivity)).mpr hz))
  have hi : cylinder x (J * d) ⊆ cylinder q R := by
    intro z hz
    exact (gauge_mem hR.le).mp (by nlinarith [hnear z hz])
  have heq : ∀ z, d ^ α * w z = (d * M z) ^ α := by
    intro z
    rw [Real.mul_rpow hd.le (show 0 ≤ M z from Real.rpow_nonneg (hn z) _)]
    rw [show M z = w z ^ α⁻¹ from rfl, Real.rpow_inv_rpow (hn z) ha.ne']
  refine ⟨x, d, hd, hle, hx, hi, ?_, ?_⟩
  · simp [zoom, heq, d, hMx.ne']
  intro z hz
  let a : Z := (x.1 + d • z.1, x.2 + d ^ 2 * z.2)
  have haz : a ∈ cylinder x (J * d) := zoom_mem _ _ hd hz
  have hdist := hnear a haz
  have hcomp : (R - gauge q a) * M a ≤ (R - gauge q x) * M x := hmax (hi haz)
  have hMa : 0 ≤ M a := Real.rpow_nonneg (hn a) _
  change d ^ α * w a ≤ _
  rw [heq]
  apply Real.rpow_le_rpow (mul_nonneg hd.le hMa) _ ha.le
  change (M x)⁻¹ * M a ≤ _
  rw [inv_mul_eq_div, div_le_iff₀ hMx]
  apply le_of_mul_le_mul_left _ (show 0 < R - gauge q x from
    lt_of_lt_of_le (by positivity) margin)
  nlinarith only [hcomp, mul_le_mul_of_nonneg_right
    (show R - gauge q x ≤ 2 * (R - gauge q a) by linarith) hMa]

private def center (k : ℝ) (x : Z) : Z :=
  (Real.exp (-x.2 / 2) • x.1, k - Real.exp (-x.2 / 2) ^ 2)

private def ratio (d t : ℝ) : ℝ := Real.exp (-(d ^ 2 * t) / 2)

private def shift (d t : ℝ) (y : X) : X :=
  (-t / 2 * dslope Real.exp 0 (-(d ^ 2 * t) / 2)) • y

private def forward (d : ℝ) (y : X) (z : Z) : Z :=
  (ratio d z.2 • z.1 + shift d z.2 y, z.2 * dslope Real.exp 0 (-(d ^ 2 * z.2)))

private def backward (d : ℝ) (y : X) (z : Z) : Z :=
  let t := z.2 * dslope Real.log 1 (1 - d ^ 2 * z.2)
  ((ratio d t)⁻¹ • (z.1 - shift d t y), t)

private lemma zoom_profile (k : ℝ) (x z : Z) {d : ℝ} (hd : 0 < d) :
    zoom α (profile α u k) x d z = ratio d z.2 ^ α *
      zoom α u (center k x) (Real.exp (-x.2 / 2) * d) (forward d (d • x.1) z) := by
  let a := Real.exp (-x.2 / 2)
  let r := ratio d z.2
  have ha : 0 < a := Real.exp_pos _
  have hr : 0 < r := Real.exp_pos _
  have ht : Real.exp (-(x.2 + d ^ 2 * z.2) / 2) = a * r := by
    unfold a r ratio
    rw [← Real.exp_add]
    congr 1
    ring
  have he : ∀ t : ℝ, t * dslope Real.exp 0 t = Real.exp t - 1 := by
    intro t
    simpa only [smul_eq_mul, sub_zero, Real.exp_zero] using sub_smul_dslope Real.exp 0 t
  have hs : d • shift d z.2 (d • x.1) = (r - 1) • x.1 := by
    unfold shift
    rw [smul_smul, smul_smul, show r - 1 = _ from (he (-(d ^ 2 * z.2) / 2)).symm]
    congr 1
    ring
  have h₁ : a • x.1 + (a * d) • (forward d (d • x.1) z).1 =
      (a * r) • (x.1 + d • z.1) := by
    change a • x.1 + (a * d) • (r • z.1 + shift d z.2 (d • x.1)) = _
    rw [mul_smul, smul_add d, hs]
    module
  have h₂ : k - a ^ 2 + (a * d) ^ 2 * (forward d (d • x.1) z).2 = k - (a * r) ^ 2 := by
    have hr₂ : r ^ 2 = Real.exp (-(d ^ 2 * z.2)) := by
      unfold r ratio
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    change k - a ^ 2 + (a * d) ^ 2 * (z.2 * dslope Real.exp 0 (-(d ^ 2 * z.2))) = _
    rw [mul_pow a r, hr₂, sub_eq_iff_eq_add.mp (he (-(d ^ 2 * z.2))).symm]
    ring
  change d ^ α * (Real.exp (-(x.2 + d ^ 2 * z.2) / 2) ^ α *
      u (Real.exp (-(x.2 + d ^ 2 * z.2) / 2) • (x.1 + d • z.1),
        k - Real.exp (-(x.2 + d ^ 2 * z.2) / 2) ^ 2)) =
    r ^ α * ((a * d) ^ α * u (a • x.1 + (a * d) • (forward d (d • x.1) z).1,
      k - a ^ 2 + (a * d) ^ 2 * (forward d (d • x.1) z).2))
  rw [ht, h₁, h₂, Real.mul_rpow ha.le hr.le, Real.mul_rpow ha.le hd.le]
  ring

private lemma forward_backward {d : ℝ} (y : X) (z : Z) (hd : 0 < d)
    (hz : 0 < 1 - d ^ 2 * z.2) : forward d y (backward d y z) = z := by
  let t := z.2 * dslope Real.log 1 (1 - d ^ 2 * z.2)
  have ht : -(d ^ 2 * t) = Real.log (1 - d ^ 2 * z.2) := by
    have h := sub_smul_dslope Real.log 1 (1 - d ^ 2 * z.2)
    rw [smul_eq_mul, Real.log_one, sub_zero] at h
    unfold t
    rw [← h]
    ring
  apply Prod.ext
  · change ratio d t • ((ratio d t)⁻¹ • (z.1 - shift d t y)) + shift d t y = z.1
    rw [smul_inv_smul₀ (show ratio d t ≠ 0 from (Real.exp_pos _).ne'), sub_add_cancel]
  · change t * dslope Real.exp 0 (-(d ^ 2 * t)) = z.2
    have h := sub_smul_dslope Real.exp 0 (-(d ^ 2 * t))
    rw [smul_eq_mul, sub_zero, Real.exp_zero, ht, Real.exp_log hz] at h
    rw [ht]
    apply mul_left_cancel₀ (show d ^ 2 ≠ 0 by positivity)
    rw [← mul_assoc, show d ^ 2 * t = -Real.log (1 - d ^ 2 * z.2) by linarith, neg_mul, h]
    ring

private lemma change_limit {ι : Type} {l : Filter ι} {d : ι → ℝ} {y : ι → X} {z : ι → Z}
    {a : Z} (hd : Tendsto d l (𝓝 0)) (hy : Tendsto y l (𝓝 0)) (hz : Tendsto z l (𝓝 a)) :
    Tendsto (fun i => forward (d i) (y i) (z i)) l (𝓝 a) ∧
    Tendsto (fun i => backward (d i) (y i) (z i)) l (𝓝 a) := by
  have expSlope : Tendsto (dslope Real.exp 0) (𝓝 0) (𝓝 1) := by
    simpa only [dslope_same, Real.deriv_exp, Real.exp_zero] using
      (continuousAt_dslope_same.mpr (Real.differentiableAt_exp (x := 0))).tendsto
  have logSlope : Tendsto (dslope Real.log 1) (𝓝 1) (𝓝 1) := by
    simpa only [dslope_same, Real.deriv_log, inv_one] using
      (continuousAt_dslope_same.mpr (Real.differentiableAt_log (by norm_num : (1 : ℝ) ≠ 0))).tendsto
  have arg {t : ι → ℝ} {b : ℝ} (ht : Tendsto t l (𝓝 b)) :
      Tendsto (fun i => -(d i ^ 2 * t i)) l (𝓝 0) := by
    simpa using ((hd.pow 2).mul ht).neg
  have moves {t : ι → ℝ} {b : ℝ} (ht : Tendsto t l (𝓝 b)) :
      Tendsto (fun i => ratio (d i) (t i)) l (𝓝 1) ∧
      Tendsto (fun i => shift (d i) (t i) (y i)) l (𝓝 0) := by
    have h : Tendsto (fun i => -(d i ^ 2 * t i) / 2) l (𝓝 0) := by
      simpa using (arg ht).div_const 2
    exact ⟨by simpa [ratio] using h.rexp,
      by simpa [shift, Function.comp_def] using
        (((ht.neg.div_const 2).mul (expSlope.comp h)).smul hy)⟩
  obtain ⟨hr, hs⟩ := moves hz.snd_nhds
  have ht : Tendsto (fun i => (z i).2 * dslope Real.log 1 (1 - d i ^ 2 * (z i).2)) l
      (𝓝 a.2) := by
    have h : Tendsto (fun i => 1 - d i ^ 2 * (z i).2) l (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((hd.pow 2).mul hz.snd_nhds)
    simpa [Function.comp_def] using hz.snd_nhds.mul (logSlope.comp h)
  obtain ⟨hr', hs'⟩ := moves ht
  constructor
  · simpa [forward, Function.comp_def] using
      ((hr.smul hz.fst_nhds).add hs).prodMk_nhds (hz.snd_nhds.mul (expSlope.comp (arg hz.snd_nhds)))
  · simpa [backward] using ((hr'.inv₀ one_ne_zero).smul (hz.fst_nhds.sub hs')).prodMk_nhds ht

private lemma moving_compact (hc : ZoomCompact α p u) {k d J : ℕ → ℝ} {x : ℕ → Z}
    (hd : ∀ i, 0 < d i) (hd0 : Tendsto d atTop (𝓝 0))
    (hx : Tendsto (fun i => d i • (x i).1) atTop (𝓝 0)) (hj : Tendsto J atTop atTop)
    (hb : ∀ i, ∀ z ∈ cylinder (0 : Z) (J i),
      zoom α (profile α u (k i)) (x i) (d i) z ≤ 2 ^ α) :
    ∃ (φ : ℕ → ℕ) (v : Z → ℝ), StrictMono φ ∧
      (∀ z : Z, Tendsto (fun a : ℕ × Z =>
        zoom α (profile α u (k (φ a.1))) (x (φ a.1)) (d (φ a.1)) a.2)
        (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
      (∀ z, 0 ≤ v z ∧ v z ≤ 2 * 2 ^ α) ∧ ContDiff ℝ 2 (fun x => v (x, 0)) ∧
      ∀ x, deriv (fun t => v (x, t)) 0 - Δ (fun y => v (y, 0)) x = v (x, 0) ^ p := by
  let q := fun i => center (k i) (x i)
  let D := fun i => Real.exp (-(x i).2 / 2) * d i
  let Y := fun i => d i • (x i).1
  have hD : ∀ i, 0 < D i := fun i => mul_pos (Real.exp_pos _) (hd i)
  have hratio {ι : Type} {l : Filter ι} {f t : ι → ℝ} {b : ℝ}
      (hf : Tendsto f l (𝓝 0)) (ht : Tendsto t l (𝓝 b)) :
      Tendsto (fun i => ratio (f i) (t i) ^ α) l (𝓝 1) := by
    have h : Tendsto (fun i => ratio (f i) (t i)) l (𝓝 1) := by
      simpa [ratio] using ((((hf.pow 2).mul ht).neg.div_const 2).rexp)
    simpa using h.rpow_const (p := α) (Or.inl one_ne_zero)
  have bound : ∀ z : Z, ∀ᶠ a in (atTop : Filter ℕ) ×ˢ 𝓝 z,
      zoom α u (q a.1) (D a.1) a.2 ≤ 2 * 2 ^ α := by
    intro z
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
    have hf : Tendsto (@Prod.fst ℕ Z) l atTop := tendsto_fst
    have hz : Tendsto (@Prod.snd ℕ Z) l (𝓝 z) := tendsto_snd
    let B := fun a : ℕ × Z => backward (d a.1) (Y a.1) a.2
    have hB : Tendsto B l (𝓝 z) := (change_limit (hd0.comp hf) (hx.comp hf) hz).2
    have hpos : Tendsto (fun a : ℕ × Z => 1 - d a.1 ^ 2 * a.2.2) l (𝓝 1) := by
      simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((hd0.comp hf).pow 2).mul hz.snd_nhds)
    have hg : Continuous (gauge (0 : Z)) := by unfold gauge; fun_prop
    have hg' := hg.continuousAt.tendsto.comp hB
    have hlarge := (hj.comp hf).eventually (eventually_ge_atTop (gauge 0 z + 1))
    have hsmall := hg'.eventually_le_const (lt_add_one (gauge 0 z))
    have hfactor := (hratio (hd0.comp hf) hB.snd_nhds).eventually_const_le
      (by norm_num : (1 : ℝ) / 2 < 1)
    filter_upwards [hlarge, hsmall, hfactor, hpos.eventually_const_lt zero_lt_one]
      with a ha ha' hfac hpos'
    have hle : gauge 0 (B a) ≤ J a.1 := ha'.trans ha
    have hJ : 0 ≤ J a.1 := le_trans (le_max_of_le_left dist_nonneg) hle
    have h := hb a.1 (B a) ((gauge_mem hJ).mp hle)
    rw [zoom_profile _ _ _ (hd a.1), show forward (d a.1) (d a.1 • (x a.1).1) (B a) = a.2
      from forward_backward _ _ (hd a.1) hpos'] at h
    change ratio (d a.1) (B a).2 ^ α * zoom α u (q a.1) (D a.1) a.2 ≤ 2 ^ α at h
    change (1 : ℝ) / 2 ≤ ratio (d a.1) (B a).2 ^ α at hfac
    by_contra! hn
    have hnn : 0 ≤ zoom α u (q a.1) (D a.1) a.2 := le_trans (by positivity) hn.le
    linarith [mul_le_mul_of_nonneg_right hfac hnn]
  obtain ⟨φ, v, hφ, hv, hm⟩ := hc q D hD _ bound
  refine ⟨φ, v, hφ, ?_, hm⟩
  intro z
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have hf : Tendsto (fun a : ℕ × Z => φ a.1) l atTop := hφ.tendsto_atTop.comp tendsto_fst
  have hz : Tendsto (@Prod.snd ℕ Z) l (𝓝 z) := tendsto_snd
  have hF := (change_limit (hd0.comp hf) (hx.comp hf) hz).1
  have hlim := (hv z).comp (tendsto_fst.prodMk hF)
  have h := (hratio (hd0.comp hf) hz.snd_nhds).mul hlim
  rw [one_mul] at h
  exact h.congr' (Eventually.of_forall fun a => (zoom_profile _ _ _ (hd (φ a.1))).symm)

private lemma time_bound {f : ℝ → ℝ} (h : Differentiable ℝ f) (hc : Continuous (deriv f))
    {a b : ℝ} (hab : a < b) :
    (f b - f a) ^ 2 ≤ (b - a) * ∫ t in Icc a b, deriv f t ^ 2 := by
  have hf : ∫ t in Icc a b, deriv f t = f b - f a := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (h x).hasDerivAt)
      (hc.intervalIntegrable _ _)
  let L := b - a
  let D := f b - f a
  have hL : 0 < L := sub_pos.mpr hab
  have le : (∫ t in Icc a b, 2 * D * deriv f t - D ^ 2 / L) ≤
      ∫ t in Icc a b, L * deriv f t ^ 2 := by
    apply integral_mono
    · exact ((continuous_const.mul hc).sub continuous_const).continuousOn.integrableOn_compact
        isCompact_Icc
    · exact (continuous_const.mul (hc.pow 2)).continuousOn.integrableOn_compact isCompact_Icc
    intro t
    dsimp
    rw [sub_le_comm, le_div_iff₀ hL]
    nlinarith only [sq_nonneg (L * deriv f t - D)]
  have i₁ : IntegrableOn (fun t => 2 * D * deriv f t) (Icc a b) :=
    (continuous_const.mul hc).continuousOn.integrableOn_compact isCompact_Icc
  have i₂ : IntegrableOn (fun _ : ℝ => D ^ 2 / L) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub i₁ i₂,
    integral_const_mul, hf, setIntegral_const, Real.volume_real_Icc, max_eq_left hL.le,
    smul_eq_mul, integral_const_mul] at le
  change 2 * D * D - L * (D ^ 2 / L) ≤ _ at le
  rwa [mul_div_cancel₀ _ hL.ne', show 2 * D * D - D ^ 2 = D ^ 2 by ring] at le

private lemma continuous_time_sq (hw : ContDiff ℝ 1 w) :
    Continuous (fun z : Z => deriv (fun t => w (z.1, t)) z.2 ^ 2) := by
  have h : (fun z : Z => deriv (fun t => w (z.1, t)) z.2) =
      fun z => fderiv ℝ w z (0, 1) := by
    funext z
    have hline : HasDerivAt (fun t : ℝ => (z.1, t)) ((0, 1) : Z) z.2 :=
      HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id' z.2)
    exact ((hw.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
  have hc : Continuous (fun z : Z => deriv (fun t => w (z.1, t)) z.2) := by
    rw [h]
    exact (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact hc.pow 2

private lemma dissipation_mono (hw : ContDiff ℝ 1 w) {q x : Z} {r R : ℝ}
    (h : cylinder x r ⊆ cylinder q R) : dissipation w x r ≤ dissipation w q R := by
  unfold dissipation
  refine setIntegral_mono_set ?_ ?_ (Eventually.of_forall fun _ => @h _)
  · exact (continuous_time_sq hw).continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod isCompact_Icc)
  · exact Eventually.of_forall fun z => sq_nonneg _

private lemma oscillation_cost (hw : ContDiff ℝ 1 w) {q : Z} {z : X} {d r J a b δ : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hab : a < b)
    (hbox : closedBall z r ×ˢ Icc a b ⊆ cylinder (0 : Z) J)
    (hosc : ∀ y ∈ closedBall z r, δ ≤ (zoom α w q d (y, b) - zoom α w q d (y, a)) ^ 2) :
    r ^ N * volume.real (ball (0 : X) 1) * δ / (b - a) * d ^ ((N : ℝ) - 2 * α - 2) ≤
      dissipation w q (J * d) := by
  let A := q.2 + d ^ 2 * a
  let B := q.2 + d ^ 2 * b
  let S := closedBall (q.1 + d • z) (d * r)
  let T := Icc A B
  let g := fun x : Z => deriv (fun t => w (x.1, t)) x.2 ^ 2
  have hAB : A < B := add_lt_add_right (mul_lt_mul_of_pos_left hab (by positivity)) _
  have hmap (x : X) (hx : x ∈ S) : ∃ y ∈ closedBall z r, q.1 + d • y = x := by
    refine ⟨d⁻¹ • (x - q.1), ?_, by rw [smul_inv_smul₀ hd.ne', add_sub_cancel]⟩
    have hx' := mem_closedBall.mp hx
    rw [dist_eq_norm_sub] at hx'
    rw [mem_closedBall, dist_eq_norm_sub, show d⁻¹ • (x - q.1) - z =
        d⁻¹ • (x - (q.1 + d • z)) by
      rw [sub_add_eq_sub_sub, smul_sub _ (x - q.1), inv_smul_smul₀ hd.ne'], norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_eq_div, div_le_iff₀ hd, mul_comm r]
    exact hx'
  have hi : S ×ˢ T ⊆ cylinder q (J * d) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨y, hy, rfl⟩ := hmap x hx
    let s := (t - q.2) / d ^ 2
    have hs : s ∈ Icc a b := by
      obtain ⟨hl, hu⟩ : A ≤ t ∧ t ≤ B := ht
      unfold A at hl
      unfold B at hu
      exact ⟨(le_div_iff₀ (by positivity : 0 < d ^ 2)).mpr (by linarith),
        (div_le_iff₀ (by positivity : 0 < d ^ 2)).mpr (by linarith)⟩
    have h := zoom_mem q (y, s) hd (hbox ⟨hy, hs⟩)
    change (q.1 + d • y, q.2 + d ^ 2 * s) ∈ _ at h
    rwa [show q.2 + d ^ 2 * s = t by unfold s; field_simp; ring] at h
  have hi₁ : IntegrableOn g (cylinder q (J * d)) (volume.prod volume) :=
    (continuous_time_sq hw).continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hi₂ := hi₁.mono_set hi
  let L := δ / ((d ^ α) ^ 2 * (d ^ 2 * (b - a)))
  have bound : ∀ x ∈ S, L ≤ ∫ t in T, g (x, t) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hmap x hx
    have hreg : ContDiff ℝ 1 (fun t => w (q.1 + d • y, t)) :=
      hw.comp (contDiff_const.prodMk contDiff_id)
    have h := time_bound (hreg.differentiable one_ne_zero) (hreg.continuous_deriv le_rfl) hAB
    have he := hosc y hy
    unfold zoom at he
    dsimp only at he
    rw [← mul_sub, mul_pow] at he
    rw [show B - A = d ^ 2 * (b - a) by unfold B A; ring] at h
    apply (div_le_iff₀ (mul_pos (by positivity) (mul_pos (by positivity) (sub_pos.mpr hab)))).mpr
    rw [mul_comm, mul_assoc ((d ^ α) ^ 2)]
    exact he.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  calc
    _ = ∫ _ in S, L := by
      rw [setIntegral_const, smul_eq_mul]
      unfold S L
      rw [Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin,
        mul_pow d r, Real.rpow_sub hd, Real.rpow_sub hd, Real.rpow_natCast, Real.rpow_two,
        mul_comm (2 : ℝ) α, Real.rpow_mul hd.le α 2, Real.rpow_two]
      field_simp
    _ ≤ ∫ x in S, ∫ t in T, g (x, t) := by
      have i : Integrable g ((volume.restrict S).prod (volume.restrict T)) := by
        rw [Measure.prod_restrict]
        exact hi₂
      exact setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)) i.integral_prod_left measurableSet_closedBall bound
    _ = ∫ z in S ×ˢ T, g z ∂volume.prod volume := (setIntegral_prod g hi₂).symm
    _ ≤ _ := setIntegral_mono_set hi₁ (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => @hi _)

private lemma stationary_limit {w : ℕ → Z → ℝ} {x : ℕ → Z} {d J : ℕ → ℝ} {v : Z → ℝ}
    (hw : ∀ i, ContDiff ℝ 1 (w i)) (hd : ∀ i, 0 < d i) (hj : Tendsto J atTop atTop)
    (hv : ∀ z, Tendsto (fun a : ℕ × Z => zoom α (w a.1) (x a.1) (d a.1) a.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (v z)))
    (he : ∀ i, dissipation (w i) (x i) (J i * d i) <
      1 / J i * d i ^ ((N : ℝ) - 2 * α - 2)) : ∀ y t, v (y, t) = v (y, 0) := by
  intro y
  have same (a b : ℝ) (hab : a < b) : v (y, b) = v (y, a) := by
    by_contra hne
    let δ := (v (y, b) - v (y, a)) ^ 2 / 2
    have hδ : 0 < δ := half_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 y
    have atTime (t : ℝ) : Tendsto (fun c : ℕ × X => zoom α (w c.1) (x c.1) (d c.1)
        (c.2, t)) l (𝓝 (v (y, t))) := by
      have h : Tendsto (@Prod.snd ℕ X) l (𝓝 y) := tendsto_snd
      exact (hv (y, t)).comp (tendsto_fst.prodMk (h.prodMk_nhds tendsto_const_nhds))
    have hevent := (((atTime b).sub (atTime a)).pow 2).eventually_const_le
      (show δ < (v (y, b) - v (y, a)) ^ 2 by unfold δ at *; linarith)
    obtain ⟨P, hP, Q, hQ, hosc⟩ := eventually_prod_iff.mp hevent
    obtain ⟨r, hr, hrQ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hQ
    have vpos : 0 < volume.real (ball (0 : X) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
        measure_ball_lt_top.ne
    let c := r ^ N * volume.real (ball (0 : X) 1) * δ / (b - a)
    have hc : 0 < c := div_pos (by positivity) (sub_pos.mpr hab)
    have hcost := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hj
    obtain ⟨i, hPi, hi, hi', hia, hib, hic⟩ := (hP.and
      ((hj.eventually (eventually_ge_atTop (r + ‖y‖))).and
      ((hj.eventually (eventually_ge_atTop 1)).and
      ((hj.eventually (eventually_ge_atTop (-a))).and
      ((hj.eventually (eventually_ge_atTop b)).and
        (hcost.eventually_lt_const hc)))))).exists
    have hbox : closedBall y r ×ˢ Icc a b ⊆ cylinder (0 : Z) (J i) := by
      apply Set.prod_mono
      · exact closedBall_subset_closedBall' (by simpa using hi)
      · apply Icc_subset_Icc <;> simp only [Prod.snd_zero] <;> nlinarith
    have hle := oscillation_cost (α := α) (q := x i) (δ := δ) (hw i) (hd i) hr hab hbox
      (fun z hz => hosc hPi (hrQ hz))
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hic.le
      (Real.rpow_nonneg (hd i).le _))) (hle.trans_lt (he i))
  intro t
  rcases lt_trichotomy t 0 with h | h | h
  · exact (same t 0 h).symm
  · rw [h]
  · exact same 0 t h

private lemma normalized_cost (hc : ZoomCompact α p u) (hs : NoSteady N p)
    (hw : ∀ k, ContDiff ℝ 1 (profile α u k)) :
    ∃ J : ℝ, 0 < J ∧ ∀ (k : ℝ) (x : Z) (d : ℝ), 0 < d → d * (1 + ‖x.1‖) ≤ 1 / J →
      zoom α (profile α u k) x d 0 = 1 →
      (∀ z ∈ cylinder 0 J, zoom α (profile α u k) x d z ≤ 2 ^ α) →
      1 / J * d ^ ((N : ℝ) - 2 * α - 2) ≤ dissipation (profile α u k) x (J * d) := by
  by_contra! h
  let J : ℕ → ℝ := fun i => i + 1
  have hj : Tendsto J atTop atTop := tendsto_atTop_add_const_right _ _
    tendsto_natCast_atTop_atTop
  have hpos : ∀ i, 0 < J i := fun i => by unfold J; positivity
  choose k x d hd hsmall hnorm hb he using fun i => h (J i) (hpos i)
  have hzero : Tendsto (fun i => 1 / J i) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hd0 : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero (fun i => (hd i).le) (fun i => le_trans ?_ (hsmall i)) hzero
    exact le_mul_of_one_le_right (hd i).le (le_add_of_nonneg_right (norm_nonneg _))
  have hx : Tendsto (fun i => d i • (x i).1) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => le_trans ?_ (hsmall i)) hzero
    rw [norm_smul, Real.norm_of_nonneg (hd i).le]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hd i).le
  obtain ⟨φ, v, hm, hv, hbound, hreg, heq⟩ := moving_compact hc hd hd0 hx hj hb
  have hstat := stationary_limit (w := fun i => profile α u (k (φ i))) (x := x ∘ φ)
    (d := d ∘ φ) (J := J ∘ φ) (fun i => hw _) (fun i => hd (φ i))
    (hj.comp hm.tendsto_atTop) hv (fun i => he (φ i))
  have hv0 : v 0 = 1 := by
    have hlim := (hv 0).comp ((tendsto_id : Tendsto id (atTop : Filter ℕ) atTop).prodMk
      (tendsto_const_nhds (x := (0 : Z))))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall
      fun i => (hnorm (φ i)).symm))
  refine hs (fun y => v (y, 0)) hreg hv0 (fun y => (hbound _).1)
    ⟨2 * 2 ^ α, fun y => (hbound _).2⟩ ?_
  intro y
  have eq := heq y
  rw [show (fun t => v (y, t)) = fun _ => v (y, 0) from funext (hstat y),
    deriv_const', zero_sub] at eq
  exact eq

private lemma small_scale (ha : 0 < α) {ε J : ℝ} (hε : 0 < ε) (hj : 0 < J) :
    ∀ᶠ k : ℝ in atTop, ∀ H : ℝ, k ^ ε ≤ H → ∀ q x : Z, ‖q.1‖ ≤ Real.log k →
      x ∈ cylinder q (2 * J * H ^ (-α⁻¹)) → ∀ d : ℝ, 0 < d → d ≤ H ^ (-α⁻¹) →
      d * (1 + ‖x.1‖) ≤ 1 / J := by
  let e := ε * α⁻¹
  have he : 0 < e := by unfold e; positivity
  have hlim : Tendsto (fun k : ℝ => (1 + Real.log k + 2 * J) / k ^ e) atTop (𝓝 0) := by
    have h₁ := (isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero
    have h₂ := (tendsto_const_nhds (x := 1 + 2 * J)).div_atTop (tendsto_rpow_atTop he)
    simpa only [← add_div, show ∀ a : ℝ, a + (1 + 2 * J) = 1 + a + 2 * J by intros; ring,
      add_zero] using h₁.add h₂
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually_le_const (by positivity :
    0 < 1 / J)] with k hk hlimk
  intro H hH q x hq hx d hd hle
  have hk0 := zero_lt_one.trans_le hk
  have hpow : H ^ (-α⁻¹) ≤ (k ^ e)⁻¹ := by
    apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hk0 ε) hH
      (show -α⁻¹ ≤ 0 by exact neg_nonpos.mpr (by positivity))).trans
    rw [Real.rpow_neg (by positivity), ← Real.rpow_mul hk0.le]
  have h1 : H ^ (-α⁻¹) ≤ 1 := hpow.trans (inv_le_one_of_one_le₀
    (Real.one_le_rpow hk he.le))
  have hxq := mem_closedBall.mp hx.1
  have hb : ‖x.1‖ ≤ Real.log k + 2 * J := by
    rw [dist_eq_norm_sub] at hxq
    have h := norm_add_le (x.1 - q.1) q.1
    rw [sub_add_cancel] at h
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * J by positivity)]
  apply le_trans _ hlimk
  rw [div_eq_mul_inv, mul_comm _ ((k ^ e)⁻¹)]
  exact mul_le_mul (hle.trans hpow) (by linarith) (by positivity) (by positivity)

/-- Suppose `α > 0`, `N < 2α + 2`, physical zooms of `u` have the compactness property at
exponents `α,p`, there is no bounded nonnegative entire `C²` steady state with value one at
zero, and every backward profile is nonnegative and `C¹`. For each `ε > 0` there are constants
`C,c > 0` such that for all sufficiently large real `k` and every `H ≥ k^ε`, each point of
spatial norm at most `log k` and profile value at least `H` costs at least `c H^((2α+2-N)/α)`
in squared time derivative on the cylinder of radius `C H^(-1/α)` centered there.
There is no restriction on the similarity time. -/
public theorem high_point_dissipation (ha : 0 < α) (hsub : (N : ℝ) < 2 * α + 2)
    (hc : ZoomCompact α p u) (hs : NoSteady N p) (hw : ∀ k, ContDiff ℝ 1 (profile α u k))
    (hn : ∀ k z, 0 ≤ profile α u k z) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ k : ℝ in atTop, ∀ H : ℝ, k ^ ε ≤ H →
      ∀ q : Z, ‖q.1‖ ≤ Real.log k → H ≤ profile α u k q →
        c * H ^ ((2 * α + 2 - N) / α) ≤ dissipation (profile α u k) q (C * H ^ (-α⁻¹)) := by
  obtain ⟨J, hj, cost⟩ := normalized_cost hc hs hw
  refine ⟨2 * J, 1 / J, by positivity, by positivity, ?_⟩
  filter_upwards [small_scale (N := N) ha hε hj, eventually_gt_atTop (0 : ℝ)] with k hk hk0
  intro H hH q hq hhigh
  have hpos := (Real.rpow_pos_of_pos hk0 ε).trans_le hH
  obtain ⟨x, d, hd, hle, hx, hbox, hz, hb⟩ :=
    select_zoom ha (hw k).continuous (hn k) hj hpos hhigh
  refine le_trans ?_ ((cost k x d hd (hk H hH q x hq hx d hd hle) hz hb).trans
    (dissipation_mono (hw k) hbox))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (2 * α + 2 - N) / α = -α⁻¹ * ((N : ℝ) - 2 * α - 2) by ring,
    Real.rpow_mul hpos.le]
  exact Real.rpow_le_rpow_of_nonpos hd hle (by linarith)

end MathlibExt.Analysis.PDE.EntireHeatThreshold
