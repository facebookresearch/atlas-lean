/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.FisherStefanTravellingWaves
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The boundary layer of fast receding Fisher–Stefan waves

The inner profile, Stefan parameter and inverse speed law for arbitrary choices of waves.
-/

noncomputable section

namespace Domains.Biology.FisherStefan

open WantedExt.Biology.FisherStefanTravellingWavesWanted
open Filter Set Topology Asymptotics Real

-- In the inner coordinate x = cz, y = 1 - U and d = V/c - y, with ε = 1/c².
private structure Layer (ε : ℝ) (y d : ℝ → ℝ) : Prop where
  pos : 0 < ε
  start : y 0 = 1
  strip : ∀ x > 0, 0 ≤ y x ∧ y x ≤ 1
  yc : ContinuousWithinAt y (Ici 0) 0
  dc : ContinuousWithinAt d (Ici 0) 0
  yt : Tendsto y atTop (𝓝 0)
  dt : Tendsto d atTop (𝓝 0)
  yd : ∀ x > 0, HasDerivAt y (-y x - d x) x
  dd : ∀ x > 0, HasDerivAt d (-ε * y x * (1 - y x)) x

private lemma rescale {c κ : ℝ} {U V : ℝ → ℝ} (hc : c < 0)
    (h : IsFisherStefanWave c κ U V) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => U (t / c)) (V (x / c) / c) x ∧
    HasDerivAt (fun t => V (t / c) / c)
      (-(V (x / c) / c) - 1 / c ^ 2 * U (x / c) * (1 - U (x / c))) x := by
  obtain ⟨hu, hv⟩ := h.1 _ (div_neg_of_pos_of_neg hx hc)
  have hd := (hasDerivAt_id' x).div_const c
  exact ⟨(hu.comp x hd).congr_deriv (by ring),
    ((hv.comp x hd).div_const c).congr_deriv (by field_simp)⟩

private lemma layer {c κ : ℝ} {U V : ℝ → ℝ} (hc : c < 0) (h : IsFisherStefanWave c κ U V) :
    Layer (1 / c ^ 2) (fun x => 1 - U (x / c)) (fun x => V (x / c) / c - (1 - U (x / c))) := by
  have hder := rescale hc h
  obtain ⟨-, hs, hu, hv, h0, hu0, hv0, -, -⟩ := h
  have hmap : MapsTo (fun x => x / c) (Ici 0) (Iic 0) := fun _ hx =>
    div_nonpos_of_nonneg_of_nonpos hx hc.le
  have hcont : ContinuousWithinAt (fun x => x / c) (Ici 0) 0 :=
    continuousWithinAt_id.div_const c
  have hu' : ContinuousWithinAt (fun x => U (x / c)) (Ici 0) 0 :=
    ContinuousWithinAt.comp (t := Iic 0) (by simpa using hu0.continuousWithinAt) hcont hmap
  have hv' : ContinuousWithinAt (fun x => V (x / c)) (Ici 0) 0 :=
    ContinuousWithinAt.comp (t := Iic 0) (by simpa using hv0) hcont hmap
  have ht : Tendsto (fun x : ℝ => x / c) atTop atBot := tendsto_id.atTop_div_const_of_neg hc
  have hyt : Tendsto (fun x => 1 - U (x / c)) atTop (𝓝 0) := by
    simpa using (hu.comp ht).const_sub 1
  refine ⟨one_div_pos.mpr (sq_pos_of_ne_zero hc.ne), by simp [h0], ?_,
    continuousWithinAt_const.sub hu',
    (hv'.div_const c).sub (continuousWithinAt_const.sub hu'), hyt, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hl, hr, -⟩ := hs _ (div_neg_of_pos_of_neg hx hc)
    exact ⟨sub_nonneg.mpr hr.le, sub_le_self _ hl.le⟩
  · simpa using ((hv.comp ht).div_const c).sub hyt
  · intro x hx
    exact ((hder x hx).1.const_sub 1).congr_deriv (by ring)
  · intro x hx
    exact ((hder x hx).2.fun_sub ((hder x hx).1.const_sub 1)).congr_deriv (by ring)

-- Comparison with the two endpoints of the inner half-line.
private lemma decreasing {f : ℝ → ℝ} (hc : ContinuousWithinAt f (Ici 0) 0)
    (hd : ∀ x > 0, ∃ r ≤ 0, HasDerivAt f r x) : AntitoneOn f (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (f' := deriv f) ?_ ?_ ?_
  · intro x hx
    rcases (mem_Ici.mp hx).eq_or_lt with he | hp
    · rwa [← he]
    · obtain ⟨_, _, h⟩ := hd x hp
      exact h.continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro x hx
    obtain ⟨_, _, h⟩ := hd x hx
    exact h.differentiableAt.hasDerivAt.hasDerivWithinAt
  · rw [interior_Ici]
    intro x hx
    obtain ⟨_, hr, h⟩ := hd x hx
    rwa [h.deriv]

private lemma tail_nonneg {f : ℝ → ℝ} (hc : ContinuousWithinAt f (Ici 0) 0)
    (ht : Tendsto f atTop (𝓝 0)) (hd : ∀ x > 0, ∃ r ≤ 0, HasDerivAt f r x)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  exact le_of_tendsto ht ((eventually_ge_atTop x).mono fun _ ha =>
    decreasing hc hd hx (hx.trans ha) ha)

private lemma initial_nonpos {f : ℝ → ℝ} (hc : ContinuousWithinAt f (Ici 0) 0)
    (h0 : f 0 ≤ 0) (hd : ∀ x > 0, ∃ r ≤ -f x, HasDerivAt f r x)
    (x : ℝ) (hx : 0 ≤ x) : f x ≤ 0 := by
  have ha : AntitoneOn (fun t => exp t * f t) (Ici 0) := by
    apply decreasing (continuous_exp.continuousWithinAt.mul hc)
    intro t ht
    obtain ⟨r, hr, h⟩ := hd t ht
    have hn := mul_nonpos_of_nonneg_of_nonpos (exp_pos t).le (show f t + r ≤ 0 by linarith)
    exact ⟨_, by linarith only [hn], (hasDerivAt_exp t).fun_mul h⟩
  have h := ha (mem_Ici.mpr le_rfl) hx hx
  simp only [exp_zero, one_mul] at h
  exact nonpos_of_mul_nonpos_right (h.trans h0) (exp_pos _)

variable {ε : ℝ} {y d : ℝ → ℝ}

-- Compare d with ε times the primitive P(y) = y - y²/2. Since d ≥ 0, one has
-- d ≤ εP(y) ≤ εy; feeding this back gives εP(y) ≤ (1 + ε)d.
private lemma Layer.bounds (h : Layer ε y d) :
    (∀ x ≥ 0, 0 ≤ d x) ∧ (∀ x ≥ 0, y x ≤ exp (-x)) ∧
    2 * d 0 ≤ ε ∧ ε ≤ 2 * (1 + ε) * d 0 := by
  have hd : ∀ x ≥ 0, 0 ≤ d x := by
    apply tail_nonneg h.dc h.dt
    intro x hx
    exact ⟨_, mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.pos.le) (h.strip x hx).1)
      (sub_nonneg.mpr (h.strip x hx).2), h.dd x hx⟩
  have hy : ∀ x ≥ 0, y x ≤ exp (-x) := by
    intro x hx
    apply sub_nonpos.mp
    refine initial_nonpos (f := fun t => y t - exp (-t)) (h.yc.sub (by fun_prop))
      (by simp [h.start]) ?_ x hx
    intro t ht
    exact ⟨_, by simp only [Pi.neg_apply]; linarith [hd t ht.le],
      (h.yd t ht).fun_sub (hasDerivAt_id' t).neg.exp⟩
  let p := fun x => ε * (y x - y x ^ 2 / 2)
  have pc : ContinuousWithinAt p (Ici 0) 0 :=
    continuousWithinAt_const.mul (h.yc.sub ((h.yc.pow 2).div_const 2))
  have pt : Tendsto p atTop (𝓝 0) := by
    simpa [p] using (h.yt.sub ((h.yt.pow 2).div_const 2)).const_mul ε
  have pd (x : ℝ) (hx : 0 < x) : HasDerivAt p (ε * (1 - y x) * (-y x - d x)) x :=
    (((h.yd x hx).fun_sub (((h.yd x hx).pow 2).div_const 2)).const_mul ε).congr_deriv (by ring)
  have hp : ∀ x ≥ 0, 0 ≤ p x - d x := by
    refine tail_nonneg (pc.sub h.dc) (by simpa using pt.sub h.dt) ?_
    intro x hx
    exact ⟨_, by linarith only [mul_nonneg (mul_nonneg h.pos.le
      (sub_nonneg.mpr (h.strip x hx).2)) (hd x hx.le)], (pd x hx).fun_sub (h.dd x hx)⟩
  have hq : ∀ x ≥ 0, 0 ≤ (1 + ε) * d x - p x := by
    refine tail_nonneg ((continuousWithinAt_const.mul h.dc).sub pc)
      (by simpa using (h.dt.const_mul (1 + ε)).sub pt) ?_
    intro x hx
    have hu : d x ≤ ε * y x := by
      have := hp x hx.le
      dsimp [p] at this
      linarith [mul_nonneg h.pos.le (sq_nonneg (y x))]
    exact ⟨_, by linarith only [mul_nonneg (mul_nonneg h.pos.le
      (sub_nonneg.mpr (h.strip x hx).2)) (sub_nonneg.mpr hu)],
      ((h.dd x hx).const_mul (1 + ε)).fun_sub (pd x hx)⟩
  have h₁ := hp 0 le_rfl
  have h₂ := hq 0 le_rfl
  simp only [p, h.start] at h₁ h₂
  exact ⟨hd, hy, by linarith, by linarith⟩

-- A forcing term bounded by C exp(-x/2) gives bounds with the same weight
-- after integration from infinity and after solving f' + f = -g from zero.
private def weight (x : ℝ) : ℝ := exp (-(x / 2))

private lemma control {f g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (fc : ContinuousWithinAt f (Ici 0) 0) (gc : ContinuousWithinAt g (Ici 0) 0)
    (hf : f 0 = 0) (hg : Tendsto g atTop (𝓝 0))
    (fd : ∀ x > 0, HasDerivAt f (-f x - g x) x)
    (gd : ∀ x > 0, ∃ r, HasDerivAt g r x ∧ |r| ≤ C * weight x) :
    ∀ x ≥ 0, |f x| ≤ 4 * C * weight x := by
  have wc : ContinuousWithinAt weight (Ici 0) 0 := by unfold weight; fun_prop
  have wd (x : ℝ) : HasDerivAt weight (-weight x / 2) x :=
    ((hasDerivAt_id' x).div_const 2).neg.exp.congr_deriv (by simp only [Pi.neg_apply, weight]; ring)
  have wt : Tendsto weight atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have bound (s : ℝ) (hs : |s| ≤ 1) (x : ℝ) (hx : 0 ≤ x) : s * f x ≤ 4 * C * weight x := by
    have gb : ∀ t ≥ 0, 0 ≤ 2 * C * weight t + s * g t := by
      refine tail_nonneg ((continuousWithinAt_const.mul wc).add (continuousWithinAt_const.mul gc))
        (by simpa using (wt.const_mul (2 * C)).add (hg.const_mul s)) ?_
      intro t ht
      obtain ⟨r, hr, hb⟩ := gd t ht
      have hl : s * r ≤ C * weight t := by
        apply (le_abs_self (s * r)).trans
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg r) hs).trans hb
      exact ⟨_, by linarith only [hl], ((wd t).const_mul (2 * C)).add (hr.const_mul s)⟩
    apply sub_nonpos.mp
    refine initial_nonpos (f := fun t => s * f t - 4 * C * weight t)
      ((continuousWithinAt_const.mul fc).sub (continuousWithinAt_const.mul wc))
      (by simp [hf, weight, hC]) ?_ x hx
    intro t ht
    exact ⟨_, by linarith only [gb t ht.le],
      ((fd t ht).const_mul s).fun_sub ((wd t).const_mul (4 * C))⟩
  intro x hx
  rw [abs_le]
  constructor
  · linarith only [bound (-1) (by norm_num) x hx]
  · simpa using bound 1 (by norm_num) x hx

private def base (x : ℝ) : ℝ := exp (-x)
private def slope₀ (x : ℝ) : ℝ := base x - base x ^ 2 / 2
private def term₁ (x : ℝ) : ℝ := (1 / 2 - x) * base x - base x ^ 2 / 2
private def slope₁ (x : ℝ) : ℝ :=
  (-x - 1 / 2) * base x + (x - 1 / 4) * base x ^ 2 + base x ^ 3 / 3
private def term₂ (x : ℝ) : ℝ :=
  (x ^ 2 / 2 + x / 2 - 11 / 12) * base x + (x + 3 / 4) * base x ^ 2 + base x ^ 3 / 6

private lemma base_deriv (x : ℝ) : HasDerivAt base (-base x) x :=
  (hasDerivAt_id' x).neg.exp.congr_deriv (by simp [Pi.neg_apply, base])

private lemma slope₀_deriv (x : ℝ) : HasDerivAt slope₀ (-base x * (1 - base x)) x :=
  ((base_deriv x).fun_sub (((base_deriv x).pow 2).div_const 2)).congr_deriv (by ring)

private lemma term₁_deriv (x : ℝ) : HasDerivAt term₁ (-term₁ x - slope₀ x) x := by
  have hb := base_deriv x
  exact ((((hasDerivAt_id' x).const_sub (1 / 2)).fun_mul hb).fun_sub
    ((hb.pow 2).div_const 2)).congr_deriv (by unfold term₁ slope₀; ring)

private lemma slope₁_deriv (x : ℝ) : HasDerivAt slope₁ (-(1 - 2 * base x) * term₁ x) x := by
  have ht := hasDerivAt_id' x
  have hb := base_deriv x
  exact ((((ht.neg.sub_const (1 / 2)).fun_mul hb).add
    ((ht.sub_const (1 / 4)).fun_mul (hb.pow 2))).add ((hb.pow 3).div_const 3)).congr_deriv
    (by simp only [term₁, Pi.pow_apply, Pi.neg_apply]; ring)

private lemma term₂_deriv (x : ℝ) : HasDerivAt term₂ (-term₂ x - slope₁ x) x := by
  have ht := hasDerivAt_id' x
  have hb := base_deriv x
  have hp := (((ht.pow 2).div_const 2).add (ht.div_const 2)).sub_const (11 / 12)
  exact (((hp.fun_mul hb).add ((ht.add_const (3 / 4)).fun_mul (hb.pow 2))).add
    ((hb.pow 3).div_const 6)).congr_deriv
    (by simp only [term₂, slope₁, Pi.add_apply, Pi.pow_apply]; ring)

private lemma limits : Tendsto slope₀ atTop (𝓝 0) ∧ Tendsto term₁ atTop (𝓝 0) ∧
    Tendsto slope₁ atTop (𝓝 0) ∧ Tendsto term₂ atTop (𝓝 0) := by
  have h : Tendsto base atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have h₁ : Tendsto (fun x => x * base x) atTop (𝓝 0) := by
    simpa [base] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h₂ : Tendsto (fun x => x ^ 2 * base x) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  refine ⟨by unfold slope₀; simpa using h.sub ((h.pow 2).div_const 2), ?_, ?_, ?_⟩
  · have aux := ((h.const_mul (1 / 2)).sub h₁).sub ((h.pow 2).div_const 2)
    unfold term₁
    simpa [sub_mul] using aux
  · have aux := ((h₁.neg.sub (h.div_const 2)).add
      ((h₁.mul h).sub ((h.pow 2).div_const 4))).add ((h.pow 3).div_const 3)
    simp only [neg_zero, zero_div, sub_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), add_zero] at aux
    exact aux.congr fun x => by unfold slope₁; ring
  · have aux := ((((h₂.div_const 2).add (h₁.div_const 2)).sub (h.const_mul (11 / 12))).add
      ((h₁.mul h).add ((h.pow 2).const_mul (3 / 4)))).add ((h.pow 3).div_const 6)
    simp at aux
    exact aux.congr fun x => by unfold term₂; ring

-- For the logistic nonlinearity the first difference factors, and the
-- error after linearisation is exactly the square of the displacement.
private lemma Layer.expansion (h : Layer ε y d) (x : ℝ) (hx : 0 ≤ x) :
    |y x - base x - ε * term₁ x - ε ^ 2 * term₂ x| ≤ 128 * ε ^ 3 := by
  have he := h.pos
  have hb (t : ℝ) (ht : 0 < t) : base t ∈ Icc (0 : ℝ) 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (by linarith)⟩
  have hw (t : ℝ) (ht : 0 ≤ t) : weight t ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h₀ : ∀ t ≥ 0, |y t - base t| ≤ 4 * ε * weight t := by
    refine control (f := fun t => y t - base t) (g := d) he.le
      (h.yc.sub (base_deriv 0).continuousAt.continuousWithinAt) h.dc (by simp [base, h.start])
      h.dt (fun t ht => ((h.yd t ht).fun_sub (base_deriv t)).congr_deriv (by ring)) ?_
    intro t ht
    obtain ⟨hl, hu⟩ := h.strip t ht
    refine ⟨_, h.dd t ht, ?_⟩
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos he, abs_of_nonneg hl,
      abs_of_nonneg (sub_nonneg.mpr hu)]
    have hy : y t ≤ weight t := (h.bounds.2.1 t ht.le).trans (exp_le_exp.mpr (by linarith))
    exact (mul_le_of_le_one_right (mul_nonneg he.le hl) (sub_le_self 1 hl)).trans
      (mul_le_mul_of_nonneg_left hy he.le)
  let f := fun t => y t - base t - ε * term₁ t
  let g := fun t => d t - ε * slope₀ t
  have fc : ContinuousWithinAt f (Ici 0) 0 :=
    (h.yc.sub (base_deriv 0).continuousAt.continuousWithinAt).sub
      ((term₁_deriv 0).const_mul ε).continuousAt.continuousWithinAt
  have gc : ContinuousWithinAt g (Ici 0) 0 :=
    h.dc.sub ((slope₀_deriv 0).const_mul ε).continuousAt.continuousWithinAt
  have ft : f 0 = 0 := by norm_num [f, term₁, h.start, base]
  have gt : Tendsto g atTop (𝓝 0) := by
    unfold g
    simpa using h.dt.sub (limits.1.const_mul ε)
  have fd (t : ℝ) (ht : 0 < t) : HasDerivAt f (-f t - g t) t :=
    (((h.yd t ht).fun_sub (base_deriv t)).fun_sub ((term₁_deriv t).const_mul ε)).congr_deriv
      (by unfold f g; ring)
  have gd (t : ℝ) (ht : 0 < t) :
      HasDerivAt g (-ε * ((y t - base t) * (1 - y t - base t))) t :=
    ((h.dd t ht).fun_sub ((slope₀_deriv t).const_mul ε)).congr_deriv (by ring)
  have h₁ : ∀ t ≥ 0, |f t| ≤ 4 * (4 * ε ^ 2) * weight t := by
    refine control (by positivity) fc gc ft gt fd ?_
    intro t ht
    refine ⟨_, gd t ht, ?_⟩
    have hl : |1 - y t - base t| ≤ 1 := by
      have ⟨hy, hy'⟩ := h.strip t ht
      have ⟨hz, hz'⟩ := hb t ht
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_neg, abs_of_pos he, abs_mul]
    have hn := mul_le_of_le_one_right (abs_nonneg (y t - base t)) hl
    linarith only [mul_le_mul_of_nonneg_left (hn.trans (h₀ t ht.le)) he.le]
  have h₂ : ∀ t ≥ 0, |f t - ε ^ 2 * term₂ t| ≤ 4 * (32 * ε ^ 3) * weight t := by
    refine control (f := fun t => f t - ε ^ 2 * term₂ t)
      (g := fun t => g t - ε ^ 2 * slope₁ t) (by positivity)
      (fc.sub ((term₂_deriv 0).const_mul _).continuousAt.continuousWithinAt)
      (gc.sub ((slope₁_deriv 0).const_mul _).continuousAt.continuousWithinAt)
      (by norm_num [ft, term₂, base]) (by simpa using gt.sub (limits.2.2.1.const_mul (ε ^ 2)))
      (fun t ht => ((fd t ht).fun_sub ((term₂_deriv t).const_mul _)).congr_deriv (by ring)) ?_
    intro t ht
    refine ⟨-ε * ((1 - 2 * base t) * f t - (y t - base t) ^ 2),
      ((gd t ht).fun_sub ((slope₁_deriv t).const_mul _)).congr_deriv (by unfold f; ring), ?_⟩
    have hl : |1 - 2 * base t| ≤ 1 := by
      have ⟨hz, hz'⟩ := hb t ht
      rw [abs_le]; constructor <;> linarith
    have ha := (h₀ t ht.le).trans (mul_le_of_le_one_right (by positivity) (hw t ht.le))
    have hs := mul_le_mul ha (h₀ t ht.le) (abs_nonneg _) (by positivity)
    rw [← sq, sq_abs] at hs
    rw [abs_mul, abs_neg, abs_of_pos he]
    have hn := abs_sub ((1 - 2 * base t) * f t) ((y t - base t) ^ 2)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (y t - base t))] at hn
    have hm := (mul_le_of_le_one_left (abs_nonneg (f t)) hl).trans (h₁ t ht.le)
    linarith only [mul_le_mul_of_nonneg_left (hn.trans (add_le_add hm hs)) he.le]
  linarith only [h₂ x hx, mul_le_of_le_one_right (show 0 ≤ 4 * (32 * ε ^ 3) by positivity)
    (hw x hx)]

-- The edge condition reads -κ(1 + d(0)) = 1. Keep the estimates in
-- product form so they also control the inverse limit at small speeds.
private lemma edge {c κ : ℝ} {U V : ℝ → ℝ} (hc : c < 0) (h : IsFisherStefanWave c κ U V) :
    -1 < κ ∧ κ < 0 ∧ 1 - 3 * (κ + 1) ≤ 2 * c ^ 2 * (κ + 1) ∧ 2 * c ^ 2 * (κ + 1) ≤ 1 := by
  have hneg := ((exists_fisherStefanWave_iff c).2 κ U V h).2.2.1.1 hc
  obtain ⟨hd, -, h₁, h₂⟩ := (layer hc h).bounds
  obtain ⟨-, -, -, -, hu, -, -, -, hk⟩ := h
  specialize hd 0 le_rfl
  simp only [zero_div, hu, sub_zero] at hd h₁ h₂
  let d := V 0 / c - 1
  have hq := sq_pos_of_ne_zero hc.ne
  have hu' : 2 * d * c ^ 2 ≤ 1 := (le_div_iff₀ hq).mp h₁
  have hl' : 1 ≤ 2 * (c ^ 2 + 1) * d := by
    change 1 / c ^ 2 ≤ 2 * (1 + 1 / c ^ 2) * d at h₂
    field_simp [hc.ne] at h₂
    exact (div_le_div_iff_of_pos_right hq).mp h₂
  have hp : 0 < 1 + d := by change 0 ≤ d at hd; linarith
  have he : (κ + 1) * (1 + d) = d := by
    unfold d
    field_simp [hc.ne]
    linarith only [hk]
  have hpos : 0 < d := pos_of_mul_pos_right (by linarith only [hl'] : 0 < 2 * (c ^ 2 + 1) * d)
    (by positivity)
  refine ⟨?_, hneg, ?_, ?_⟩
  · have := pos_of_mul_pos_left (he.symm ▸ hpos : 0 < (κ + 1) * (1 + d)) hp.le
    linarith
  · apply le_of_mul_le_mul_right _ hp
    rw [sub_mul, mul_assoc 3, mul_assoc (2 * c ^ 2), he]
    linarith only [hl']
  · apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc (2 * c ^ 2), he]
    linarith only [hu', hpos]

private lemma parameter {κ : ℝ → ℝ} {U V : ℝ → ℝ → ℝ}
    (h : ∀ c < 0, IsFisherStefanWave c (κ c) (U c) (V c)) :
    (fun c => κ c - (-1 + 1 / (2 * c ^ 2))) =O[atBot] (fun c => 1 / c ^ 4) ∧
    Tendsto κ atBot (𝓝[>] (-1)) := by
  have hb (c : ℝ) (hc : c < 0) : κ c + 1 ≤ 1 / (2 * c ^ 2) := by
    have hq := sq_pos_of_ne_zero hc.ne
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (edge hc (h c hc)).2.2.2
  constructor
  · refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_lt_atBot 0] with c hc
    have hq := sq_pos_of_ne_zero hc.ne
    obtain ⟨hpos, -, hl, hu⟩ := edge hc (h c hc)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonpos (by linarith [hb c hc] :
      κ c - (-1 + 1 / (2 * c ^ 2)) ≤ 0), abs_of_nonneg (by positivity : 0 ≤ 1 / c ^ 4)]
    field_simp [hc.ne]
    have h₄ : 0 < c ^ 4 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring]; positivity
    rw [← neg_div, div_le_div_iff₀ hq h₄]
    linarith only [mul_le_mul_of_nonneg_left hl h₄.le, mul_le_mul_of_nonneg_left hu hq.le, hq]
  · have ht : Tendsto (fun c : ℝ => c ^ 2) atBot atTop := by
      simpa [Function.comp_def] using
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_neg_atBot_atTop (G := ℝ))
    have hlim := (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_div_atTop 1
    have hlo : ∀ᶠ c in atBot, -1 < κ c :=
      (eventually_lt_atBot 0).mono fun c hc => (edge hc (h c hc)).1
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hlo⟩
    have hu : Tendsto (fun c : ℝ => 1 / (2 * c ^ 2) - 1) atBot (𝓝 (-1)) := by
      simpa using hlim.sub_const 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (hlo.mono fun _ hc => hc.le) ?_
    filter_upwards [eventually_lt_atBot 0] with c hc
    linarith [hb c hc]

private lemma inverse {ι : Type} {l : Filter ι} {c κ : ι → ℝ}
    (h : ∀ᶠ i in l, c i < 0 ∧ ∃ U V, IsFisherStefanWave (c i) (κ i) U V)
    (hk : Tendsto κ l (𝓝[>] (-1))) : c ~[l] (fun i => -1 / √(2 * (κ i + 1))) := by
  have hq : Tendsto (fun i => 2 * c i ^ 2 * (κ i + 1)) l (𝓝 1) := by
    have ht := (tendsto_nhdsWithin_iff.mp hk).1
    have hl : Tendsto (fun i => 1 - 3 * (κ i + 1)) l (𝓝 1) := by
      simpa using (((ht.add_const 1).const_mul 3).const_sub 1)
    have hb := h.mono fun i ⟨hc, _, _, hw⟩ => (edge hc hw).2.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      (hb.mono fun _ a => a.1) (hb.mono fun _ a => a.2)
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have ht := hq.sqrt
    rw [sqrt_one] at ht
    refine ht.congr' ?_
    filter_upwards [h] with i hi
    change √(2 * c i ^ 2 * (κ i + 1)) = c i / (-1 / √(2 * (κ i + 1)))
    rw [mul_comm 2, mul_assoc, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs, abs_of_neg hi.1,
      div_div_eq_mul_div]
    ring
  · filter_upwards [h] with i hi
    obtain ⟨hc, U, V, hw⟩ := hi
    have hp : 0 < κ i + 1 := by linarith [(edge hc hw).1]
    exact div_ne_zero (by norm_num) (by positivity)

private lemma envelope {c κ : ℝ} {U V : ℝ → ℝ} (hc : c < 0) (h : IsFisherStefanWave c κ U V)
    (z : ℝ) (hz : z ≤ 0) : 1 - exp (-(c * z)) ≤ U z ∧ U z ≤ 1 := by
  have hl := (layer hc h).bounds.2.1 (c * z) (mul_nonneg_of_nonpos_of_nonpos hc.le hz)
  rw [mul_div_cancel_left₀ _ hc.ne] at hl
  refine ⟨by linarith, ?_⟩
  rcases hz.lt_or_eq with hz | rfl
  · exact (h.2.1 z hz).2.1.le
  · rw [h.2.2.2.2.1]; norm_num

/-- **Fast receding Fisher–Stefan waves.** For any wave of speed `c < 0`, the Stefan parameter
lies strictly between `-1` and `0`. In the coordinate `ζ = cz > 0` the reaction coefficient is
`1/c²`. For every choice of a wave at each negative speed, `κ = -1 + 1/(2c²) + O(c⁻⁴)` tends
to `-1` from above as `c → -∞`, and the outer limit at each fixed `z < 0` is `1`. Conversely,
along any family of receding waves with `κ → -1` from above, `c ∼ -1/√(2(κ+1))`.
Neither parametrisation presumes uniqueness.

The layer has width `O(1/|c|)`: for each tolerance the deviation from `1` stays below it
beyond a fixed multiple of `1/|c|` from the edge. In the layer the first two coefficients are
`U₀(ζ) = 1 - exp(-ζ)` and `U₁(ζ) = (ζ - 1/2)exp(-ζ) + exp(-2ζ)/2`. The third coefficient
`U₂` is common to all waves. All three vanish at the edge, with limits `1, 0, 0` respectively
at `+∞`. The error through `U₂/c⁴` is `O(c⁻⁶)` even for varying nonnegative inner coordinates.

Source: the roadmap page *Fast receding Fisher–Stefan waves*, crediting M. El-Hachem,
S. W. McCue and M. J. Simpson, *Invading and receding sharp-fronted travelling waves*,
Bulletin of Mathematical Biology (2021), arXiv:2008.00662v3, §3.3.3, equations (29)–(44),
with the page's corrections to the inner half-line and inverse speed. The uniform remainder
and width estimates are derived here. -/
public theorem fast_receding_fisherStefan_waves :
    (∀ (c κ : ℝ) (U V : ℝ → ℝ), c < 0 → IsFisherStefanWave c κ U V →
      -1 < κ ∧ κ < 0 ∧ ∀ ζ > 0, HasDerivAt (fun t => U (t / c)) (V (ζ / c) / c) ζ ∧
        HasDerivAt (fun t => V (t / c) / c)
          (-(V (ζ / c) / c) - 1 / c ^ 2 * U (ζ / c) * (1 - U (ζ / c))) ζ) ∧
    (∀ (κ : ℝ → ℝ) (U V : ℝ → ℝ → ℝ), (∀ c < 0, IsFisherStefanWave c (κ c) (U c) (V c)) →
      (fun c => κ c - (-1 + 1 / (2 * c ^ 2))) =O[atBot] (fun c => 1 / c ^ 4) ∧
      Tendsto κ atBot (𝓝[>] (-1)) ∧ ∀ z < 0, Tendsto (fun c => U c z) atBot (𝓝 1)) ∧
    (∀ {ι : Type} {l : Filter ι} {c κ : ι → ℝ},
      (∀ᶠ i in l, c i < 0 ∧ ∃ U V, IsFisherStefanWave (c i) (κ i) U V) →
      Tendsto κ l (𝓝[>] (-1)) → c ~[l] (fun i => -1 / √(2 * (κ i + 1)))) ∧
    (∀ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (c κ : ℝ) (U V : ℝ → ℝ), c < 0 →
      IsFisherStefanWave c κ U V → ∀ z ≤ -C / |c|, |U z - 1| < δ) ∧
    let U₀ := fun x : ℝ => 1 - exp (-x)
    let U₁ := fun x : ℝ => (x - 1 / 2) * exp (-x) + exp (-(2 * x)) / 2
    ∃ U₂ : ℝ → ℝ, U₀ 0 = 0 ∧ U₁ 0 = 0 ∧ U₂ 0 = 0 ∧ Tendsto U₀ atTop (𝓝 1) ∧
      Tendsto U₁ atTop (𝓝 0) ∧ Tendsto U₂ atTop (𝓝 0) ∧
      ∀ (κ : ℝ → ℝ) (U V : ℝ → ℝ → ℝ), (∀ c < 0, IsFisherStefanWave c (κ c) (U c) (V c)) →
        ∀ ζ : ℝ → ℝ, (∀ᶠ c in atBot, 0 ≤ ζ c) →
          (fun c => U c (ζ c / c) - (U₀ (ζ c) + U₁ (ζ c) / c ^ 2 + U₂ (ζ c) / c ^ 4))
            =O[atBot] (fun c => 1 / c ^ 6) := by
  refine ⟨fun c κ U V hc hw => ⟨(edge hc hw).1, (edge hc hw).2.1, rescale hc hw⟩,
    ?_, fun h hk => inverse h hk, ?_, ?_⟩
  · intro κ U V h
    refine ⟨(parameter h).1, (parameter h).2, ?_⟩
    intro z hz
    have ht : Tendsto (fun c : ℝ => 1 - exp (-(c * z))) atBot (𝓝 1) := by
      simpa [Function.comp_def] using (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atBot_mul_const_of_neg hz)).const_sub 1
    have hb := (eventually_lt_atBot 0).mono fun c hc => envelope hc (h c hc) z hz.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
      (hb.mono fun _ a => a.1) (hb.mono fun _ a => a.2)
  · intro δ hδ
    obtain ⟨C, hp, hC⟩ := ((eventually_gt_atTop 0).and
      (tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hδ)).exists
    refine ⟨C, hp, ?_⟩
    intro c κ U V hc h z hz
    rw [abs_of_neg hc, le_div_iff₀ (neg_pos.mpr hc)] at hz
    have hz' : z ≤ 0 := nonpos_of_mul_nonpos_left (by linarith : z * -c ≤ 0) (neg_pos.mpr hc)
    obtain ⟨hl, hu⟩ := envelope hc h z hz'
    have he := (exp_le_exp.mpr (by linarith : -(c * z) ≤ -C)).trans_lt hC
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith
  · have h₁ (x : ℝ) : (x - 1 / 2) * exp (-x) + exp (-(2 * x)) / 2 = -term₁ x := by
      rw [show -(2 * x) = -x + -x by ring, exp_add]
      unfold term₁ base
      ring
    refine ⟨fun x => -term₂ x, by simp, by norm_num, by norm_num [term₂, base],
      by simpa using tendsto_exp_neg_atTop_nhds_zero.const_sub 1, ?_, ?_, ?_⟩
    · simp_rw [h₁]
      simpa using limits.2.1.neg
    · simpa using limits.2.2.2.neg
    intro κ U V h ζ hζ
    refine isBigO_iff.mpr ⟨128, ?_⟩
    filter_upwards [eventually_lt_atBot 0, hζ] with c hc hx
    have hb := (layer hc (h c hc)).expansion _ hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / c ^ 6), h₁]
    rw [← abs_neg]
    convert hb using 1
    · congr 1
      unfold base
      ring
    · ring

end Domains.Biology.FisherStefan
