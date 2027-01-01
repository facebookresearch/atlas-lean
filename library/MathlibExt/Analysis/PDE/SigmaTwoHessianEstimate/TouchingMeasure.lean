/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.ContactSet
import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.Barrier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The set where a solution is touched by paraboloids from both sides

For every $C^1$ bound there are an opening $K > 0$ and a constant $c > 0$ such that, for each
solution of the sigma-2 equation on the unit ball of $\mathbb{R}^4$ with this bound, the set of
points at which paraboloids of opening $K$ touch the graph from above and from below has measure at
least $c$ (`touchBoth_measure`).
-/

@[expose] public section

open Set Metric Filter ContDiff MeasureTheory Laplacian
open scoped Topology RealInnerProductSpace ENNReal

namespace MathlibExt.Analysis.PDE.SigmaTwo.Internal

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

local notation "𝔹" => ball (0 : ℝ⁴) 1

/-! ### Determinant bounds -/

private lemma prod_le_one (y : Fin 4 → ℝ) (h0 : ∀ i, 0 ≤ y i) (hs : ∑ i, y i ≤ 4) :
    ∏ i, y i ≤ 1 := by
  rw [Fin.sum_univ_four] at hs
  rw [Fin.prod_univ_four]
  have h1 : y 0 * y 1 ≤ ((y 0 + y 1) / 2) ^ 2 := by nlinarith [sq_nonneg (y 0 - y 1)]
  have h2 : y 2 * y 3 ≤ ((y 2 + y 3) / 2) ^ 2 := by nlinarith [sq_nonneg (y 2 - y 3)]
  have a0 := h0 0
  have a1 := h0 1
  have a2 := h0 2
  have a3 := h0 3
  have h3 : (y 0 + y 1) / 2 * ((y 2 + y 3) / 2) ≤ 1 := by
    nlinarith [sq_nonneg (y 0 + y 1 - y 2 - y 3)]
  have h4 : 0 ≤ (y 0 + y 1) / 2 * ((y 2 + y 3) / 2) := by positivity
  calc y 0 * y 1 * y 2 * y 3 = (y 0 * y 1) * (y 2 * y 3) := by ring
    _ ≤ ((y 0 + y 1) / 2) ^ 2 * ((y 2 + y 3) / 2) ^ 2 := by gcongr
    _ = ((y 0 + y 1) / 2 * ((y 2 + y 3) / 2)) ^ 2 := by ring
    _ ≤ 1 ^ 2 := by gcongr
    _ = 1 := one_pow 2

-- If `1 ≤ b` and all eigenvalues are at least `-b`, the second largest one is at most `5 b`.
private lemma eig_pair (T A B p q b : ℝ) (hT : T = A + B + p + q)
    (heq : T ^ 2 - (A ^ 2 + B ^ 2 + p ^ 2 + q ^ 2) = 2) (hb : 1 ≤ b) (hp : -b ≤ p) (hq : -b ≤ q)
    (hBA : B ≤ A) : B ≤ 5 * b := by
  by_contra hcon
  push Not at hcon
  have h1 : A * B + (A + B) * (p + q) + p * q = 1 := by
    rw [hT] at heq
    linarith [heq, sq_nonneg (A + B + p + q)]
  have h2 : 0 ≤ (p + b) * (q + b) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (A + B - b) * (p + q + 2 * b) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (A - 5 * b) * (B - 5 * b) := mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma prod_lower (l : Fin 4 → ℝ) (T b : ℝ) (h : HessianEigenvalues l T) (hb : 1 ≤ b)
    (hl : ∀ i, -b ≤ l i) : ∏ i, (1 + b⁻¹ * l i) ≤ 216 * (1 + T / b) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨m, hm⟩ := Finite.exists_max l
  have h1 := h.tr
  have h2 := h.eqn
  rw [Fin.sum_univ_four] at h1 h2
  have h3 : ∀ i, i ≠ m → l i ≤ 5 * b := by
    intro i hi
    have e0 := hl 0
    have e1 := hl 1
    have e2 := hl 2
    have e3 := hl 3
    have hmi := hm i
    fin_cases m <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hi hmi ⊢
    · exact eig_pair T (l 0) (l 1) (l 2) (l 3) b (by linarith) (by linarith) hb e2 e3 hmi
    · exact eig_pair T (l 0) (l 2) (l 1) (l 3) b (by linarith) (by linarith) hb e1 e3 hmi
    · exact eig_pair T (l 0) (l 3) (l 1) (l 2) b (by linarith) (by linarith) hb e1 e2 hmi
    · exact eig_pair T (l 1) (l 0) (l 2) (l 3) b (by linarith) (by linarith) hb e2 e3 hmi
    · exact eig_pair T (l 1) (l 2) (l 0) (l 3) b (by linarith) (by linarith) hb e0 e3 hmi
    · exact eig_pair T (l 1) (l 3) (l 0) (l 2) b (by linarith) (by linarith) hb e0 e2 hmi
    · exact eig_pair T (l 2) (l 0) (l 1) (l 3) b (by linarith) (by linarith) hb e1 e3 hmi
    · exact eig_pair T (l 2) (l 1) (l 0) (l 3) b (by linarith) (by linarith) hb e0 e3 hmi
    · exact eig_pair T (l 2) (l 3) (l 0) (l 1) b (by linarith) (by linarith) hb e0 e1 hmi
    · exact eig_pair T (l 3) (l 0) (l 1) (l 2) b (by linarith) (by linarith) hb e1 e2 hmi
    · exact eig_pair T (l 3) (l 1) (l 0) (l 2) b (by linarith) (by linarith) hb e0 e2 hmi
    · exact eig_pair T (l 3) (l 2) (l 0) (l 1) b (by linarith) (by linarith) hb e0 e1 hmi
  have h0 : ∀ i, 0 ≤ 1 + b⁻¹ * l i := fun i => by
    have : b⁻¹ * (-b) ≤ b⁻¹ * l i := by have := hl i; gcongr
    have h5 : b⁻¹ * (-b) = -1 := by field_simp
    linarith
  rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 + b⁻¹ * l i) (Finset.mem_univ m)]
  have h4 : ∏ i ∈ Finset.univ.erase m, (1 + b⁻¹ * l i) ≤ ∏ _i ∈ Finset.univ.erase m, (6 : ℝ) := by
    refine Finset.prod_le_prod₀ (fun i _ => h0 i) fun i hi => ?_
    have h5 := h3 i (Finset.ne_of_mem_erase hi)
    have h6 : b⁻¹ * l i ≤ b⁻¹ * (5 * b) := by gcongr
    have h7 : b⁻¹ * (5 * b) = 5 := by field_simp
    linarith
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
    Fintype.card_fin] at h4
  have h5 : 1 + b⁻¹ * l m ≤ 1 + T / b := by
    have := (abs_le.mp (h.abs_le m)).2
    rw [div_eq_inv_mul]
    gcongr
  calc (1 + b⁻¹ * l m) * ∏ i ∈ Finset.univ.erase m, (1 + b⁻¹ * l i)
      ≤ (1 + T / b) * 6 ^ (4 - 1) := by
        have := h0 m
        have h6 : 0 ≤ ∏ i ∈ Finset.univ.erase m, (1 + b⁻¹ * l i) :=
          Finset.prod_nonneg fun i _ => h0 i
        gcongr
        linarith
    _ = 216 * (1 + T / b) := by norm_num; ring

private lemma pd_neg' (f : ℝ⁴ → ℝ) (v : ℝ⁴) : pd v (-f) = -pd v f := by
  funext x
  simp only [pd, Pi.neg_apply]
  rw [fderiv_neg]
  rfl

namespace IsSolution

variable {u : ℝ⁴ → ℝ} {Λ : ℝ} {x : ℝ⁴}

private lemma det_upper (h : IsSolution u Λ) {a : ℝ} (ha : 0 < a) (hx : x ∈ touchAbove u a) :
    |(ContinuousLinearMap.id ℝ ℝ⁴ - a⁻¹ • hessMap u x).det| ≤ 1 := by
  have hxB : x ∈ 𝔹 := closedBall_subset_ball (by norm_num) hx.1
  obtain ⟨e, l, hl⟩ := h.exists_eigenbasis hxB
  have hj := (h.jet hxB hl).toHessianEigenvalues
  rw [det_contact h.smooth hxB hl]
  have h0 : ∀ i, 0 ≤ 1 - a⁻¹ * l i := fun i => by
    have h1 := touchAbove_second h.smooth hx (e i)
    rw [hl, ite_eq_left rfl, e.norm_eq_one, one_pow, mul_one] at h1
    have h2 : a⁻¹ * l i ≤ a⁻¹ * a := by gcongr
    rw [inv_mul_cancel₀ ha.ne'] at h2
    linarith
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => h0 i)]
  refine prod_le_one _ h0 ?_
  have h1 : ∑ i, (1 - a⁻¹ * l i) = 4 - a⁻¹ * Δ u x := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hj.tr]
    simp
  have h2 : 0 < a⁻¹ * Δ u x := mul_pos (inv_pos.mpr ha) (h.pos x hxB)
  linarith

private lemma det_lower (h : IsSolution u Λ) {b : ℝ} (hb : 1 ≤ b) (hx : x ∈ touchAbove (-u) b) :
    |(ContinuousLinearMap.id ℝ ℝ⁴ - b⁻¹ • hessMap (-u) x).det| ≤ 216 * (1 + Δ u x / b) := by
  have hb0 : 0 < b := by linarith
  have hxB : x ∈ 𝔹 := closedBall_subset_ball (by norm_num) hx.1
  obtain ⟨e, l, hl⟩ := h.exists_eigenbasis hxB
  have hj := (h.jet hxB hl).toHessianEigenvalues
  have hl' : ∀ i j, pd (e j) (pd (e i) (-u)) x = if i = j then -l i else 0 := fun i j => by
    rw [pd_neg', pd_neg', Pi.neg_apply, hl]
    split_ifs <;> simp
  have hs : ContDiffOn ℝ ∞ (-u) 𝔹 := h.smooth.neg
  rw [det_contact hs hxB hl']
  have h1 : ∀ i, 1 - b⁻¹ * -l i = 1 + b⁻¹ * l i := fun i => by ring
  simp only [h1]
  have hlow : ∀ i, -b ≤ l i := fun i => by
    have h2 := touchAbove_second hs hx (e i)
    rw [hl', ite_eq_left rfl, e.norm_eq_one, one_pow, mul_one] at h2
    linarith
  have h0 : ∀ i, 0 ≤ 1 + b⁻¹ * l i := fun i => by
    have : b⁻¹ * (-b) ≤ b⁻¹ * l i := by have := hlow i; gcongr
    have h5 : b⁻¹ * (-b) = -1 := by field_simp
    linarith
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => h0 i)]
  exact prod_lower l _ b hj hb hlow

end IsSolution

/-! ### The integral of the Laplacian -/

-- The product of a cut-off function and a function which is smooth on the ball is smooth.
private lemma glue {g η : ℝ⁴ → ℝ} (hg : ContDiffOn ℝ ∞ g 𝔹) (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ 𝔹) : ContDiff ℝ ∞ (fun x => η x * g x) := by
  have h1 : ContDiffOn ℝ ∞ (fun x => η x * g x) (tsupport η)ᶜ :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have h2 := (hη.contDiffOn.mul hg).union_of_isOpen h1 isOpen_ball
    (isClosed_tsupport η).isOpen_compl
  rwa [Set.union_comm, Set.compl_subset_iff_union.mp (by rwa [compl_compl]), contDiffOn_univ] at h2

-- The integral of the Laplacian over a smaller ball is controlled by the gradient.
private lemma lap_l1 : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (u : ℝ⁴ → ℝ) (Λ : ℝ), IsSolution u Λ →
    ∫⁻ x in closedBall (0 : ℝ⁴) (1 / 4), ENNReal.ofReal (Δ u x) ≤ ENNReal.ofReal (C₀ * Λ) := by
  let η : ContDiffBump (0 : ℝ⁴) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hηs : tsupport η ⊆ 𝔹 := by
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (by norm_num)
  have hηd : ContDiff ℝ ∞ η := η.contDiff
  have hηc : HasCompactSupport η := η.hasCompactSupport
  have hdc : ∀ i, Continuous (pd (stdBasis i) η) := fun i =>
    (hηd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds : ∀ i, HasCompactSupport (pd (stdBasis i) η) := fun i =>
    hηc.fderiv_apply ℝ (stdBasis i)
  have hdi : ∀ i, Integrable (fun x => |pd (stdBasis i) η x|) := fun i =>
    ((hdc i).integrable_of_hasCompactSupport (hds i)).abs
  refine ⟨∑ i, ∫ x, |pd (stdBasis i) η x|,
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => abs_nonneg _, fun u Λ h => ?_⟩
  have hU : IsOpen 𝔹 := isOpen_ball
  have s1 : ∀ v, ContDiffOn ℝ ∞ (pd v u) 𝔹 := fun v => contDiffOn_pd hU h.smooth v
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (h.abs_le 0 (by simp))
  have hη0 : ∀ x, x ∉ 𝔹 → η x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hx' => hx (hηs hx')
  have hF0 : ∀ x, 0 ≤ η x * Δ u x := fun x => by
    by_cases hx : x ∈ 𝔹
    · exact mul_nonneg η.nonneg (h.pos x hx).le
    · rw [hη0 x hx, zero_mul]
  -- products of the cut-off function with functions which are smooth on the ball are integrable
  have hprod : ∀ g : ℝ⁴ → ℝ, ContDiffOn ℝ ∞ g 𝔹 → Integrable (fun x => η x * g x) := fun g hg =>
    (glue hg hηd hηs).continuous.integrable_of_hasCompactSupport hηc.mul_right
  have hprod' : ∀ i, Integrable (fun x => pd (stdBasis i) η x * pd (stdBasis i) u x) := fun i => by
    have h1 : ContDiff ℝ ∞ (pd (stdBasis i) η) :=
      contDiffOn_univ.mp (contDiffOn_pd isOpen_univ hηd.contDiffOn (stdBasis i))
    have h2 : tsupport (pd (stdBasis i) η) ⊆ 𝔹 :=
      (tsupport_fderiv_apply_subset ℝ (stdBasis i)).trans hηs
    exact (glue (s1 (stdBasis i)) h1 h2).continuous.integrable_of_hasCompactSupport
      (hds i).mul_right
  have hint : ∫ x, η x * Δ u x ≤ (∑ i, ∫ x, |pd (stdBasis i) η x|) * Λ := by
    have hid : ∀ x, η x * Δ u x = ∑ i, η x * pd (stdBasis i) (pd (stdBasis i) u) x := fun x => by
      by_cases hx : x ∈ 𝔹
      · rw [h.lap_eq stdBasis hx, Finset.mul_sum]
      · simp only [hη0 x hx, zero_mul, Finset.sum_const_zero]
    -- integration by parts
    have hparts : ∀ i, ∫ x, η x * pd (stdBasis i) (pd (stdBasis i) u) x
        = -∫ x, pd (stdBasis i) η x * pd (stdBasis i) u x := fun i =>
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hprod' i)
        (hprod _ (contDiffOn_pd hU (s1 _) _)) (hprod _ (s1 _))
        (fun x _ => hηd.differentiable (by simp) x)
        (fun x hx => ((s1 _).contDiffAt (hU.mem_nhds (hηs hx))).differentiableAt (by simp))
    simp only [hid]
    rw [integral_finsetSum _ fun i _ => hprod _ (contDiffOn_pd hU (s1 _) _), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hparts, ← integral_neg, ← integral_mul_const]
    refine integral_mono (hprod' i).neg ((hdi i).mul_const Λ) fun x => ?_
    change -(pd (stdBasis i) η x * pd (stdBasis i) u x) ≤ |pd (stdBasis i) η x| * Λ
    by_cases hx : x ∈ 𝔹
    · calc -(pd (stdBasis i) η x * pd (stdBasis i) u x)
          ≤ |pd (stdBasis i) η x * pd (stdBasis i) u x| := neg_le_abs _
        _ = |pd (stdBasis i) η x| * |pd (stdBasis i) u x| := abs_mul _ _
        _ ≤ |pd (stdBasis i) η x| * Λ := by
            have : |pd (stdBasis i) u x| ≤ Λ :=
              ((fderiv ℝ u x).unit_le_opNorm _ (stdBasis.norm_eq_one i).le).trans (h.grad_le x hx)
            gcongr
    · have h1 : pd (stdBasis i) η x = 0 := image_eq_zero_of_notMem_tsupport fun hx' =>
        hx (hηs (tsupport_fderiv_apply_subset ℝ (stdBasis i) hx'))
      rw [h1, zero_mul, neg_zero, abs_zero, zero_mul]
  calc ∫⁻ x in closedBall (0 : ℝ⁴) (1 / 4), ENNReal.ofReal (Δ u x)
      = ∫⁻ x in closedBall (0 : ℝ⁴) (1 / 4), ENNReal.ofReal (η x * Δ u x) := by
        refine setLIntegral_congr_fun isClosed_closedBall.measurableSet fun x hx => ?_
        have : η x = 1 := η.one_of_mem_closedBall hx
        rw [this, one_mul]
    _ ≤ ∫⁻ x, ENNReal.ofReal (η x * Δ u x) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x, η x * Δ u x) :=
        (ofReal_integral_eq_lintegral_ofReal (hprod _ h.smooth_lap) (Eventually.of_forall hF0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hint

/-! ### The touching set -/

private lemma touchAbove_mono {f : ℝ⁴ → ℝ} {a a' : ℝ} (h : a ≤ a') :
    touchAbove f a ⊆ touchAbove f a' := fun x hx =>
  ⟨hx.1, fun z hz => (hx.2 z hz).trans (by
    unfold quadPoly
    gcongr)⟩

private lemma le_of_ofReal_le_add {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞}
    (h : ENNReal.ofReal c ≤ m + ENNReal.ofReal (c / 2)) : ENNReal.ofReal (c / 2) ≤ m := by
  have h1 : ENNReal.ofReal c = ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [h1] at h
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h

-- For one opening `b`, which depends only on `Λ`, the set of points touched from below has measure
-- bounded below, uniformly for all solutions with the bound `Λ`.
private lemma lower_measure {Λ : ℝ} (hΛ : 0 < Λ) : ∃ b c : ℝ, 0 < c ∧ ∀ u, IsSolution u Λ →
    ENNReal.ofReal c ≤ volume (touchAbove (-u) b) := by
  obtain ⟨C₀, hC₀, hL⟩ := lap_l1
  set V₀ := (volume (closedBall (0 : ℝ⁴) (1 / 8))).toReal with hV₀
  have hVpos : 0 < V₀ := ENNReal.toReal_pos (measure_closedBall_pos _ _ (by norm_num)).ne'
    measure_closedBall_lt_top.ne
  obtain ⟨b, hb1, hb2, hb3⟩ : ∃ b : ℝ, 1 ≤ b ∧ 256 * Λ ≤ b ∧ 432 * C₀ * Λ ≤ b * V₀ := by
    refine ⟨max 1 (max (256 * Λ) (432 * C₀ * Λ / V₀)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), ?_⟩
    rw [← div_le_iff₀ hVpos]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hb0 : 0 < b := by linarith
  refine ⟨b, V₀ / 432, by positivity, fun u h => ?_⟩
  have hs : ContDiffOn ℝ ∞ (-u) 𝔹 := h.smooth.neg
  have hm : MeasurableSet (touchAbove (-u) b) := (isClosed_touchAbove hs).measurableSet
  have h1 := measure_contact hs (Λ := Λ) (fun x hx => by
    rw [Pi.neg_apply, abs_neg]; exact h.abs_le x hx) hb0 (δ := 1 / 8) (by norm_num) (by norm_num)
    (by linarith) (fun x hx => h.det_lower hb1 hx)
  rw [show (1 / 4 - 1 / 8 : ℝ) = 1 / 8 by norm_num] at h1
  have h2 : volume (closedBall (0 : ℝ⁴) (1 / 8)) = ENNReal.ofReal V₀ :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  rw [h2] at h1
  have h3 : ∫⁻ x in touchAbove (-u) b, ENNReal.ofReal (216 * (1 + Δ u x / b))
      ≤ ENNReal.ofReal 216 * volume (touchAbove (-u) b) + ENNReal.ofReal (V₀ / 2) := by
    calc ∫⁻ x in touchAbove (-u) b, ENNReal.ofReal (216 * (1 + Δ u x / b))
        ≤ ∫⁻ x in touchAbove (-u) b, (ENNReal.ofReal 216
            + ENNReal.ofReal (216 / b) * ENNReal.ofReal (Δ u x)) := by
          refine setLIntegral_mono' hm fun x hx => ?_
          have hT := h.pos x (closedBall_subset_ball (by norm_num) hx.1)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num)
            (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          ring
      _ = ENNReal.ofReal 216 * volume (touchAbove (-u) b)
          + ENNReal.ofReal (216 / b) * ∫⁻ x in touchAbove (-u) b, ENNReal.ofReal (Δ u x) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal 216 * volume (touchAbove (-u) b)
          + ENNReal.ofReal (216 / b) * ENNReal.ofReal (C₀ * Λ) := by
          gcongr
          exact (lintegral_mono_set touchAbove_subset).trans (hL u Λ h)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          gcongr
          rw [div_mul_eq_mul_div, div_le_iff₀ hb0]
          linarith
  have h4 := le_of_ofReal_le_add hVpos.le (h1.trans h3)
  have h5 : ENNReal.ofReal (V₀ / 2) = ENNReal.ofReal 216 * ENNReal.ofReal (V₀ / 432) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [h5] at h4
  exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).mp h4

-- The set of points not touched from above has small measure when the opening is large.
private lemma upper_measure {Λ : ℝ} (hΛ : 0 < Λ) {c : ℝ} (hc : 0 < c) :
    ∃ a : ℝ, ∀ u, IsSolution u Λ →
      volume (closedBall (0 : ℝ⁴) (1 / 4) \ touchAbove u a) ≤ ENNReal.ofReal c := by
  set κ := (volume (ball (0 : ℝ⁴) 1)).toReal with hκ
  have hκpos : 0 < κ := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  have hvol : ∀ r : ℝ, 0 ≤ r → volume (closedBall (0 : ℝ⁴) r) = ENNReal.ofReal (r ^ 4 * κ) := by
    intro r hr
    rw [Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ * κ ≤ c := by
    refine ⟨min (1 / 4) (c / κ), by positivity, min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ hκpos]
    exact min_le_right _ _
  refine ⟨4 * Λ / δ ^ 2, fun u h => ?_⟩
  have ha : 0 < 4 * Λ / δ ^ 2 := by positivity
  have h1 := measure_contact h.smooth h.abs_le ha hδ0 hδ1 (by field_simp; exact le_rfl)
    (D := fun _ => 1) (fun x hx => h.det_upper ha hx)
  rw [setLIntegral_const, ENNReal.ofReal_one, one_mul] at h1
  have hm : MeasurableSet (touchAbove u (4 * Λ / δ ^ 2)) :=
    (isClosed_touchAbove h.smooth).measurableSet
  have hfin : volume (touchAbove u (4 * Λ / δ ^ 2)) ≠ ⊤ :=
    ((measure_mono touchAbove_subset).trans_lt measure_closedBall_lt_top).ne
  rw [measure_sdiff touchAbove_subset hm.nullMeasurableSet hfin]
  refine (tsub_le_tsub_left h1 _).trans ?_
  rw [hvol _ (by norm_num), hvol _ (by linarith), ← ENNReal.ofReal_sub _ (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hδ2)
  rw [← sub_mul]
  gcongr
  have h3 : (1 / 4 : ℝ) ^ 4 - (1 / 4 - δ) ^ 4
      = δ * ((1 / 4) ^ 3 + (1 / 4) ^ 2 * (1 / 4 - δ) + 1 / 4 * (1 / 4 - δ) ^ 2
        + (1 / 4 - δ) ^ 3) := by ring
  rw [h3]
  have h4 : 0 ≤ 1 / 4 - δ := by linarith
  have h5 : 1 / 4 - δ ≤ 1 / 4 := by linarith
  calc δ * ((1 / 4) ^ 3 + (1 / 4) ^ 2 * (1 / 4 - δ) + 1 / 4 * (1 / 4 - δ) ^ 2 + (1 / 4 - δ) ^ 3)
      ≤ δ * ((1 / 4) ^ 3 + (1 / 4) ^ 2 * (1 / 4) + 1 / 4 * (1 / 4) ^ 2 + (1 / 4) ^ 3) := by gcongr
    _ ≤ δ * 1 := by gcongr; norm_num
    _ = δ := mul_one δ

/-- The points of `closedBall 0 (1 / 4)` at which paraboloids of opening `K` touch the graph of `u`
from above and from below on `closedBall 0 (1 / 2)`. -/
def touchBoth (u : ℝ⁴ → ℝ) (K : ℝ) : Set ℝ⁴ := touchAbove u K ∩ touchAbove (-u) K

/-- If `u` is smooth on the open unit ball, the set `touchBoth u K` is closed. -/
lemma isClosed_touchBoth {u : ℝ⁴ → ℝ} (hu : ContDiffOn ℝ ∞ u 𝔹) (K : ℝ) :
    IsClosed (touchBoth u K) :=
  (isClosed_touchAbove hu).inter (isClosed_touchAbove hu.neg)

/-- At `x ∈ touchBoth u K`, `u` is `K / 2 * ‖z - x‖ ^ 2`-close to its tangent for `‖z‖ ≤ 1 / 2`. -/
lemma touchBoth_bound {u : ℝ⁴ → ℝ} {K : ℝ} {x z : ℝ⁴} (hx : x ∈ touchBoth u K)
    (hz : z ∈ closedBall (0 : ℝ⁴) (1 / 2)) :
    |u z - u x - fderiv ℝ u x (z - x)| ≤ K / 2 * ‖z - x‖ ^ 2 := by
  have h1 := hx.1.2 z hz
  have h2 := hx.2.2 z hz
  simp only [quadPoly, zero_apply, zero_div, add_zero, fderiv_neg, neg_apply, Pi.neg_apply] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- For `Λ > 0` there are `K, c > 0` such that `volume (touchBoth u K) ≥ c` if `IsSolution u Λ`. -/
lemma touchBoth_measure {Λ : ℝ} (hΛ : 0 < Λ) : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ u, IsSolution u Λ →
    ENNReal.ofReal c ≤ volume (touchBoth u K) := by
  obtain ⟨b, c, hc, hb⟩ := lower_measure hΛ
  obtain ⟨a, ha⟩ := upper_measure hΛ (half_pos hc)
  refine ⟨max 1 (max a b), c / 2, by positivity, by positivity, fun u h => ?_⟩
  refine le_of_ofReal_le_add hc.le ?_
  have h1 : touchAbove (-u) b ⊆
      touchBoth u (max 1 (max a b)) ∪ (closedBall (0 : ℝ⁴) (1 / 4) \ touchAbove u a) := by
    intro x hx
    by_cases hxa : x ∈ touchAbove u a
    · exact Or.inl ⟨touchAbove_mono ((le_max_left _ _).trans (le_max_right _ _)) hxa,
        touchAbove_mono ((le_max_right _ _).trans (le_max_right _ _)) hx⟩
    · exact Or.inr ⟨hx.1, hxa⟩
  calc ENNReal.ofReal c ≤ volume (touchAbove (-u) b) := hb u h
    _ ≤ volume (touchBoth u (max 1 (max a b)))
        + volume (closedBall (0 : ℝ⁴) (1 / 4) \ touchAbove u a) :=
        (measure_mono h1).trans (measure_union_le _ _)
    _ ≤ _ := by gcongr; exact ha u h

end MathlibExt.Analysis.PDE.SigmaTwo.Internal
