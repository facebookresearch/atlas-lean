/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FoodChainInvasion.Sweep
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic flow driven by a continuous input

Put the initial log densities into the input. The differentiable unknown is then
the vector of cumulative densities. To solve its equation on a compact interval,
cap the exponentials and bound the solution independently of the cap.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams

open MathlibExt.Analysis.InnerProductSpace.ShiftFredholmIndex renaming extZeroFun → densityAt
open Set Real MathlibExt.Analysis.ODE.MaximalSolutionWanted
open scoped NNReal

variable {p : FoodChainParams} {T U B : ℝ} {u v q r : ℝ → State p}

/-- Log levels at time `t` for input `u` including initial values and cumulative
densities `q`. -/
def levels (p : FoodChainParams) (u q : ℝ → State p) (t : ℝ) : State p :=
  u t + p.logStep t (q t)

/-- Cumulative densities on `[0,T]`, starting at zero, with derivatives equal to the
exponentials of the log levels. Derivatives at the endpoints use the given continuation. -/
structure Segment (p : FoodChainParams) (u q : ℝ → State p) (T : ℝ) : Prop where
  start : q 0 = 0
  deriv : ∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => q s i) (exp (p.levels u q t i)) t

private def Subflow (p : FoodChainParams) (u q : ℝ → State p) (T : ℝ) : Prop :=
  q 0 = 0 ∧ ∀ t ∈ Icc 0 T, ∀ i, ∃ d, HasDerivAt (fun s => q s i) d t ∧
    0 ≤ d ∧ d ≤ exp (p.levels u q t i)

private lemma subflow (h : p.Segment u q T) : p.Subflow u q T :=
  ⟨h.start, fun t ht i => ⟨_, h.deriv t ht i, (exp_pos _).le, le_rfl⟩⟩

private lemma sub_mono (h : p.Subflow u q T) (i : Fin p.n) :
    MonotoneOn (fun s => q s i) (Icc 0 T) := by
  have hd (t) (ht : t ∈ Icc 0 T) := (h.2 t ht i).choose_spec
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).1.differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hd t (interior_subset ht)).1.deriv]
  exact (hd t (interior_subset ht)).2.1

private lemma sub_nonneg_at (h : p.Subflow u q T) (ht : 0 ≤ T) (i : Fin p.n) :
    0 ≤ q T i := by
  simpa [h.1] using sub_mono h i (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

/-- Cumulative densities are nondecreasing on the solution interval. -/
theorem Segment.mono (h : p.Segment u q T) (i : Fin p.n) :
    MonotoneOn (fun s => q s i) (Icc 0 T) := sub_mono (subflow h) i

/-- Each initial subinterval carries the restriction of a solution. -/
theorem Segment.restrict (h : p.Segment u q T) {t : ℝ} (ht : t ≤ T) : p.Segment u q t :=
  ⟨h.start, fun s hs => h.deriv s ⟨hs.1, hs.2.trans ht⟩⟩

/-- Subtracting the cumulative value at a restart time `s` gives the solution with
input shifted by the log increment through `s`. -/
theorem Segment.restart (h : p.Segment u q T) {s : ℝ} (hs : 0 ≤ s) :
    p.Segment (fun t => u (s + t) + p.logStep s (q s))
      (fun t => q (s + t) - q s) (T - s) := by
  refine ⟨by simp, ?_⟩
  intro t ht i
  have hst : s + t ∈ Icc 0 T := ⟨add_nonneg hs ht.1, by linarith [ht.2]⟩
  have hd := ((h.deriv _ hst i).comp t ((hasDerivAt_id' t).const_add s)).sub_const (q s i)
  have he : p.levels (fun t => u (s + t) + p.logStep s (q s)) (fun t => q (s + t) - q s) t i =
      p.levels u q (s + t) i := by
    simp only [levels, logStep, Pi.add_apply, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  rw [he]
  simpa [Function.comp_def] using hd

private lemma pred_nonneg (p : FoodChainParams) (i : Fin p.n) : 0 ≤ p.pred i := by
  rcases (show i.val + 1 ≤ p.n from i.isLt).eq_or_lt with he | hl
  · exact (p.hpredLast _ he).ge
  exact (p.hpred _ hl).le

private lemma upper_row (p : FoodChainParams) (t : ℝ) (ht : 0 ≤ t) (x : State p)
    (hx : ∀ i, 0 ≤ x i) (i : Fin p.n) :
    p.logStep t x i + p.comp i * x i ≤ |p.chainRHS p.n le_rfl i| * t +
      (if 0 < i.val then p.conv i * densityAt x (i.val - 1) else 0) := by
  have hn : 0 ≤ densityAt x (i.val + 1) := by
    unfold densityAt
    split
    · exact hx _
    · exact le_rfl
  rw [logStep, chainMatrix_row]
  linarith [mul_nonneg (pred_nonneg p i) hn,
    mul_le_mul_of_nonneg_right (neg_le_abs (p.chainRHS p.n le_rfl i)) ht]

private lemma integral_bound (h : p.Subflow u q T) (ht : 0 ≤ T) (i : Fin p.n)
    (hU : 0 ≤ U) (hb : ∀ t ∈ Icc 0 T, p.levels u q t i + p.comp i * q t i ≤ U) :
    p.comp i * q T i ≤ U + p.comp i * T := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa [h.1] using hU
  let f (t : ℝ) := exp (p.comp i * q t i)
  have hd (t) (h' : t ∈ Icc 0 T) := ((h.2 t h' i).choose_spec.1.const_mul (p.comp i)).exp
  obtain ⟨t, hto, he⟩ := exists_deriv_eq_slope f ht
    (fun t h' => (hd t h').continuousAt.continuousWithinAt)
    (fun t h' => (hd t (Ioo_subset_Icc_self h')).differentiableAt.differentiableWithinAt)
  have htc := Ioo_subset_Icc_self hto
  obtain ⟨d, hder, _, hle⟩ := h.2 t htc i
  have hc := p.hcomp i i.isLt
  have hf : f T - 1 ≤ p.comp i * exp U * T := by
    have hz : f 0 = 1 := by simp [f, h.1]
    rw [hz, sub_zero] at he
    unfold f at he
    rw [(hder.const_mul (p.comp i)).exp.deriv] at he
    apply (div_le_iff₀ ht).mp
    rw [← he]
    calc
      _ ≤ exp (p.comp i * q t i) * (p.comp i * exp (p.levels u q t i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hc.le) (exp_pos _).le
      _ = p.comp i * exp (p.levels u q t i + p.comp i * q t i) := by rw [exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hb t htc)) hc.le
  apply exp_le_exp.mp
  rw [exp_add]
  change f T ≤ _
  linarith [one_le_exp_iff.mpr hU,
    mul_le_mul_of_nonneg_left (add_one_le_exp (p.comp i * T)) (exp_pos U).le]

private lemma coord_bound (p : FoodChainParams) (i : ℕ) (hi : i < p.n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u q T U}, p.Subflow u q T → 0 ≤ T → 0 ≤ U →
      (∀ t ∈ Icc 0 T, ∀ l, u t l ≤ U) → q T ⟨i, hi⟩ ≤ C * (T + U) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let l : Fin p.n := ⟨i, hi⟩
    obtain ⟨D, hD, hprev⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ {u q T U}, p.Subflow u q T → 0 ≤ T → 0 ≤ U →
        (∀ t ∈ Icc 0 T, ∀ j, u t j ≤ U) →
        (if 0 < i then p.conv i * densityAt (q T) (i - 1) else 0) ≤ D * (T + U) := by
      by_cases hi0 : 0 < i
      · have hlt := Nat.sub_lt hi0 (show 0 < 1 by decide)
        obtain ⟨K, hK, h⟩ := ih _ hlt (hlt.trans hi)
        have hv := p.hconv i hi0 hi
        refine ⟨p.conv i * K, mul_nonneg hv.le hK, ?_⟩
        intro u q T U hs ht hu hb
        rw [ite_eq_left hi0, densityAt, dite_eq_left (hlt.trans hi), mul_assoc]
        exact mul_le_mul_of_nonneg_left (h hs ht hu hb) hv.le
      refine ⟨0, le_rfl, ?_⟩
      intros
      simp [hi0]
    let A := |p.chainRHS p.n le_rfl l|
    have hA : 0 ≤ A := abs_nonneg _
    have hc := p.hcomp i hi
    refine ⟨(1 + A + D + p.comp i) / p.comp i, by positivity, ?_⟩
    intro u q T U h ht hu hb
    have hu' : 0 ≤ (1 + A + D) * (T + U) := by positivity
    have hrow (t : ℝ) (ht' : t ∈ Icc 0 T) :
        p.levels u q t l + p.comp l * q t l ≤ (1 + A + D) * (T + U) := by
      have hs : p.Subflow u q t := ⟨h.1, fun s hst => h.2 s ⟨hst.1, hst.2.trans ht'.2⟩⟩
      have hpr := hprev hs ht'.1 hu fun s hst => hb s ⟨hst.1, hst.2.trans ht'.2⟩
      have hr := upper_row p t ht'.1 (q t) (sub_nonneg_at hs ht'.1) l
      change u t l + p.logStep t (q t) l + p.comp l * q t l ≤ _
      change _ ≤ A * t + (if 0 < i then p.conv i * densityAt (q t) (i - 1) else 0) at hr
      linarith [hb t ht' l, mul_le_mul_of_nonneg_left ht'.2 hA,
        mul_le_mul_of_nonneg_left ht'.2 hD, mul_nonneg hA hu]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have hb' := integral_bound h ht l hu' hrow
    change p.comp i * q T ⟨i, hi⟩ ≤ _ + p.comp i * T at hb'
    linarith [mul_nonneg hc.le hu]

private lemma uniform_sub_bound (p : FoodChainParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u q T U}, p.Subflow u q T → 0 ≤ T → 0 ≤ U →
      (∀ t ∈ Icc 0 T, ∀ l, u t l ≤ U) →
      ‖q T‖ + ‖p.logStep T (q T)‖ ≤ C * (T + U) := by
  choose K hK hb using fun i : Fin p.n => coord_bound p i i.isLt
  let A := (p.chainMatrix p.n).mulVecLin.toContinuousLinearMap
  let b := p.chainRHS p.n le_rfl
  refine ⟨1 + ‖K‖ + ‖A‖ * ‖K‖ + ‖b‖, by positivity, ?_⟩
  intro u q T U h ht hu hinput
  have hq : ‖q T‖ ≤ ‖K‖ * (T + U) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg_at h ht i)]
    have hki : K i ≤ ‖K‖ := (le_abs_self _).trans (norm_le_pi_norm K i)
    exact (hb i h ht hu hinput).trans (mul_le_mul_of_nonneg_right hki (add_nonneg ht hu))
  have he : p.logStep T (q T) = A (q T) - T • b := by
    funext l
    change _ - _ * T = _ - T * _
    rw [mul_comm _ T]
    rfl
  rw [he]
  have hnorm := norm_sub_le (A (q T)) (T • b)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hnorm
  linarith [A.le_opNorm (q T), mul_le_mul_of_nonneg_left hq (norm_nonneg A),
    mul_nonneg (norm_nonneg b) hu]

/-- A constant depending only on the chain bounds the norms of cumulative densities
and log increments by a multiple of `T + U` when `T,U ≥ 0` and all inputs are at most `U`. -/
theorem segment_bound (p : FoodChainParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u q T U}, p.Segment u q T → 0 ≤ T → 0 ≤ U →
      (∀ t ∈ Icc 0 T, ∀ l, u t l ≤ U) →
      ‖q T‖ + ‖p.logStep T (q T)‖ ≤ C * (T + U) := by
  obtain ⟨C, hc, h⟩ := uniform_sub_bound p
  exact ⟨C, hc, fun {_ _ _ _} hs => h (subflow hs)⟩

private lemma exp_lip {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |exp x - exp y| ≤ exp M * |x - y| := by
  have aux (x y : ℝ) (hx : x ≤ M) (hy : y ≤ x) : exp x - exp y ≤ exp M * |x - y| := by
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (y - x)) (exp_pos x).le
    rw [exp_sub, div_mul_cancel₀ _ (exp_pos _).ne'] at he
    rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    linarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (sub_nonneg.mpr hy)]
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h))]
    exact aux _ _ hx h
  rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h))]
  exact aux _ _ hy h

private lemma capped (p : FoodChainParams) (u : ℝ → State p) (hu : Continuous u) (M : ℝ) :
    ∃ q, q 0 = 0 ∧ ∀ t, ∀ i, HasDerivAt (fun s => q s i)
      (exp (min (p.levels u q t i) M)) t := by
  let A := (p.chainMatrix p.n).mulVecLin.toContinuousLinearMap
  let b := p.chainRHS p.n le_rfl
  let F (t : ℝ) (x : State p) : State p :=
    fun i => exp (min (u t i + (A x i - b i * t)) M)
  have hf : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    apply continuous_pi
    intro i
    fun_prop
  let K : ℝ≥0 := ⟨exp M * ‖A‖, by positivity⟩
  have hl (t : ℝ) : LipschitzWith K (F t) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    let a (x : State p) := u t i + (A x i - b i * t)
    rw [Real.norm_eq_abs]
    apply (exp_lip (min_le_right (a x) M) (min_le_right (a y) M)).trans
    change _ ≤ exp M * ‖A‖ * ‖x - y‖
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hc := (LipschitzWith.id.min_const M).dist_le_mul (a x) (a y)
    simp only [Real.dist_eq, id, NNReal.coe_one, one_mul] at hc
    refine hc.trans ?_
    dsimp [a]
    rw [add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]
    have ha := (norm_le_pi_norm (A (x - y)) i).trans (A.le_opNorm _)
    simpa [Real.norm_eq_abs] using ha
  obtain ⟨q, ⟨hq, hd⟩, _⟩ := ode_global_exists_of_global_lipschitz F 0 0 K hf hl
  exact ⟨q, hq, fun t i => hasDerivAt_pi.mp (hd t) i⟩

/-- On every finite interval any continuous input, including the initial log values,
admits a cumulative density solution. -/
theorem segment_exists (p : FoodChainParams) (u : ℝ → State p) (hu : Continuous u) (T : ℝ) :
    ∃ q, p.Segment u q T := by
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn : ContinuousOn u (Icc (0 : ℝ) T))
  obtain ⟨C, hC, hb⟩ := uniform_sub_bound p
  let M := |U| + C * (T + |U|)
  obtain ⟨q, hq, hd⟩ := capped p u hu M
  refine ⟨q, hq, ?_⟩
  intro t ht i
  have hs : p.Subflow u q t := ⟨hq, fun s _ l =>
    ⟨_, hd s l, (exp_pos _).le, exp_le_exp.mpr (min_le_left _ _)⟩⟩
  have hle (s : ℝ) (hs : s ∈ Icc 0 t) (l : Fin p.n) : u s l ≤ |U| :=
    (le_abs_self _).trans ((norm_le_pi_norm (u s) l).trans
      ((hU s ⟨hs.1, hs.2.trans ht.2⟩).trans (le_abs_self U)))
  have hx := hb hs ht.1 (abs_nonneg U) hle
  have hl := norm_le_pi_norm (p.logStep t (q t)) i
  rw [Real.norm_eq_abs] at hl
  have hy : p.levels u q t i ≤ M := by
    change u t i + p.logStep t (q t) i ≤ |U| + C * (T + |U|)
    linarith [hle t ⟨ht.1, le_rfl⟩ i, norm_nonneg (q t), le_abs_self (p.logStep t (q t) i),
      mul_le_mul_of_nonneg_left ht.2 hC.le]
  simpa only [min_eq_left hy] using hd t i

/-- On bounded time intervals with log levels bounded above, the difference of
cumulative densities is at most a constant times elapsed time times the uniform
input discrepancy. The constant depends only on the chain and the two bounds. -/
theorem segment_stability (p : FoodChainParams) (M L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u v q r T δ}, p.Segment u q T → p.Segment v r T →
      0 ≤ T → T ≤ L → 0 ≤ δ → (∀ t ∈ Icc 0 T, ‖u t - v t‖ ≤ δ) →
      (∀ t ∈ Icc 0 T, ∀ i, p.levels u q t i ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ i, p.levels v r t i ≤ M) → ‖q T - r T‖ ≤ C * T * δ := by
  let A := (p.chainMatrix p.n).mulVecLin.toContinuousLinearMap
  let K := 1 + exp M * ‖A‖
  have hk : 0 < K := by unfold K; positivity
  refine ⟨exp M * exp (K * L), by positivity, ?_⟩
  intro u v q r T δ hq hr ht hl hδ hd hM hM'
  let f (s) := q s - r s
  let g (s : ℝ) : State p := fun i => exp (p.levels u q s i) - exp (p.levels v r s i)
  have hf (s) (hs : s ∈ Icc 0 T) : HasDerivAt f (g s) s :=
    hasDerivAt_pi.mpr fun i => (hq.deriv s hs i).sub (hr.deriv s hs i)
  have hb (s) (hs : s ∈ Ico 0 T) : ‖g s‖ ≤ K * ‖f s‖ + exp M * δ := by
    have hs' := Ico_subset_Icc_self hs
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    refine (exp_lip (hM s hs' i) (hM' s hs' i)).trans ?_
    have he : p.levels u q s i - p.levels v r s i = (u s - v s) i + A (f s) i := by
      rw [show A (f s) = A (q s) - A (r s) from map_sub A _ _]
      simp only [levels, logStep, Pi.add_apply, Pi.sub_apply]
      change _ + (A (q s) i - _) - (_ + (A (r s) i - _)) = _
      ring
    rw [he]
    have hu := (norm_le_pi_norm (u s - v s) i).trans (hd s hs')
    have ha := (norm_le_pi_norm (A (f s)) i).trans (A.le_opNorm _)
    rw [Real.norm_eq_abs] at ha hu
    have hx := (abs_add_le _ _).trans (add_le_add hu ha)
    unfold K
    linarith [mul_le_mul_of_nonneg_left hx (exp_pos M).le, norm_nonneg (f s)]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (show ‖f 0‖ ≤ 0 by simp [f, hq.start, hr.start]) hb T (right_mem_Icc.mpr ht)
  simp only [sub_zero, gronwallBound_of_K_ne_0 hk.ne', zero_mul, zero_add] at h
  apply h.trans
  have hex : exp (K * T) - 1 ≤ K * T * exp (K * L) := by
    have aux := mul_le_mul_of_nonneg_right (add_one_le_exp (-(K * T))) (exp_pos (K * T)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at aux
    linarith [mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hk.le))
      (mul_nonneg hk.le ht)]
  apply (mul_le_mul_of_nonneg_left hex (show 0 ≤ exp M * δ / K by positivity)).trans
  field_simp
  exact le_rfl

/-- Two cumulative density solutions with the same continuous input agree on `[0,T]`. -/
theorem Segment.unique (h : p.Segment u q T) (g : p.Segment u r T) (hu : Continuous u) :
    EqOn q r (Icc 0 T) := by
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn : ContinuousOn u (Icc (0 : ℝ) T))
  obtain ⟨K, hK, hb⟩ := p.segment_bound
  have bound {v : ℝ → State p} (hv : p.Segment u v T) (t : ℝ) (ht : t ∈ Icc 0 T)
      (i : Fin p.n) : p.levels u v t i ≤ |U| + K * (T + |U|) := by
    have hle (s : ℝ) (hs : s ∈ Icc 0 t) (l : Fin p.n) : u s l ≤ |U| :=
      (le_abs_self _).trans ((norm_le_pi_norm (u s) l).trans
        ((hU s ⟨hs.1, hs.2.trans ht.2⟩).trans (le_abs_self U)))
    have hx := hb (hv.restrict ht.2) ht.1 (abs_nonneg U) hle
    have hl := norm_le_pi_norm (p.logStep t (v t)) i
    rw [Real.norm_eq_abs] at hl
    change u t i + p.logStep t (v t) i ≤ _
    nlinarith [hle t ⟨ht.1, le_rfl⟩ i, norm_nonneg (v t), le_abs_self (p.logStep t (v t) i), ht.2]
  obtain ⟨C, _, hC⟩ := p.segment_stability (|U| + K * (T + |U|)) T
  intro t ht
  have hh := hC (h.restrict ht.2) (g.restrict ht.2) ht.1 ht.2 le_rfl (by simp)
    (fun s hs => bound h s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs => bound g s ⟨hs.1, hs.2.trans ht.2⟩)
  simpa [sub_eq_zero] using hh

private lemma level_barrier (h : p.Segment u q T) (i : Fin p.n) {A : ℝ}
    (hA : 1 ≤ A) (ht : (p.n : ℝ)⁻¹ ≤ T)
    (hu : ∀ t ∈ Icc 0 T, u T i - u t i ≤ B)
    (hs : ∀ t ∈ Icc (T - (p.n : ℝ)⁻¹) T,
      p.logStep 1 (fun l => exp (p.levels u q t l)) i + p.comp i * exp (p.levels u q t i) ≤ A) :
    p.levels u q T i ≤ B + 1 + log (p.n / p.comp i) + log A := by
  have hn : (1 : ℝ) ≤ p.n := by exact_mod_cast (show 1 ≤ p.n by have := p.hn; omega)
  have hn' : (0 : ℝ) < p.n := lt_of_lt_of_le zero_lt_one hn
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hc := p.hcomp _ i.isLt
  let d := (p.n : ℝ)⁻¹ / A
  have hd : 0 < d := by unfold d; positivity
  have hle : d ≤ (p.n : ℝ)⁻¹ := div_le_self (by positivity) hA
  let z (s : ℝ) := p.logStep s (q s) i
  let f (s : ℝ) := exp (A * (s - T) + z T - z s)
  have hmem {s} (hst : s ∈ Icc (T - d) T) : s ∈ Icc 0 T :=
    ⟨by linarith [hst.1], hst.2⟩
  have hder (s) (hst : s ∈ Icc (T - d) T) :
      HasDerivAt f (f s * (A - p.logStep 1 (fun l => exp (p.levels u q s l)) i)) s := by
    have hz : HasDerivAt z (p.logStep 1 (fun l => exp (p.levels u q s l)) i) s := by
      simp only [z, logStep, Matrix.mulVec, dotProduct]
      apply HasDerivAt.sub _ ((hasDerivAt_id' s).const_mul _)
      exact HasDerivAt.fun_sum fun l _ => (h.deriv s (hmem hst) l).const_mul _
    have hf := (((((hasDerivAt_id' s).sub_const T).const_mul A).add_const (z T)).sub hz).exp
    simpa only [f, Pi.sub_apply, mul_one] using hf
  obtain ⟨s, hso, he⟩ := exists_deriv_eq_slope f (show T - d < T by linarith)
    (fun t ht' => (hder t ht').continuousAt.continuousWithinAt)
    (fun t ht' => (hder t (Ioo_subset_Icc_self ht')).differentiableAt.differentiableWithinAt)
  have hsc := Ioo_subset_Icc_self hso
  have hsd : -1 ≤ A * (s - T) := by
    have hd' : A * d = (p.n : ℝ)⁻¹ := mul_div_cancel₀ _ ha.ne'
    linarith [inv_le_one_of_one_le₀ hn, mul_le_mul_of_nonneg_left hsc.1 ha.le]
  have hlow : p.comp i * exp (p.levels u q T i - (B + 1)) ≤ deriv f s := by
    rw [(hder s hsc).deriv]
    calc
      _ ≤ p.comp i * exp ((A * (s - T) + z T - z s) + p.levels u q s i) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        apply exp_le_exp.mpr
        change u T i + z T - (B + 1) ≤ _ + (u s i + z s)
        linarith [hu s (hmem hsc)]
      _ = f s * (p.comp i * exp (p.levels u q s i)) := by unfold f; rw [exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        linarith [hs s ⟨by linarith [hsc.1], hsc.2⟩]) (exp_pos _).le
  rw [he, show T - (T - d) = d by ring] at hlow
  have hf : f T = 1 := by simp [f]
  have hfin : p.comp i * exp (p.levels u q T i - (B + 1)) ≤ (p.n : ℝ) * A := by
    apply hlow.trans
    rw [div_le_iff₀ hd, hf, show (p.n : ℝ) * A * d = 1 by unfold d; field_simp]
    exact sub_le_self _ (exp_pos _).le
  rw [add_assoc (B + 1)]
  apply sub_le_iff_le_add'.mp
  apply exp_le_exp.mp
  rw [exp_add, exp_log (by positivity), exp_log ha, div_mul_eq_mul_div, le_div_iff₀ hc]
  rwa [mul_comm]

private lemma delayed_coord (p : FoodChainParams) (i : ℕ) (hi : i < p.n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u q T B}, p.Segment u q T → ((i : ℝ) + 1) * (p.n : ℝ)⁻¹ ≤ T →
      0 ≤ B → (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ l, u t l - u s l ≤ B) →
      p.levels u q T ⟨i, hi⟩ ≤ C * (1 + B) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let l : Fin p.n := ⟨i, hi⟩
    let a := |p.chainRHS p.n le_rfl l|
    let b := 1 + a + |p.conv i|
    let e := log ((p.n : ℝ) / p.comp i)
    have ha : 0 ≤ a := abs_nonneg _
    have hb : 1 ≤ b := by unfold b; linarith [abs_nonneg (p.conv i)]
    have hn : 0 < (p.n : ℝ) := by exact_mod_cast (show 0 < p.n by have := p.hn; omega)
    obtain ⟨K, hK, hprev⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ {u q T B}, p.Segment u q T →
        (i : ℝ) * (p.n : ℝ)⁻¹ ≤ T → 0 ≤ B →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ l, u t l - u s l ≤ B) →
        (if 0 < i then p.conv i * densityAt (fun j => exp (p.levels u q T j)) (i - 1) else 0)
          ≤ |p.conv i| * exp (K * (1 + B)) := by
      cases i with
      | zero =>
        refine ⟨0, le_rfl, ?_⟩
        intros
        simp
      | succ i =>
        obtain ⟨K, hK, hk⟩ := ih i (by omega) (by omega)
        refine ⟨K, hK, ?_⟩
        intro u q T B hs ht hB hu
        rw [Nat.cast_succ] at ht
        simp only [Nat.succ_pos, ↓reduceIte, densityAt, Nat.add_sub_cancel,
          show i < p.n by omega, ↓reduceDIte]
        exact mul_le_mul (le_abs_self _) (exp_le_exp.mpr (hk hs ht hB hu)) (exp_pos _).le
          (abs_nonneg _)
    refine ⟨1 + |e| + |log b| + K, by positivity, ?_⟩
    intro u q T B hs ht hB hu
    have ht' : (p.n : ℝ)⁻¹ ≤ T := by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (inv_pos.mpr hn).le]
    have ht0 := (inv_pos.mpr hn).le.trans ht'
    have hex : 1 ≤ exp (K * (1 + B)) := one_le_exp_iff.mpr (by positivity)
    have hA : 1 ≤ b * exp (K * (1 + B)) := one_le_mul_of_one_le_of_one_le hb hex
    have he := level_barrier hs l hA ht' (fun t h' => hu T (right_mem_Icc.mpr ht0) t h' l)
    have hy : p.levels u q T l ≤ B + 1 + e + log (b * exp (K * (1 + B))) := by
      apply he
      intro t ht''
      have hdelay : (i : ℝ) * (p.n : ℝ)⁻¹ ≤ t := by linarith [ht''.1]
      have hp := hprev (hs.restrict ht''.2) hdelay hB (fun t h1 s h2 =>
        hu t ⟨h1.1, h1.2.trans ht''.2⟩ s ⟨h2.1, h2.2.trans ht''.2⟩)
      apply (upper_row p 1 zero_le_one (fun j => exp (p.levels u q t j))
        (fun j => (exp_pos _).le) l).trans
      change a * 1 + (if 0 < i then p.conv i * densityAt _ (i - 1) else 0) ≤ _
      unfold b
      linarith [mul_le_mul_of_nonneg_left hex ha]
    rw [log_mul (by linarith : b ≠ 0) (exp_pos _).ne', log_exp] at hy
    change p.levels u q T l ≤ _
    linarith [le_abs_self e, le_abs_self (log b), mul_nonneg (abs_nonneg e) hB,
      mul_nonneg (abs_nonneg (log b)) hB]

/-- After one time unit, log levels are bounded above by a constant depending only
on the chain times one plus any nonnegative bound on the coordinate oscillations
of the input. No bound on the initial levels is needed. -/
theorem delayed_bound (p : FoodChainParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u q T B}, p.Segment u q T → 1 ≤ T → 0 ≤ B →
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ l, u t l - u s l ≤ B) →
      ∀ i, p.levels u q T i ≤ C * (1 + B) := by
  choose C _ hC using fun i : Fin p.n => delayed_coord p i i.isLt
  refine ⟨1 + ‖C‖, by positivity, ?_⟩
  intro u q T B h ht hB hu i
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast (show 0 < p.n by have := p.hn; omega)
  have ht' : ((i.val : ℝ) + 1) * (p.n : ℝ)⁻¹ ≤ T := by
    apply le_trans _ ht
    rw [← div_eq_mul_inv, div_le_iff₀ hn, one_mul]
    exact_mod_cast (show i.val + 1 ≤ p.n from i.isLt)
  apply (hC i h ht' hB hu).trans
  have hci : C i ≤ ‖C‖ := (le_abs_self _).trans (norm_le_pi_norm C i)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams
