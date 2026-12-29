/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellTensor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The localization operator

For a fixed initial law the expectations under its Gaussian tilts solve a backward
heat equation with drift. This file uses just derivatives on coordinate lines:
the product rule supplies the correction terms in the equations for moments.
-/

open MeasureTheory Real Set Filter Topology Finset
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace MathlibExt.Probability.ThinShell.Localization

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {t : ℝ} {b : Fin n → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "FieldFn" => E → ℝ → ℝ

/-- The restriction of a function `u` on `ℝⁿ × ℝ` to the line through `c` in the `i`-th coordinate
direction, at the fixed time `t`: the function `s ↦ u (c + s eᵢ) t`. -/
@[expose] public def line (u : FieldFn) (c : E) (t : ℝ) (i : Fin n) (s : ℝ) :=
  u (c + EuclideanSpace.single i s) t

/-- At `s = 0`, the restriction of `u` to a coordinate line through `c` is `u c t`. -/
@[simp] public lemma line_zero (u : FieldFn) (c : E) (t : ℝ) (i : Fin n) :
    line u c t i 0 = u c t := by
  have h : EuclideanSpace.single i (0 : ℝ) = 0 := by
    ext j
    simp [EuclideanSpace.single, PiLp.single_apply]
  simp [line, h]

/-- The `i`-th partial derivative in space of `u` at `(c, t)` (`0` if it does not exist). -/
@[expose] public def slopeAt (c : E) (t : ℝ) (u : FieldFn) (i : Fin n) : ℝ := deriv (line u c t i) 0

/-- The localization operator with drift `b`: the value of `∂ₜ u + Δ u / 2 + ∑ᵢ bᵢ ∂ᵢ u` at
`(c, t)`, with the derivatives in space taken along the coordinate lines through `c`. -/
@[expose] public def op (b : Fin n → ℝ) (c : E) (t : ℝ) (u : FieldFn) : ℝ :=
  deriv (u c) t + ∑ i, (deriv (deriv (line u c t i)) 0 / 2 + b i * slopeAt c t u i)

/-- A function `u` on `ℝⁿ × ℝ` is regular at `(c, t)` when it is differentiable in time there and,
on every coordinate line through `c` at time `t`, it is differentiable with a derivative that is
differentiable at `c`. -/
public structure Regular (c : E) (t : ℝ) (u : FieldFn) : Prop where
  /-- `u` is differentiable in time at `(c, t)`. -/
  time : DifferentiableAt ℝ (u c) t
  /-- `u` is differentiable on every coordinate line through `c` at time `t`. -/
  space : ∀ i, Differentiable ℝ (line u c t i)
  /-- `u` is twice differentiable at `c` on every coordinate line through `c` at time `t`. -/
  twice : ∀ i, DifferentiableAt ℝ (deriv (line u c t i)) 0

variable {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}

/-- The difference of two functions that are regular at `(c, t)` is regular there. -/
public lemma Regular.sub (hu : Regular c t u) (hv : Regular c t v) :
    Regular c t (fun x s => u x s - v x s) := by
  refine ⟨hu.time.sub hv.time, fun i => (hu.space i).sub (hv.space i), fun i => ?_⟩
  change DifferentiableAt ℝ (deriv (line u c t i - line v c t i)) 0
  rw [show deriv (line u c t i - line v c t i) = _ from
    funext fun s => deriv_sub (hu.space i s) (hv.space i s)]
  exact (hu.twice i).sub (hv.twice i)

/-- The localization operator of the difference of two functions that are regular at `(c, t)` is the
difference of their images. -/
public lemma Regular.op_sub (hu : Regular c t u) (hv : Regular c t v) (b : Fin n → ℝ) :
    op b c t (fun x s => u x s - v x s) = op b c t u - op b c t v := by
  unfold op slopeAt
  rw [add_sub_add_comm, ← sum_sub_distrib]
  congr 1
  · exact deriv_sub hu.time hv.time
  refine sum_congr rfl fun i _ => ?_
  change deriv (deriv (line u c t i - line v c t i)) 0 / 2 +
    b i * deriv (line u c t i - line v c t i) 0 = _
  have e : deriv (line u c t i - line v c t i) =
      deriv (line u c t i) - deriv (line v c t i) := funext fun s =>
    deriv_sub (hu.space i s) (hv.space i s)
  rw [e, deriv_sub (hu.twice i) (hv.twice i)]
  simp only [Pi.sub_apply]
  ring

/-- The product of two functions that are regular at `(c, t)` is regular there. -/
public lemma Regular.mul (hu : Regular c t u) (hv : Regular c t v) :
    Regular c t (fun x s => u x s * v x s) := by
  refine ⟨hu.time.mul hv.time, fun i => (hu.space i).mul (hv.space i), fun i => ?_⟩
  change DifferentiableAt ℝ (deriv (line u c t i * line v c t i)) 0
  rw [show deriv (line u c t i * line v c t i) = _ from
    funext fun s => deriv_mul (hu.space i s) (hv.space i s)]
  exact ((hu.twice i).mul (hv.space i 0)).add ((hu.space i 0).mul (hv.twice i))

/-- The product rule for the partial derivatives in space of two functions that are regular at
`(c, t)`. -/
public lemma Regular.slope_mul (hu : Regular c t u) (hv : Regular c t v) (i : Fin n) :
    slopeAt c t (fun x s => u x s * v x s) i =
      slopeAt c t u i * v c t + u c t * slopeAt c t v i := by
  unfold slopeAt
  change deriv (line u c t i * line v c t i) 0 = _
  rw [deriv_mul (hu.space i 0) (hv.space i 0), line_zero, line_zero]

/-- The product rule for the localization operator: for `u` and `v` regular at `(c, t)`, the image
of `u v` is `(op u) v + u (op v) + ∑ᵢ (∂ᵢ u) (∂ᵢ v)`. -/
public lemma Regular.op_mul (hu : Regular c t u) (hv : Regular c t v) (b : Fin n → ℝ) :
    op b c t (fun x s => u x s * v x s) =
      op b c t u * v c t + u c t * op b c t v + ∑ i, slopeAt c t u i * slopeAt c t v i := by
  unfold op
  rw [add_mul, mul_add, sum_mul, mul_sum, add_add_add_comm, add_assoc,
    ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  · exact deriv_mul hu.time hv.time
  refine sum_congr rfl fun i _ => ?_
  rw [hu.slope_mul hv]
  change deriv (deriv (line u c t i * line v c t i)) 0 / 2 + _ = _
  rw [show deriv (line u c t i * line v c t i) = _ from
    funext fun s => deriv_mul (hu.space i s) (hv.space i s)]
  have hd := (((hu.twice i).hasDerivAt.mul (hv.space i 0).hasDerivAt).add
    ((hu.space i 0).hasDerivAt.mul (hv.twice i).hasDerivAt)).deriv
  change deriv ((deriv (line u c t i) * line v c t i) +
    (line u c t i * deriv (line v c t i))) 0 / 2 + _ = _
  rw [hd]
  simp only [slopeAt, line_zero]
  ring

lemma Regular.div (hu : Regular c t u) (hv : Regular c t v) (h : ∀ x s, v x s ≠ 0) :
    Regular c t (fun x s => u x s / v x s) := by
  have hz (i s) : line v c t i s ≠ 0 := h _ _
  refine ⟨hu.time.div hv.time (h _ _), fun i => (hu.space i).div (hv.space i) (hz i),
    fun i => ?_⟩
  change DifferentiableAt ℝ (deriv (line u c t i / line v c t i)) 0
  rw [show deriv (line u c t i / line v c t i) = _ from
    funext fun s => deriv_div (hu.space i s) (hv.space i s) (hz i s)]
  exact (((hu.twice i).mul (hv.space i 0)).sub ((hu.space i 0).mul (hv.twice i))).div
    ((hv.space i 0).pow 2) (pow_ne_zero _ (hz i 0))

variable {ι : Type*} [Fintype ι] {U : ι → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}

/-- A finite sum of functions that are regular at `(c, t)` is regular there. -/
public lemma Regular.sum (h : ∀ i, Regular c t (U i)) :
    Regular c t (fun x s => ∑ i, U i x s) := by
  refine ⟨DifferentiableAt.fun_sum (fun i _ => (h i).time),
    fun j a => DifferentiableAt.fun_sum (fun i _ => (h i).space j a), fun j => ?_⟩
  have he : deriv (line (fun x s => ∑ i, U i x s) c t j) =
      fun s => ∑ i, deriv (line (U i) c t j) s := funext fun s =>
    (HasDerivAt.fun_sum (u := univ) (fun i _ => ((h i).space j s).hasDerivAt)).deriv
  rw [he]
  exact DifferentiableAt.fun_sum fun i _ => (h i).twice j

/-- The localization operator of a finite sum of functions that are regular at `(c, t)` is the sum
of their images. -/
public lemma Regular.op_sum (h : ∀ i, Regular c t (U i)) (b : Fin n → ℝ) :
    op b c t (fun x s => ∑ i, U i x s) = ∑ i, op b c t (U i) := by
  unfold op slopeAt
  have he (j) : deriv (line (fun x s => ∑ i, U i x s) c t j) =
      fun s => ∑ i, deriv (line (U i) c t j) s := funext fun s =>
    (HasDerivAt.fun_sum (u := univ) (fun i _ => ((h i).space j s).hasDerivAt)).deriv
  conv_rhs => rw [sum_add_distrib, sum_comm (f := fun (i : ι) (j : Fin n) =>
    deriv (deriv (line (U i) c t j)) 0 / 2 + b j * deriv (line (U i) c t j) 0)]
  congr 1
  · exact (HasDerivAt.fun_sum (fun i _ => (h i).time.hasDerivAt)).deriv
  refine sum_congr rfl fun j _ => ?_
  rw [he, (HasDerivAt.fun_sum (u := univ) (fun i _ => ((h i).twice j).hasDerivAt)).deriv,
    sum_div, mul_sum, sum_add_distrib]

/-- The restriction of a function of time alone to a coordinate line is constant. -/
@[simp] public lemma line_timeFn (c : E) (f : ℝ → ℝ) (i : Fin n) :
    line (fun _ s => f s) c t i = (fun _ => f t) := rfl

/-- A function of time alone that is differentiable at `t` is regular at `(c, t)`. -/
public lemma regular_timeFn (c : E) {f : ℝ → ℝ} (h : DifferentiableAt ℝ f t) :
    Regular c t (fun _ s => f s) := by
  refine ⟨h, fun _ => differentiable_const _, fun i => ?_⟩
  simp only [line_timeFn, deriv_const']
  exact differentiableAt_const _

/-- The localization operator of a function of time alone is its derivative. -/
public lemma op_timeFn (b : Fin n → ℝ) (c : E) (t : ℝ) (f : ℝ → ℝ) :
    op b c t (fun _ s => f s) = deriv f t := by simp [op, slopeAt]

/-- For `u` regular at `(c, t)` and a function `f` of time that is differentiable at `t`, the image
of `f u` under the localization operator is `f' u + f (op u)`. -/
public lemma Regular.op_time_mul (hu : Regular c t u) (b : Fin n → ℝ) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f t) :
    op b c t (fun x s => f s * u x s) = deriv f t * u c t + f t * op b c t u := by
  rw [(regular_timeFn c hf).op_mul hu b, op_timeFn]
  simp [slopeAt]

/-- For `u` regular at `(c, t)`, the image of `u * u` under the localization operator is
`2 u (op u) + ∑ᵢ (∂ᵢ u)²`. -/
public lemma Regular.op_sq (hu : Regular c t u) (b : Fin n → ℝ) :
    op b c t (fun x s => u x s * u x s) =
      2 * u c t * op b c t u + ∑ i, slopeAt c t u i ^ 2 := by
  rw [hu.op_mul hu]
  simp_rw [sq]
  ring

lemma Regular.op_drift (b : Fin n → ℝ) (c : E) (t : ℝ) (u : FieldFn) :
    op b c t u = op 0 c t u + ∑ i, b i * slopeAt c t u i := by
  simp [op, sum_add_distrib, add_assoc]

private lemma second_nonpos {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h2 : DifferentiableAt ℝ (deriv f) 0) (hm : ∀ s, f s ≤ f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  have h0 : deriv f 0 = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall hm)
  by_contra! hpos
  have hnear := h2.hasDerivAt.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  obtain ⟨δ, hd, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope f hd hf.continuous.continuousOn hf.differentiableOn
  have hp := hδ hs
  change 0 < s⁻¹ • (deriv f (0 + s) - deriv f 0) at hp
  rw [zero_add, h0, sub_zero, smul_eq_mul, he, sub_zero] at hp
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.1.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm δ)) hd.le))

lemma Regular.op_nonpos (hu : Regular c t u) (b : Fin n → ℝ)
    (hx : ∀ x, u x t ≤ u c t) (ht : ∀ᶠ s in 𝓝[>] 0, u c (t + s) ≤ u c t) :
    op b c t u ≤ 0 := by
  refine add_nonpos (le_of_tendsto hu.time.hasDerivAt.tendsto_slope_zero_right ?_)
    (sum_nonpos fun i _ => ?_)
  · filter_upwards [ht, self_mem_nhdsWithin] with s h hs
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (show 0 < s from hs).le)
      (sub_nonpos.mpr h)
  · have hm (s) : line u c t i s ≤ line u c t i 0 := by rw [line_zero]; exact hx _
    have he : slopeAt c t u i = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall hm)
    rw [he, mul_zero, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg (second_nonpos (hu.space i) (hu.twice i) hm) (by norm_num)

/-! ### A maximum principle only on the positive set -/

private def weight (c : E) := 1 + ‖c‖ ^ 2

private lemma weight_line (c : E) (i : Fin n) :
    line (fun x _ => weight x) c t i = fun s => weight c + 2 * c i * s + s ^ 2 := by
  funext s
  dsimp only [line, weight]
  rw [norm_add_sq_real, real_inner_comm, EuclideanSpace.inner_single_left,
    EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  simp only [conj_trivial]
  ring

private lemma deriv_weight (c : E) (t : ℝ) (i : Fin n) (s : ℝ) :
    HasDerivAt (line (fun x _ => weight x) c t i) (2 * c i + 2 * s) s := by
  rw [weight_line]
  convert (((hasDerivAt_id' s).const_mul (2 * c i)).const_add (weight c)).add
    ((hasDerivAt_id' s).pow 2) using 1
  norm_num

private lemma deriv₂_weight (c : E) (t : ℝ) (i : Fin n) :
    HasDerivAt (deriv (line (fun x _ => weight x) c t i)) 2 0 := by
  rw [show deriv (line (fun x _ => weight x) c t i) = _ from
    funext fun s => (deriv_weight c t i s).deriv]
  simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (2 * c i))

private lemma regular_weight (c : E) (t : ℝ) : Regular c t (fun x _ => weight x) :=
  ⟨differentiableAt_const _, fun i s => (deriv_weight c t i s).differentiableAt,
    fun i => (deriv₂_weight c t i).differentiableAt⟩

private lemma op_weight {M : ℝ} (hb : (∑ i, b i ^ 2) ≤ M) (hM : 0 ≤ M) :
    op b c t (fun x _ => weight x) ≤ (n + M + 1) * weight c := by
  have h₁ : (∑ i, b i * (2 * c i)) ≤ M + ‖c‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine le_trans ?_ (add_le_add_left hb _)
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (b i - c i)]
  have d₁ (i : Fin n) := (deriv_weight c t i 0).deriv
  have d₂ (i : Fin n) := (deriv₂_weight c t i).deriv
  simp only [op, slopeAt, deriv_const, d₂, d₁, mul_zero, add_zero, zero_add, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold weight
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + M by positivity) (sq_nonneg ‖c‖)]

/-- **A maximum principle on the positive set.** For `T > 0` and `M ≥ 0`, there is no continuous
function `u` on `ℝⁿ × ℝ` that is bounded above on the times `[0, T]`, is positive at `(0, 0)`, is at
most `u 0 0 / 2` at time `T`, and is, at every point with time in `[0, T)` where it is positive,
regular with a positive image under the localization operator for some drift of squared norm at most
`M`. -/
public theorem compare {T A M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hcont : Continuous (fun p : E × ℝ => u p.1 p.2))
    (hup : ∀ x, ∀ s ∈ Icc 0 T, u x s ≤ A) (hp : 0 < u 0 0)
    (hend : ∀ x, u x T ≤ u 0 0 / 2)
    (hsub : ∀ x, ∀ s ∈ Ico 0 T, 0 < u x s → Regular x s u ∧
      ∃ b, (∑ i, b i ^ 2) ≤ M ∧ 0 < op b x s u) : False := by
  let a := (n : ℝ) + M + 1
  have ha : 0 ≤ a := by unfold a; positivity
  let g (s : ℝ) := (u 0 0 / 2) * exp (-a * s)
  have hg (s) : 0 < g s := by unfold g; positivity
  have hd (s) : HasDerivAt g (-a * g s) s := by
    unfold g
    convert (((hasDerivAt_id' s).const_mul (-a)).exp.const_mul (u 0 0 / 2)) using 1
    ring
  let w (x : E) (s : ℝ) := g s * weight x
  let R := √(max A 0 / g T)
  have hR : 0 ≤ R := sqrt_nonneg _
  let K := Metric.closedBall (0 : E) R ×ˢ Icc 0 T
  have hk : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have ho : ((0 : E), (0 : ℝ)) ∈ K := ⟨Metric.mem_closedBall_self hR, le_rfl, hT.le⟩
  have hwc : Continuous (fun p : E × ℝ => w p.1 p.2) := by unfold w g weight; fun_prop
  obtain ⟨⟨x,s⟩, hm, hmax⟩ := hk.exists_isMaxOn ⟨_, ho⟩ (hcont.sub hwc).continuousOn
  have hval : u 0 0 / 2 ≤ u x s - w x s := by
    have h : u 0 0 - w 0 0 ≤ u x s - w x s := hmax ho
    simpa [w, g, weight, sub_half] using h
  have hs : s ∈ Icc 0 T := hm.2
  have hw (y : E) (r : ℝ) : 0 < w y r := mul_pos (hg _) (by unfold weight; positivity)
  have hsT : s < T := lt_of_le_of_ne hs.2 fun he => by
    subst s
    linarith [hend x, hw x T]
  have hall (y : E) (r : ℝ) (hr : r ∈ Icc 0 T) : u y r - w y r ≤ u x s - w x s := by
    by_cases hy : ‖y‖ ≤ R
    · exact hmax (show (y, r) ∈ K from ⟨by simpa [Metric.mem_closedBall] using hy, hr⟩)
    have hgw : g T ≤ g r := by
      unfold g
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hr.2 (neg_nonpos.mpr ha))) (by positivity)
    have hfar : max A 0 < g T * ‖y‖ ^ 2 := by
      rw [mul_comm, ← div_lt_iff₀ (hg T)]
      exact (sqrt_lt' (hR.trans_lt (not_le.mp hy))).mp (not_le.mp hy)
    have hyw : g T * ‖y‖ ^ 2 ≤ w y r :=
      mul_le_mul hgw (le_add_of_nonneg_left zero_le_one) (sq_nonneg _) (hg r).le
    linarith [hup y r hr, le_max_left A 0]
  obtain ⟨hu, b, hb, hbpos⟩ := hsub x s ⟨hs.1, hsT⟩ (by linarith [hw x s])
  have hwr : Regular x s w := (regular_timeFn _ (hd s).differentiableAt).mul (regular_weight _ _)
  have hwop : op b x s w ≤ 0 := by
    rw [show w = (fun y r => g r * (fun z (_ : ℝ) => weight z) y r) from rfl,
      (regular_weight x s).op_time_mul b (hd s).differentiableAt, (hd s).deriv]
    have hq : op b x s (fun y _ => weight y) ≤ a * weight x := op_weight hb hM
    linarith [mul_le_mul_of_nonneg_left hq (hg s).le]
  have hineq := (hu.sub hwr).op_nonpos b (fun y => hall y s hs) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hsT))] with r hr hrT
    exact hall x (s + r) ⟨add_nonneg hs.1 (le_of_lt hr), by linarith [show r < T - s from hrT]⟩)
  rw [hu.op_sub hwr] at hineq
  linarith

/-! ### Exponential moments solve the backward heat equation -/

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ}

private def raw (μ : Measure E) (f : E → ℝ) (c : E) (t : ℝ) :=
  ∫ x, exp (shellTilt c t x) * f x ∂μ

/-- The integral of `f` against `μ.tilted (shellTilt c t)`. If `μ ≠ 0`, the weight
`exp (⟪c, x⟫ - t ‖x‖² / 2)` is integrable for `μ` and `f` is integrable for the tilted measure, this
is the expectation of `f` under the Gaussian tilt of `μ` at `(c, t)`, the probability measure with
density proportional to that weight with respect to `μ`. -/
@[expose] public def ev (μ : Measure E) (f : E → ℝ) (c : E) (t : ℝ) :=
  ∫ x, f x ∂μ.tilted (shellTilt c t)

/-- The integral of the `i`-th coordinate against `μ.tilted (shellTilt c t)`. If `μ ≠ 0`, the weight
`exp (⟪c, x⟫ - t ‖x‖² / 2)` is integrable for `μ` and the coordinates are integrable for the tilted
measure, this is the `i`-th coordinate of the barycentre of the Gaussian tilt of `μ` at `(c, t)`. -/
@[expose] public def drift (μ : Measure E) (c : E) (t : ℝ) (i : Fin n) := ev μ (fun x => x i) c t

private lemma ev_eq (μ : Measure E) (f : E → ℝ) :
    ev μ f = fun c t => raw μ f c t / raw μ (fun _ => 1) c t := by
  funext c t
  simp only [ev, raw, integral_tilted, smul_eq_mul, mul_one, div_mul_eq_mul_div, integral_div]

variable [IsFiniteMeasure μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
include ha

/-- A continuous function is integrable for a finite measure supported in a closed ball around the
origin. -/
public lemma int_cont (hf : Continuous f) : Integrable f μ := by
  have hi := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall 0 R)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ha] at hi

private lemma raw_cont (hf : Continuous f) : Continuous (fun p : E × ℝ => raw μ f p.1 p.2) := by
  have h := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun p : E × ℝ => fun x => exp (shellTilt p.1 p.2 x) * f x)
    (by unfold Function.uncurry shellTilt; fun_prop) (isCompact_closedBall (0 : E) R)
  rwa [Measure.restrict_eq_self_of_ae_mem ha] at h

private lemma int_deriv {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ s x, HasDerivAt (fun r => F r x) (G s x) s) (s : ℝ) :
    HasDerivAt (fun r => ∫ x, F r x ∂μ) (∫ x, G s x ∂μ) s := by
  obtain ⟨a, h⟩ := ((isCompact_closedBall s 1).prod (isCompact_closedBall (0 : E) R)
    ).exists_bound_of_continuousOn hg.continuousOn
  have hf' (r) : Continuous (F r) := hf.comp (continuous_const.prodMk continuous_id)
  have hg' (r) : Continuous (G r) := hg.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Metric.closedBall_mem_nhds s zero_lt_one) (Eventually.of_forall fun r =>
      (hf' r).aestronglyMeasurable) (int_cont ha (hf' s)) (hg' s).aestronglyMeasurable
      ?_ (integrable_const a) (ae_of_all _ fun x r _ => hd r x)).2
  filter_upwards [ha] with x hx using fun r hr => h (r, x) ⟨hr, hx⟩

private lemma raw_time (hf : Continuous f) (c : E) (t : ℝ) :
    HasDerivAt (raw μ f c) (raw μ (fun x => -(‖x‖ ^ 2 / 2) * f x) c t) t := by
  refine int_deriv ha (F := fun s x => exp (shellTilt c s x) * f x)
    (G := fun s x => exp (shellTilt c s x) * (-(‖x‖ ^ 2 / 2) * f x))
    (by unfold Function.uncurry shellTilt; fun_prop)
    (by unfold Function.uncurry shellTilt; fun_prop)
    (fun s x => ?_) t
  unfold shellTilt
  convert (((((hasDerivAt_id' s).mul_const (‖x‖ ^ 2)).div_const 2).const_sub
    ⟪c, x⟫).exp.mul_const (f x)) using 1
  ring

private lemma raw_line (hf : Continuous f) (c : E) (t : ℝ) (i : Fin n) (s : ℝ) :
    HasDerivAt (line (raw μ f) c t i) (line (raw μ (fun x => x i * f x)) c t i s) s := by
  have he (r : ℝ) (x : E) : shellTilt (c + EuclideanSpace.single i r) t x =
      shellTilt c t x + r * x i := by
    rw [shellTilt, shellTilt, inner_add_left, EuclideanSpace.inner_single_left, conj_trivial]
    ring
  unfold line raw
  simp_rw [he]
  refine int_deriv ha (F := fun r x => exp (shellTilt c t x + r * x i) * f x)
    (G := fun r x => exp (shellTilt c t x + r * x i) * (x i * f x))
    (by unfold Function.uncurry shellTilt; fun_prop)
    (by unfold Function.uncurry shellTilt; fun_prop)
    (fun r x => ?_) s
  convert ((((hasDerivAt_id' r).mul_const (x i)).const_add
    (shellTilt c t x)).exp.mul_const (f x)) using 1
  ring

private lemma raw_line_eq (hf : Continuous f) (c : E) (t : ℝ) (i : Fin n) :
    deriv (line (raw μ f) c t i) = line (raw μ (fun x => x i * f x)) c t i :=
  funext fun s => (raw_line ha hf c t i s).deriv

private lemma raw_regular (hf : Continuous f) (c : E) (t : ℝ) : Regular c t (raw μ f) := by
  refine ⟨(raw_time ha hf c t).differentiableAt, fun i s =>
    (raw_line ha hf c t i s).differentiableAt, fun i => ?_⟩
  rw [raw_line_eq ha hf]
  exact (raw_line ha (by fun_prop) c t i 0).differentiableAt

private lemma raw_slope (hf : Continuous f) (c : E) (t : ℝ) (i : Fin n) :
    slopeAt c t (raw μ f) i = raw μ (fun x => x i * f x) c t := by
  rw [slopeAt, raw_line_eq ha hf, line_zero]

private lemma raw_op (hf : Continuous f) (c : E) (t : ℝ) : op 0 c t (raw μ f) = 0 := by
  have d (i) : deriv (deriv (line (raw μ f) c t i)) 0 =
      raw μ (fun x => x i * (x i * f x)) c t := by
    rw [raw_line_eq ha hf, raw_line_eq ha (by fun_prop), line_zero]
  simp only [op, Pi.zero_apply, zero_mul, add_zero, d, (raw_time ha hf c t).deriv]
  have hi (i : Fin n) : Integrable (fun x => exp (shellTilt c t x) * (x i * (x i * f x))) μ :=
    int_cont ha (by unfold shellTilt; fun_prop)
  unfold raw
  rw [← sum_div, ← integral_finsetSum _ (fun i _ => hi i), ← integral_div,
    ← integral_add (int_cont ha (by unfold shellTilt; fun_prop))
      ((integrable_finsetSum _ (fun i _ => hi i)).div_const 2)]
  convert integral_zero E ℝ (μ := μ) using 1
  apply integral_congr_ae
  filter_upwards with x
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [← mul_assoc (x _) (x _) (f x), ← sq, ← mul_sum, ← sum_mul]
  ring

variable [NeZero μ]

private lemma raw_pos (c : E) (t : ℝ) : 0 < raw μ (fun _ => 1) c t := by
  simp only [raw, mul_one]
  exact integral_exp_pos (int_cont ha (by unfold shellTilt; fun_prop))

/-- For a nonzero finite measure supported in a ball and a continuous function `f`, the expectation
of `f` under the Gaussian tilts is a continuous function of `(c, t)`. -/
public lemma ev_cont (hf : Continuous f) : Continuous (fun p : E × ℝ => ev μ f p.1 p.2) := by
  rw [ev_eq]
  exact (raw_cont ha hf).div (raw_cont ha continuous_const) fun p => (raw_pos ha _ _).ne'

/-- For a nonzero finite measure supported in a ball and a continuous function `f`, the expectation
of `f` under the Gaussian tilts is regular at every `(c, t)`. -/
public lemma ev_regular (hf : Continuous f) (c : E) (t : ℝ) : Regular c t (ev μ f) := by
  rw [ev_eq]
  exact (raw_regular ha hf _ _).div (raw_regular ha continuous_const _ _) fun x s =>
    (raw_pos ha x s).ne'

private lemma raw_eq (f : E → ℝ) : raw μ f = fun x s => raw μ (fun _ => 1) x s * ev μ f x s := by
  funext x s
  rw [ev_eq]
  exact (mul_div_cancel₀ _ (raw_pos ha x s).ne').symm

private lemma raw_slope_one (c : E) (t : ℝ) (i : Fin n) :
    slopeAt c t (raw μ (fun _ => 1)) i = raw μ (fun _ => 1) c t * drift μ c t i := by
  rw [raw_slope ha continuous_const]
  simp only [mul_one, drift]
  exact congrFun (congrFun (raw_eq ha (fun x => x i)) c) t

/-- For a nonzero finite measure supported in a ball and a continuous function `f`, the `i`-th
partial derivative in `c` of the expectation of `f` under the Gaussian tilts is the covariance of
`xᵢ` and `f` under the tilt. -/
public lemma ev_slope (hf : Continuous f) (c : E) (t : ℝ) (i : Fin n) :
    slopeAt c t (ev μ f) i = ev μ (fun x => x i * f x) c t - ev μ f c t * drift μ c t i := by
  have h := raw_slope ha hf c t i
  rw [raw_eq ha f, (raw_regular ha continuous_const c t).slope_mul (ev_regular ha hf c t),
    raw_slope_one ha, raw_eq ha (fun x => x i * f x)] at h
  apply mul_left_cancel₀ (raw_pos ha c t).ne'
  linarith

/-- For a nonzero finite measure supported in a ball and a continuous function `f`, the expectation
of `f` under the Gaussian tilts solves the backward heat equation with drift: its image under the
localization operator, with the barycentre of the tilt as drift, is `0`. -/
public lemma ev_op (hf : Continuous f) (c : E) (t : ℝ) : op (drift μ c t) c t (ev μ f) = 0 := by
  have h := raw_op ha hf c t
  rw [raw_eq ha f, (raw_regular ha continuous_const c t).op_mul (ev_regular ha hf c t),
    raw_op ha continuous_const, zero_mul, zero_add] at h
  simp_rw [raw_slope_one ha, mul_assoc] at h
  rw [← mul_sum, ← mul_add] at h
  rw [Regular.op_drift]
  exact (mul_eq_zero.mp h).resolve_left (raw_pos ha c t).ne'

/-! ### The two estimates for the generator -/

private def V (μ : Measure E) (x : E) (s : ℝ) : ℝ :=
  ev μ (fun y => ‖y‖ ^ 2) x s - ev μ (fun y => ‖y‖) x s * ev μ (fun y => ‖y‖) x s

private def S (μ : Measure E) (x : E) (s : ℝ) : ℝ :=
  secondMass (μ.tilted (shellTilt x s))

/-- The Gaussian tilts of a nonzero finite measure supported in a ball are probability measures. -/
public lemma tilted_prob (c : E) (t : ℝ) : IsProbabilityMeasure (μ.tilted (shellTilt c t)) :=
  isProbabilityMeasure_tilted (int_cont ha (by unfold shellTilt; fun_prop))

omit [IsFiniteMeasure μ] [NeZero μ] in
/-- The Gaussian tilts of a measure supported in a ball are supported in the same ball. -/
public lemma tilted_ae (c : E) (t : ℝ) : ∀ᵐ x ∂μ.tilted (shellTilt c t),
    x ∈ Metric.closedBall 0 R := ha.filter_mono (tilted_absolutelyContinuous μ _).ae_le

private lemma V_eq (c : E) (t : ℝ) :
    V μ c t = ∫ x, (‖x‖ - ev μ (fun y => ‖y‖) c t) ^ 2 ∂μ.tilted (shellTilt c t) := by
  let ν := μ.tilted (shellTilt c t)
  have : IsProbabilityMeasure ν := tilted_prob ha c t
  have hi {f : E → ℝ} (hf : Continuous f) : Integrable f ν := int_cont (tilted_ae ha c t) hf
  change (∫ x, ‖x‖ ^ 2 ∂ν) - (∫ x, ‖x‖ ∂ν) * (∫ x, ‖x‖ ∂ν) =
    ∫ x, (‖x‖ - ∫ y, ‖y‖ ∂ν) ^ 2 ∂ν
  simp_rw [sub_sq]
  rw [integral_add (hi (by fun_prop)) (integrable_const _),
    integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_mul_const,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

private lemma V_nonneg (c : E) (t : ℝ) : 0 ≤ V μ c t := by
  rw [V_eq ha]
  exact integral_nonneg fun _ => sq_nonneg _

private lemma V_le (c : E) (t : ℝ) : V μ c t ≤ R ^ 2 := by
  have := tilted_prob ha c t
  unfold V
  refine (sub_le_self _ (mul_self_nonneg _)).trans ?_
  have hle : ev μ (fun y => ‖y‖ ^ 2) c t ≤ ∫ _ : E, R ^ 2 ∂μ.tilted (shellTilt c t) := by
    apply integral_mono_ae (int_cont (tilted_ae ha c t) (by fun_prop)) (integrable_const _)
    filter_upwards [tilted_ae ha c t] with y hy
    exact pow_le_pow_left₀ (norm_nonneg y) (by simpa [Metric.mem_closedBall] using hy) 2
  simpa using hle

/-- For a nonzero finite measure on `ℝⁿ` supported in the closed ball of radius `R` around the
origin, the squared norm of the barycentre of every Gaussian tilt is at most `n R²`. -/
public lemma drift_le (c : E) (t : ℝ) : (∑ i, drift μ c t i ^ 2) ≤ n * R ^ 2 := by
  have := tilted_prob ha c t
  refine le_trans ?_ (le_of_eq (show (∑ _ : Fin n, R ^ 2) = n * R ^ 2 by simp))
  apply sum_le_sum
  intro i _
  have h : ‖drift μ c t i‖ ≤ R := by
    unfold drift ev
    have hle : ∀ᵐ x ∂μ.tilted (shellTilt c t), ‖x i‖ ≤ R := by
      filter_upwards [tilted_ae ha c t] with x hx
      have h : x i ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      have h' : |x i| ≤ ‖x‖ := by nlinarith [sq_abs (x i), norm_nonneg x]
      rw [Real.norm_eq_abs]
      exact h'.trans (by simpa [Metric.mem_closedBall] using hx)
    simpa using norm_integral_le_of_norm_le_const hle
  rw [Real.norm_eq_abs] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma V_regular (c : E) (t : ℝ) : Regular c t (V μ) :=
  (ev_regular ha (continuous_norm.pow 2) c t).sub
    ((ev_regular ha continuous_norm c t).mul (ev_regular ha continuous_norm c t))

private lemma op_V (c : E) (t : ℝ) : -√(S μ c t) * V μ c t ≤ op (drift μ c t) c t (V μ) := by
  have := tilted_prob ha c t
  have hr := ev_regular ha continuous_norm c t
  have hr2 := ev_regular ha (continuous_norm.pow 2) c t
  let m := ev μ (fun x => ‖x‖) c t
  have h := weighted_firstMoment_sq_le (isCompact_closedBall _ _) (tilted_ae ha c t)
    (f := fun x => ‖x‖ - m) (by fun_prop)
  have he (i : Fin n) : slopeAt c t (ev μ (fun x => ‖x‖)) i =
      ∫ x, x i * (‖x‖ - m) ∂μ.tilted (shellTilt c t) := by
    rw [ev_slope ha continuous_norm]
    simp_rw [mul_sub]
    rw [integral_sub (int_cont (tilted_ae ha c t) (by fun_prop))
      (int_cont (tilted_ae ha c t) (by fun_prop)), integral_mul_const, mul_comm m]
    rfl
  change _ ≤ op _ c t (fun x s => ev μ ((fun y : E => ‖y‖) ^ 2) x s -
    ev μ (fun y => ‖y‖) x s * ev μ (fun y => ‖y‖) x s)
  rw [hr2.op_sub (hr.mul hr), hr.op_sq, ev_op ha (continuous_norm.pow 2),
    ev_op ha continuous_norm, mul_zero, zero_add, zero_sub, neg_mul, neg_le_neg_iff, V_eq ha]
  simp_rw [he]
  exact h

private lemma S_regular (c : E) (t : ℝ) : Regular c t (S μ) := by
  let B (i j : Fin n) := ev μ (fun x => x i * x j)
  have h (i j) : Regular c t (B i j) := ev_regular ha (by fun_prop) _ _
  have hs := Regular.sum (U := fun i x s => ∑ j, B i j x s * B i j x s)
    fun i => Regular.sum (U := fun j x s => B i j x s * B i j x s) fun j => (h i j).mul (h i j)
  unfold S
  simpa only [secondMass, B, ev, sq] using hs

variable {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsLogConcaveDensity p)
  (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x)))
include hp hd

private lemma tV_le (c : E) (ht : 0 ≤ t) : t * V μ c t ≤ 16 := by
  have := tilted_prob ha c t
  rw [V_eq ha]
  exact (hp.midpointBound_tilted hd c t).radius_variance ht
    (fun hf => int_cont (tilted_ae ha c t) hf)

private lemma op_S (c : E) (ht : 0 ≤ t) :
    op (drift μ c t) c t (S μ) ≤ 1154 * √(S μ c t) * S μ c t := by
  have := tilted_prob ha c t
  let B (i j : Fin n) := ev μ (fun x => x i * x j)
  have h (i j) : Regular c t (B i j) := ev_regular ha (by fun_prop) _ _
  have he : S μ = fun x s => ∑ i, ∑ j, B i j x s * B i j x s := by
    funext x s
    simp only [S, secondMass, B, ev, sq]
  have hrow (i) := Regular.sum (U := fun j x s => B i j x s * B i j x s)
    fun j => (h i j).mul (h i j)
  have hsq (i j) : op (drift μ c t) c t (fun x s => B i j x s * B i j x s) =
      ∑ k, (ev μ (fun x => x k * (x i * x j)) c t - B i j c t * drift μ c t k) ^ 2 := by
    rw [(h i j).op_sq, show op (drift μ c t) c t (B i j) = 0 from ev_op ha (by fun_prop) _ _,
      mul_zero, zero_add]
    exact sum_congr rfl fun k _ => congrArg (· ^ 2) (ev_slope ha (by fun_prop) c t k)
  have hrow' (i) := Regular.op_sum (U := fun j x s => B i j x s * B i j x s)
    (fun j => (h i j).mul (h i j)) (drift μ c t)
  rw [he, Regular.op_sum (U := fun i x s => ∑ j, B i j x s * B i j x s) hrow]
  simp_rw [hrow', hsq]
  have hm := (hp.midpointBound_tilted hd c t).sum_covariance_sq_le ht
    (isCompact_closedBall 0 R) (tilted_ae ha c t)
  simpa only [B, drift, ev, secondMass, sq] using hm

/-! ### A polynomial barrier for radial variance -/

omit ha hp hd in
private lemma op_cubic (hu : Regular c t u) (b : Fin n → ℝ) :
    op b c t (fun x s => u x s * (u x s * u x s)) =
      3 * u c t ^ 2 * op b c t u + 3 * u c t * ∑ i, slopeAt c t u i ^ 2 := by
  rw [hu.op_mul (hu.mul hu), hu.op_sq]
  have hsum : (∑ i, slopeAt c t u i * slopeAt c t (fun x s => u x s * u x s) i) =
      2 * u c t * ∑ i, slopeAt c t u i ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [hu.slope_mul hu]; ring
  rw [hsum]
  ring

-- With `v = V` and `w = √S`, positivity forces `v > 25000 w`.
omit ha hp hd in
private lemma barrier_sign {v w dv ds t e : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : 0 ≤ e) (htv : t * v ≤ 16) (hdv : -w * v ≤ dv) (hds : ds ≤ 1154 * w * w ^ 2)
    (h : 0 < v * v - -t * (v * (v * v)) - 10625000000 * w ^ 2) :
    0 < 2 * v * dv + e - (-1 * (v * (v * v)) + -t * (3 * v ^ 2 * dv + 3 * v * e)) -
      (0 * w ^ 2 + 10625000000 * ds) := by
  have h₁ : 10625000000 * w ^ 2 < 17 * v ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right htv (sq_nonneg v)]
  have h₂ : 25000 * w < v := by nlinarith
  have hv' : 0 < v := lt_of_le_of_lt (by positivity) h₂
  have h₃ := mul_lt_mul_of_pos_right h₂ (sq_pos_of_pos hv')
  have h₄ := mul_le_mul_of_nonneg_left h₁.le hw
  have h₅ := mul_le_mul_of_nonneg_left hdv (show 0 ≤ 2 * v + 3 * t * v ^ 2 by positivity)
  have h₆ := mul_le_mul_of_nonneg_left htv (show 0 ≤ w * v ^ 2 by positivity)
  linarith only [h₃, h₄, h₅, h₆, he, mul_nonneg (mul_nonneg ht hv) he, hds,
    show 0 ≤ w * v ^ 2 by positivity]

private def barrier (μ : Measure E) (c : E) (t : ℝ) : ℝ :=
  V μ c t * V μ c t - -t * (V μ c t * (V μ c t * V μ c t)) - 10625000000 * S μ c t

private lemma op_barrier (c : E) (ht : 0 ≤ t) (hb : 0 < barrier μ c t) :
    Regular c t (barrier μ) ∧ 0 < op (drift μ c t) c t (barrier μ) := by
  have h := V_regular ha c t
  have h₂ := h.mul h
  have h₃ := h.mul h₂
  have hS := S_regular ha c t
  have hn : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id' t).neg
  have hc : HasDerivAt (fun _ : ℝ => (10625000000 : ℝ)) 0 t := hasDerivAt_const _ _
  have h₄ := (regular_timeFn c hn.differentiableAt).mul h₃
  have h₅ := (regular_timeFn c hc.differentiableAt).mul hS
  refine ⟨(h₂.sub h₄).sub h₅, ?_⟩
  have hs : √(S μ c t) ^ 2 = S μ c t := sq_sqrt (secondMass_nonneg _)
  have hsign := barrier_sign ht (V_nonneg ha c t) (sqrt_nonneg (S μ c t))
    (sum_nonneg (s := univ) (f := fun i => slopeAt c t (V μ) i ^ 2) (fun _ _ => sq_nonneg _))
    (tV_le ha hp hd c ht) (op_V ha c t) (ds := op (drift μ c t) c t (S μ))
    (by rw [hs]; exact op_S ha hp hd c ht) (by rw [hs]; exact hb)
  unfold barrier
  rw [(h₂.sub h₄).op_sub h₅, h₂.op_sub h₄, h.op_sq,
    h₃.op_time_mul _ hn.differentiableAt, hS.op_time_mul _ hc.differentiableAt, hn.deriv,
    hc.deriv, op_cubic h]
  rwa [hs] at hsign

private lemma barrier_le (c : E) (ht : 0 ≤ t) : barrier μ c t ≤ 17 * V μ c t ^ 2 := by
  have hs : 0 ≤ S μ c t := secondMass_nonneg _
  unfold barrier
  linarith [mul_le_mul_of_nonneg_right (tV_le ha hp hd c ht) (sq_nonneg (V μ c t))]

omit hp hd in
private lemma barrier_cont : Continuous (fun z : E × ℝ => barrier μ z.1 z.2) := by
  have hv : Continuous (fun z : E × ℝ => V μ z.1 z.2) :=
    (ev_cont ha (f := fun x => ‖x‖ ^ 2) (by fun_prop)).sub
      ((ev_cont ha continuous_norm).mul (ev_cont ha continuous_norm))
  have hs : Continuous (fun z : E × ℝ => S μ z.1 z.2) := by
    unfold S secondMass
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (ev_cont ha (f := fun x => x i * x j) (by fun_prop)).pow 2
  exact ((hv.mul hv).sub (continuous_snd.neg.mul (hv.mul (hv.mul hv)))).sub
    (continuous_const.mul hs)

private lemma barrier_nonpos : barrier μ 0 0 ≤ 0 := by
  by_contra! h
  let T := √(8704 / barrier μ 0 0)
  have ht : 0 < T := sqrt_pos.mpr (by positivity)
  refine compare (u := barrier μ) (A := 17 * (R ^ 2) ^ 2) (M := n * R ^ 2) ht (by positivity)
    (barrier_cont ha) (fun x s hs => (barrier_le ha hp hd x hs.1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V_nonneg ha x s) (V_le ha x s) 2)
        (by norm_num))) h (fun x => ?_) (fun x s hs hb => ?_)
  · refine (barrier_le ha hp hd x ht.le).trans ?_
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    have he : T ^ 2 * barrier μ 0 0 = 8704 := by
      unfold T
      rw [sq_sqrt (by positivity), div_mul_cancel₀ _ h.ne']
    linarith [pow_le_pow_left₀ (mul_nonneg ht.le (V_nonneg ha x T)) (tV_le ha hp hd x ht.le) 2]
  · obtain ⟨hr, hop⟩ := op_barrier ha hp hd x hs.1 hb
    exact ⟨hr, drift μ x s, drift_le ha x s, hop⟩

/-- Let `μ` be a nonzero finite measure with log-concave Lebesgue density, supported
in a ball around the origin. After division by the total mass, the squared variance
of the radius is at most `10625000000` times the sum of squares of the raw second
moments. No centring or isotropy assumption is needed. -/
public theorem radius_variance_sq_le_of_bounded :
    let a := ∫ _ : E, (1 : ℝ) ∂μ
    ((∫ x, ‖x‖ ^ 2 ∂μ) / a - ((∫ x, ‖x‖ ∂μ) / a) ^ 2) ^ 2 ≤
      10625000000 * ∑ i, ∑ j, ((∫ x, x i * x j ∂μ) / a) ^ 2 := by
  have h := barrier_nonpos ha hp hd
  have he : shellTilt (0 : E) 0 = 0 := by ext; simp [shellTilt]
  have hev (g : E → ℝ) : ev μ g 0 0 = (∫ x, g x ∂μ) / ∫ _ : E, (1 : ℝ) ∂μ := by
    rw [ev_eq]
    simp only [raw, he, Pi.zero_apply, exp_zero, one_mul]
  have hS : S μ 0 0 = ∑ i, ∑ j, (ev μ (fun x => x i * x j) 0 0) ^ 2 := rfl
  simpa only [barrier, V, hS, hev, neg_zero, zero_mul, sub_zero, sub_nonpos, sq] using h

end MathlibExt.Probability.ThinShell.Localization
