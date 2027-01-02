/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Nesterov's smoothing of max-type functions

For a linear operator `A : E → F`, a set `Q ⊆ F`, a function `φ` on `Q` and a prox-function `d`
on `Q`, the function `f₀(x) = max_{u ∈ Q} (⟪A x, u⟫ - φ(u))` is approximated by
`f_μ(x) = max_{u ∈ Q} (⟪A x, u⟫ - φ(u) - μ d(u))`, after Yu. Nesterov, *Smooth minimization of
non-smooth functions*, Math. Program. 103 (2005) 127-152, Section 2, (2.5). The source works in
finite-dimensional normed spaces with dual norms; here `E` and `F` are real inner product spaces,
not necessarily finite-dimensional. The definition and the uniform approximation only need
seminormed groups (the inner product may be degenerate), and the Lipschitz-gradient theorem only
needs `E` complete, so that the gradient exists.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.NesterovSmoothing

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Nesterov's smoothed max-type function.** For `A : E →L[ℝ] F`, `Q ⊆ F`, `φ d : F → ℝ` and
`μ ≥ 0`, `smoothedMax A φ d Q μ x = sup_{u ∈ Q} (⟪A x, u⟫ - φ(u) - μ d(u))`; with `μ = 0` it is the
max-type function `f₀` itself. This is (2.5) of Yu. Nesterov, *Smooth minimization of non-smooth
functions*, Math. Program. 103 (2005) 127-152, where `Q = Q₂` is bounded closed convex, `φ = φ̂`
is continuous and convex and `d = d₂` is a prox-function of `Q₂`, so that the maximum is attained.
As a supremum in `ℝ` it is meaningful only when the set of values is bounded above (for instance
`Q` compact with continuous `φ` and `d`), and it is `0` for empty `Q`. The spaces `E` and `F` are
real inner product spaces over seminormed groups, so the inner product may be degenerate; real
inner product spaces in the usual sense are the special case. -/
noncomputable def smoothedMax (A : E →L[ℝ] F) (φ d : F → ℝ) (Q : Set F) (μ : ℝ) (x : E) : ℝ :=
  sSup ((fun u => inner ℝ (A x) u - φ u - μ * d u) '' Q)

/-- **Uniform approximation by the smoothed function.** Let `Q ⊆ F` be compact, `d` upper
semicontinuous on `Q` with `d ≥ 0` on `Q`, `φ : F → ℝ` arbitrary, and `μ ≥ 0`, and put
`D = sup_{u ∈ Q} d(u)`. Then for every `x`, `f_μ(x) ≤ f₀(x) ≤ f_μ(x) + μ D`, where
`f_μ = smoothedMax A φ d Q μ`.

No condition on `φ` and no nonemptiness of `Q` is needed. Since `0 ≤ d ≤ D` on `Q`, the values
at `0` and at `μ` are bounded above together: when they are, the maxima compare as stated, and
when they are not, both suprema are `0` by the convention for `sSup` in `ℝ`; for empty `Q`
every supremum is `0`.

The cited result is the special case: (2.7) of Yu. Nesterov, *Smooth minimization of non-smooth
functions*, Math. Program. 103 (2005) 127-152, for bounded closed convex `Q₂` in a
finite-dimensional space, continuous convex `φ̂` and a prox-function `d₂`, which is continuous and
satisfies `d₂ ≥ 0` on `Q₂` because it is normalised by `d₂(u₀) = min_{Q₂} d₂ = 0`. -/
theorem smoothedMax_le_and_le (A : E →L[ℝ] F) {φ d : F → ℝ} {Q : Set F} (hQ : IsCompact Q)
    (hd : UpperSemicontinuousOn d Q)
    (hd0 : ∀ u ∈ Q, 0 ≤ d u) {μ : ℝ} (hμ : 0 ≤ μ) (x : E) :
    smoothedMax A φ d Q μ x ≤ smoothedMax A φ d Q 0 x ∧
      smoothedMax A φ d Q 0 x ≤ smoothedMax A φ d Q μ x + μ * sSup (d '' Q) := by
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · simp [smoothedMax]
  have hbddD : BddAbove (d '' Q) := by
    obtain ⟨a, ha, hmax⟩ := hd.exists_isMaxOn hQne hQ
    exact ⟨d a, by rintro _ ⟨u, hu, rfl⟩; exact isMaxOn_iff.mp hmax u hu⟩
  have hD0 : 0 ≤ sSup (d '' Q) :=
    Real.sSup_nonneg (by rintro _ ⟨u, hu, rfl⟩; exact hd0 u hu)
  have hdle : ∀ u ∈ Q, d u ≤ sSup (d '' Q) := fun u hu => le_csSup hbddD ⟨u, hu, rfl⟩
  -- The values at `0` and at `μ` are bounded above together, since `0 ≤ μ d ≤ μ D` on `Q`.
  by_cases hb : BddAbove ((fun u => inner ℝ (A x) u - φ u - 0 * d u) '' Q)
  · have hbddμ : BddAbove ((fun u => inner ℝ (A x) u - φ u - μ * d u) '' Q) := by
      obtain ⟨M, hM⟩ := hb
      refine ⟨M, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have h1 := hM ⟨u, hu, rfl⟩
      have h2 : 0 ≤ μ * d u := mul_nonneg hμ (hd0 u hu)
      simp only at h1 ⊢
      linarith
    refine ⟨?_, ?_⟩
    · refine csSup_le (hQne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have h1 : inner ℝ (A x) u - φ u - 0 * d u ≤ smoothedMax A φ d Q 0 x :=
        le_csSup hb ⟨u, hu, rfl⟩
      have h2 : 0 ≤ μ * d u := mul_nonneg hμ (hd0 u hu)
      simp only at h1 ⊢
      linarith
    · refine csSup_le (hQne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have h1 : inner ℝ (A x) u - φ u - μ * d u ≤ smoothedMax A φ d Q μ x :=
        le_csSup hbddμ ⟨u, hu, rfl⟩
      have h3 := mul_le_mul_of_nonneg_left (hdle u hu) hμ
      simp only
      linarith
  · have hbμ : ¬ BddAbove ((fun u => inner ℝ (A x) u - φ u - μ * d u) '' Q) := by
      rintro ⟨M, hM⟩
      apply hb
      refine ⟨M + μ * sSup (d '' Q), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have h1 := hM ⟨u, hu, rfl⟩
      have h3 := mul_le_mul_of_nonneg_left (hdle u hu) hμ
      simp only at h1 ⊢
      linarith
    unfold smoothedMax
    rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove hbμ]
    exact ⟨le_rfl, by simpa using mul_nonneg hμ hD0⟩

-- Take the strong concavity inequality along the segment out of the maximizer, divide by the
-- positive weight of the second point, and then let that weight tend to zero.
private theorem quadratic_gap_of_isMaxOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : Set V} {g : V → ℝ} {m : ℝ} (hg : StrongConcaveOn Q m g) {u v : V}
    (hu : u ∈ Q) (hv : v ∈ Q) (hmax : IsMaxOn g Q u) :
    g v + m / 2 * ‖u - v‖ ^ 2 ≤ g u := by
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hcont : Continuous (fun t : ℝ => g v + (1 - t) * (m / 2 * ‖u - v‖ ^ 2)) := by
    fun_prop
  suffices h : g v + (1 - (0 : ℝ)) * (m / 2 * ‖u - v‖ ^ 2) ≤ g u by simpa using h
  refine ContinuousWithinAt.closure_le h0 hcont.continuousWithinAt continuousWithinAt_const ?_
  intro t ht
  have ht' : 0 < t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hab : 1 - t + t = 1 := by ring
  have hseg := hg.2 hu hv ht1 ht'.le hab
  have hbound : g ((1 - t) • u + t • v) ≤ g u := hmax (hg.1 hu hv ht1 ht'.le hab)
  simp only [smul_eq_mul] at hseg
  apply le_of_mul_le_mul_left _ ht'
  linarith only [hseg, hbound]

/-- **The smoothed max-type function has a Lipschitz gradient.** Let `E` be a complete real
inner product space (a real Hilbert space), `F` a real inner product space, `A : E →L[ℝ] F`,
`Q ⊆ F` compact, `φ` lower semicontinuous and convex on `Q`, `d` lower semicontinuous and
`σ`-strongly convex on `Q` with `σ > 0` (so `Q` is convex), and `μ > 0`. Then
`f_μ = smoothedMax A φ d Q μ` is convex and differentiable on `E`, and its gradient is Lipschitz
with constant `‖A‖ ^ 2 / (μ σ)`.

Completeness of `E` is what makes the gradient exist; neither space need be finite-dimensional
and `F` need not be complete. Lower semicontinuity of `φ` and `d` is only used for the maximum of
`⟪A x, ·⟫ - φ - μ d` over the compact set `Q` to be attained. For empty `Q`, `f_μ` is the
constant `0`.

The cited result is the special case: [Theorem 1](https://doi.org/10.1007/s10107-004-0552-5) of
Yu. Nesterov, *Smooth minimization of nonsmooth functions*, Math. Program. 103 (2005) 127–152, for
finite-dimensional `E` and `F` with Euclidean norms, for which the norm `‖A‖_{1,2}` of the source
is the operator norm, nonempty compact convex `Q`, and continuous `φ` and `d`. The source also
states the gradient formula `∇f_μ(x) = A* u_μ(x)`, with `u_μ(x)` the unique maximiser; the proof
here uses that formula, with `A* v` written as the Riesz representative of `e ↦ ⟪A e, v⟫`. -/
theorem smoothedMax_convex_differentiable_lipschitz {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →L[ℝ] F) {φ d : F → ℝ} {Q : Set F} (hQ : IsCompact Q)
    (hφ : LowerSemicontinuousOn φ Q) (hφc : ConvexOn ℝ Q φ) (hd : LowerSemicontinuousOn d Q)
    {σ : ℝ} (hσ : 0 < σ) (hdσ : StrongConvexOn Q σ d) {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ Set.univ (smoothedMax A φ d Q μ) ∧ Differentiable ℝ (smoothedMax A φ d Q μ) ∧
      LipschitzWith ⟨‖A‖ ^ 2 / (μ * σ), div_nonneg (sq_nonneg _) (mul_pos hμ hσ).le⟩
        (gradient (smoothedMax A φ d Q μ)) := by
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · have h0 : smoothedMax A φ d ∅ μ = fun _ => 0 := by
      funext x
      simp [smoothedMax]
    have hg0 : gradient (fun _ : E => (0 : ℝ)) = fun _ => 0 := by
      funext x
      simp [gradient]
    rw [h0, hg0]
    exact ⟨convexOn_const 0 convex_univ, differentiable_const 0,
      LipschitzWith.of_dist_le_mul fun x y => by
        simp only [dist_self]; exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg⟩
  have hQc : Convex ℝ Q := hdσ.1
  let g (x : E) (v : F) := inner ℝ (A x) v - φ v - μ * d v
  let f := smoothedMax A φ d Q μ
  -- Riesz representative of `e ↦ ⟪A e, v⟫`, that is `A* v`; `A.adjoint` would need `F` complete.
  let w (v : F) : E := (InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ v).comp A)
  have hw (v : F) (e : E) : inner ℝ (w v) e = inner ℝ (A e) v := by
    simp only [w, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    exact real_inner_comm _ _
  have hw_sub (v v' : F) : ‖w v - w v'‖ ≤ ‖A‖ * ‖v - v'‖ := by
    have : w v - w v' = (InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ (v - v')).comp A) := by
      simp only [w, map_sub, ContinuousLinearMap.sub_comp]
    rw [this, LinearIsometryEquiv.norm_map]
    calc ‖(innerSL ℝ (v - v')).comp A‖ ≤ ‖innerSL ℝ (v - v')‖ * ‖A‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖A‖ * ‖v - v'‖ := by rw [innerSL_apply_norm, mul_comm]
  -- `-g x = φ + μ d - ⟪A x, ·⟫` is lower semicontinuous on `Q`, so it attains its minimum.
  have hlsc (x : E) : LowerSemicontinuousOn (fun v => φ v + μ * d v + -inner ℝ (A x) v) Q := by
    have hμd : LowerSemicontinuousOn (fun v => μ * d v) Q :=
      (continuous_const.mul continuous_id).comp_lowerSemicontinuousOn hd
        (fun a b hab => mul_le_mul_of_nonneg_left hab hμ.le)
    exact (hφ.add hμd).add
      ((continuous_const.inner continuous_id).neg.continuousOn.lowerSemicontinuousOn)
  have hmax (x : E) : ∃ v ∈ Q, IsMaxOn (g x) Q v := by
    obtain ⟨v, hv, hmin⟩ := (hlsc x).exists_isMinOn hQne hQ
    refine ⟨v, hv, isMaxOn_iff.mpr fun w hw => ?_⟩
    have := isMinOn_iff.mp hmin w hw
    simp only [g] at this ⊢
    linarith
  choose u hu hopt using hmax
  have hle (x : E) {v : F} (hv : v ∈ Q) : g x v ≤ f x :=
    le_csSup ⟨g x (u x), by rintro _ ⟨w, hw, rfl⟩; exact isMaxOn_iff.mp (hopt x) w hw⟩
      ⟨v, hv, rfl⟩
  have hval (x : E) : f x = g x (u x) := by
    refine le_antisymm (csSup_le (hQne.image (g x)) ?_) (hle x (hu x))
    rintro _ ⟨v, hv, rfl⟩
    exact isMaxOn_iff.mp (hopt x) v hv
  have hdiff (x y : E) (v : F) : g x v - g y v = inner ℝ (A (x - y)) v := by
    simp only [g, map_sub, inner_sub_left]
    ring
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    let v := u (a • x + b • y)
    calc
      f (a • x + b • y) = g (a • x + b • y) v := hval _
      _ = a * g x v + b * g y v := by
        simp only [g, map_add, map_smul, inner_add_left, real_inner_smul_left]
        linear_combination (φ v + μ * d v) * hab
      _ ≤ a • f x + b • f y :=
        add_le_add (mul_le_mul_of_nonneg_left (hle x (hu _)) ha)
          (mul_le_mul_of_nonneg_left (hle y (hu _)) hb)
  have hstrong (x : E) : StrongConcaveOn Q (μ * σ) (g x) := by
    refine ⟨hQc, fun v hv w hw a b ha hb hab => ?_⟩
    have hφ' := hφc.2 hv hw ha hb hab
    have hd' := mul_le_mul_of_nonneg_left (hdσ.2 hv hw ha hb hab) hμ.le
    simp only [smul_eq_mul] at hφ' hd'
    simp only [g, smul_eq_mul, inner_add_right, real_inner_smul_right]
    linear_combination hφ' + hd'
  have hinner (v : E) (w : F) : inner ℝ (A v) w ≤ ‖A‖ * ‖v‖ * ‖w‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg _))
  have hμσ : 0 < μ * σ := mul_pos hμ hσ
  -- Adding the two optimality gaps bounds the change in the maximizer without differentiating
  -- either penalty on Q.
  have hu_le (x y : E) : ‖u x - u y‖ ≤ ‖A‖ / (μ * σ) * ‖x - y‖ := by
    have hx := quadratic_gap_of_isMaxOn (hstrong x) (hu x) (hu y) (hopt x)
    have hy := quadratic_gap_of_isMaxOn (hstrong y) (hu y) (hu x) (hopt y)
    rw [norm_sub_rev (u y) (u x)] at hy
    have hpair : μ * σ * ‖u x - u y‖ ^ 2 ≤ inner ℝ (A (x - y)) (u x - u y) := calc
      _ ≤ (g x (u x) - g y (u x)) - (g x (u y) - g y (u y)) := by linarith only [hx, hy]
      _ = _ := by rw [hdiff, hdiff, inner_sub_right]
    rcases (norm_nonneg (u x - u y)).eq_or_lt with hzero | hpos
    · rw [← hzero]
      positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hμσ]
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ = μ * σ * ‖u x - u y‖ ^ 2 := by ring
      _ ≤ ‖A‖ * ‖x - y‖ * ‖u x - u y‖ := hpair.trans (hinner _ _)
  -- Evaluate at the two maximizers to sandwich the error of the candidate linearization.
  have hgrad (x : E) : HasGradientAt f (w (u x)) x := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.isBigO_of_le' (c := ‖A‖ ^ 2 / (μ * σ)) _ ?_).trans_isLittleO
      (Asymptotics.isLittleO_norm_pow_id (by decide : 1 < 2))
    intro v
    rw [Real.norm_of_nonneg (sq_nonneg ‖v‖), hw]
    have hshift (w : F) : g (x + v) w - g x w = inner ℝ (A v) w := by
      rw [hdiff, add_sub_cancel_left]
    have hlo : 0 ≤ f (x + v) - f x - inner ℝ (A v) (u x) := by
      linarith only [hle (x + v) (hu x), hval x, hshift (u x)]
    rw [Real.norm_of_nonneg hlo]
    calc
      _ ≤ inner ℝ (A v) (u (x + v) - u x) := by
        rw [inner_sub_right]
        linarith only [hle x (hu (x + v)), hval (x + v), hshift (u (x + v))]
      _ ≤ ‖A‖ * ‖v‖ * ‖u (x + v) - u x‖ := hinner _ _
      _ ≤ ‖A‖ * ‖v‖ * (‖A‖ / (μ * σ) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (by simpa only [add_sub_cancel_left] using hu_le (x + v) x)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  refine ⟨hconv, fun x => (hgrad x).differentiableAt, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [(hgrad x).gradient, (hgrad y).gradient, dist_eq_norm, dist_eq_norm]
  calc
    ‖w (u x) - w (u y)‖ ≤ ‖A‖ * ‖u x - u y‖ := hw_sub _ _
    _ ≤ ‖A‖ * (‖A‖ / (μ * σ) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (hu_le x y) (norm_nonneg _)
    _ = (‖A‖ ^ 2 / (μ * σ)) * ‖x - y‖ := by ring

end MathlibExt.Analysis.Convex.NesterovSmoothing
