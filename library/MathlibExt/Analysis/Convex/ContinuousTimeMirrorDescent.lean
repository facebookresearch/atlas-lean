/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.MirrorDescent
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

set_option autoImplicit false

/-!
# Existence and conditional uniqueness of continuous-time mirror descent

Let `K ⊆ ℝᴺ` be compact and convex, let `Φ` be twice differentiable at every point of `K` and
`α`-strongly convex on `K` in the Bregman form `(α / 2) ‖y - x‖² ≤ D(y; x)`, where
`D(y; x) = Φ y - Φ x - Φ'(x) (y - x)`, and let the cost `c` be continuous on `[0, ∞)`.
Continuous-time mirror descent from `x₀ ∈ K` is an absolutely continuous curve `x` in `K` with
`x(0) = x₀` and `∇²Φ(x(t)) x'(t) ∈ -c(t) - N_K(x(t))` for almost every `t ≥ 0`
(`IsContinuousTimeMirrorDescent`).

## Main results

* `continuous_time_mirror_descent_exists_unique`: such a curve exists, and it is unique on
  `[0, ∞)` when moreover the Hessian is Lipschitz on `K` and the cost is locally Lipschitz on
  `[0, ∞)`. This is Theorem 2.2 of the first reference below, for a cost that depends on time
  only, with the dynamics written as in §2.4 of the second. The statement keeps the source's
  hypotheses on the inverse Hessian, which the proof does not use.
* `exists_isContinuousTimeMirrorDescent`: existence, without the inverse-Hessian hypotheses.
* `IsContinuousTimeMirrorDescent.eqOn`: uniqueness when the Hessian is Lipschitz on `K`,
  without the inverse-Hessian hypotheses and for every continuous cost.

## Implementation notes

The source obtains existence from the Aubin–Cellina viability theorem (Theorems 5.6 and 5.7
there) and uniqueness from Gronwall's inequality for the squared distance between two solutions
`x`, `y` in the local norm `⟪∇²Φ(x(t)) v, v⟫^(1/2)` (Lemma 5.9 there). The proof here takes
another route.

* Existence. The discrete mirror-descent (Bregman proximal) steps
  `x_{j+1} ∈ argmin_{u ∈ K} (Φ u - Φ'(x_j) u + h ⟪c(j h), u⟫)` move by at most
  `h ‖c(j h)‖ / α`, and each decreases every divergence `D(z; ·)`, `z ∈ K`, up to
  `h ⟪c(j h), z - x_{j+1}⟫`. A cluster point of their piecewise-constant interpolants in the
  compact space of curves in `K` (Tychonoff's theorem) is Lipschitz on bounded intervals and
  satisfies `D(z; x(t)) - D(z; x(s)) ≤ (t - s) (⟪c(s), z - x(s)⟫ + o(1))` as `t ↓ s`. At every
  `t > 0` where the curve is differentiable, hence almost everywhere by Rademacher's theorem,
  this is the inclusion.
* Uniqueness. For the curve `x` constructed above and any solution `y`, `V(t) = D(x(t); y(t))`
  satisfies `V' ≤ k V` almost everywhere and `V(0) = 0`, so `e^{-k t} V(t) ≤ 0` by the
  fundamental theorem of calculus for absolutely continuous functions, while
  `V(t) ≥ (α / 2) ‖x(t) - y(t)‖²`. The bound on `V'` uses a second-order Taylor estimate of `Φ'`
  from the Lipschitz Hessian and the symmetry of `∇²Φ(p)` on the directions `K - p`, which holds
  even when `K` has empty interior.

## References

* [S. Bubeck, M. B. Cohen, J. R. Lee, Y. T. Lee and A. Mądry, *k-server via multiscale entropic
  regularization* (Theorem 2.2, §5)][bubeck2017kserver]
* [S. Bubeck, M. B. Cohen, J. R. Lee and Y. T. Lee, *Metrical task systems on trees via mirror
  descent and unfair gluing* (§2.4, (2.3))][bubeck2020mts]
-/

open MeasureTheory
open scoped NNReal

namespace MathlibExt.Analysis.Convex.MirrorDescent

/-- The second Fréchet derivative, identified with an operator by the Euclidean inner product. -/
@[expose] public noncomputable def hessian {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ Φ) x)

/-- The outward normal cone, with `⟪n, y - x⟫ ≤ 0` for every `y ∈ K`. -/
@[expose] public def normalCone {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {n | x ∈ K ∧ ∀ y ∈ K, inner ℝ n (y - x) ≤ 0}

/-- A trajectory on nonnegative time; absolute continuity is required on every finite horizon.
The normal vector is `-(∇²Φ(x) ẋ + c)`, so the inclusion has the outward-normal sign. -/
@[expose] public def IsContinuousTimeMirrorDescent {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N)))
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) (c x : ℝ → EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) : Prop :=
  x 0 = x₀ ∧
    (∀ t ≥ 0, x t ∈ K) ∧
    (∀ T ≥ 0, AbsolutelyContinuousOnInterval x 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      ∃ v : EuclideanSpace ℝ (Fin N), HasDerivAt x v t ∧
        -(hessian Φ (x t) v + c t) ∈ normalCone K (x t)

section Auxiliary

open Filter Topology Set

private lemma le_of_hasDerivAt_of_sub_le {g : ℝ → ℝ} {g' t B : ℝ} (hg : HasDerivAt g g' t)
    (h : ∀ᶠ r in 𝓝[>] t, g r - g t ≤ (r - t) * B) : g' ≤ B := by
  have hs : Tendsto (slope g t) (𝓝[>] t) (𝓝 g') :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hg.hasDerivWithinAt
  refine le_of_tendsto hs ?_
  filter_upwards [h, self_mem_nhdsWithin] with r hr hrt
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hrt)]
  linarith

private lemma le_zero_of_mapClusterPt {X : Type*} [TopologicalSpace X] {F : ℕ → X} {f : X}
    (hf : MapClusterPt f atTop F) {R : X → ℝ} (hR : ContinuousAt R f) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hle : ∀ᶠ n in atTop, R (F n) ≤ e n) : R f ≤ 0 := by
  by_contra hpos
  have hpos' : 0 < R f := not_le.1 hpos
  have h1 : ∀ᶠ g in 𝓝 f, R f / 2 < R g := hR.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, e n < R f / 2 := he.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n, hn1, hn2, hn3⟩ := ((hf.frequently h1).and_eventually (hle.and h2)).exists
  linarith

private lemma absolutelyContinuousOnInterval_prodMk {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : ℝ → X} {g : ℝ → Y} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => (f t, g t)) a b := by
  have hf' : Tendsto _ _ _ := hf
  have hg' : Tendsto _ _ _ := hg
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (fun E => ?_)
    (by simpa using hf'.add hg')
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [Prod.dist_eq]; exact max_le_add_of_nonneg dist_nonneg dist_nonneg

private lemma sub_le_mul_of_step {u : ℕ → ℝ} {a m : ℕ} {b : ℝ}
    (h : ∀ j, a ≤ j → j < a + m → u (j + 1) - u j ≤ b) : u (a + m) - u a ≤ m * b := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih fun j hj1 hj2 => h j hj1 (by omega)
    have h2 := h (a + m) (by omega) (by omega)
    rw [← add_assoc]
    push_cast
    linarith

private lemma norm_sub_le_mul_of_step {E : Type*} [SeminormedAddCommGroup E] {y : ℕ → E}
    {a m : ℕ} {b : ℝ} (h : ∀ j, a ≤ j → j < a + m → ‖y (j + 1) - y j‖ ≤ b) :
    ‖y (a + m) - y a‖ ≤ m * b := by
  have := dist_le_Ico_sum_of_dist_le (f := y) (d := fun _ => b) (Nat.le_add_right a m)
    fun hj1 hj2 => by rw [dist_comm, dist_eq_norm]; exact h _ hj1 hj2
  rwa [dist_comm, dist_eq_norm, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
    nsmul_eq_mul] at this

private lemma hasDerivAt_bregman {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → ℝ} {γ η : ℝ → E} {u w : E} {t : ℝ} (hu : HasDerivAt γ u t)
    (hw : HasDerivAt η w t) (h1 : DifferentiableAt ℝ Φ (γ t))
    (h2 : DifferentiableAt ℝ Φ (η t)) (h3 : DifferentiableAt ℝ (fderiv ℝ Φ) (η t)) :
    HasDerivAt (fun r => bregman Φ (fderiv ℝ Φ) (η r) (γ r))
      (fderiv ℝ Φ (γ t) u - fderiv ℝ Φ (η t) w -
        (fderiv ℝ (fderiv ℝ Φ) (η t) w (γ t - η t) + fderiv ℝ Φ (η t) (u - w))) t := by
  have hA := h1.hasFDerivAt.comp_hasDerivAt t hu
  have hB := h2.hasFDerivAt.comp_hasDerivAt t hw
  have hC := (h3.hasFDerivAt.comp_hasDerivAt t hw).clm_apply (hu.sub hw)
  exact (hA.sub hB).sub hC

/-- A minimizer over `K` of `u ↦ Φ u - Φ'(p) u + ⟪g, u⟫` (a mirror-descent prox step from `p`
with dual step `g`) exists and satisfies the first-order optimality condition. -/
private lemma exists_prox_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty) {Φ : E → ℝ}
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x) (p g : E) :
    ∃ q ∈ K, ∀ z ∈ K, 0 ≤ (fderiv ℝ Φ q - fderiv ℝ Φ p) (z - q) + inner ℝ g (z - q) := by
  set F : E → ℝ := fun u => Φ u - fderiv ℝ Φ p u + inner ℝ g u
  have hFc : ContinuousOn F K := fun u hu =>
    (((hΦ u hu).continuousAt.sub (fderiv ℝ Φ p).continuous.continuousAt).add
      (continuous_const.inner continuous_id).continuousAt).continuousWithinAt
  obtain ⟨q, hqK, hq⟩ := hK.exists_isMinOn hne hFc
  refine ⟨q, hqK, fun z hz => ?_⟩
  have hF' : HasFDerivAt F (fderiv ℝ Φ q - fderiv ℝ Φ p + innerSL ℝ g) q :=
    ((hΦ q hqK).hasFDerivAt.sub (fderiv ℝ Φ p).hasFDerivAt).add (innerSL ℝ g).hasFDerivAt
  have key := hq.isLocalMinOn.hasFDerivWithinAt_nonneg hF'.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (hKc.segment_subset hqK hz))
  rwa [add_apply, innerSL_apply_apply] at key

/-- One step of the prox recursion moves by at most `‖g‖ / α`. -/
private lemma norm_prox_step_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {Φ : E → ℝ} {α : ℝ} (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {p q g : E} (hp : p ∈ K) (hq : q ∈ K)
    (hopt : ∀ z ∈ K, 0 ≤ (fderiv ℝ Φ q - fderiv ℝ Φ p) (z - q) + inner ℝ g (z - q)) :
    ‖q - p‖ ≤ ‖g‖ / α := by
  have h1 := hopt p hp
  have h2 := hstrong p hp q hq
  have h3 := hstrong q hq p hp
  have h4 : inner ℝ g (p - q) ≤ ‖g‖ * ‖q - p‖ := by
    rw [norm_sub_rev q p]; exact real_inner_le_norm _ _
  rw [norm_sub_rev p q] at h3
  simp only [bregman, sub_apply, map_sub] at h1 h2 h3
  have h5 : α * ‖q - p‖ ^ 2 ≤ ‖g‖ * ‖q - p‖ := by nlinarith
  rcases (norm_nonneg (q - p)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hα]
    nlinarith

/-- One step of the prox recursion decreases every Bregman divergence `D(z; ·)` up to the
linear term `⟪g, z - q⟫`. -/
private lemma bregman_prox_step_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {Φ : E → ℝ} {α : ℝ} (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {p q g : E} (hp : p ∈ K) (hq : q ∈ K)
    (hopt : ∀ z ∈ K, 0 ≤ (fderiv ℝ Φ q - fderiv ℝ Φ p) (z - q) + inner ℝ g (z - q))
    {z : E} (hz : z ∈ K) :
    bregman Φ (fderiv ℝ Φ) q z - bregman Φ (fderiv ℝ Φ) p z ≤ inner ℝ g (z - q) := by
  have h1 := hopt z hz
  have h2 := hstrong p hp q hq
  have h3 := bregman_three_point Φ (fderiv ℝ Φ) p q z
  have h4 : 0 ≤ α / 2 * ‖q - p‖ ^ 2 := by positivity
  linarith

/-- The mirror-descent iterates `x_{j+1} = step x_j (h • c (j h))` with step size `h`. -/
private noncomputable def proxIterate {E : Type*} [SMul ℝ E] (step : E → E → E) (c : ℝ → E)
    (x₀ : E) (h : ℝ) : ℕ → E
  | 0 => x₀
  | j + 1 => step (proxIterate step c x₀ h j) (h • c (j * h))

private lemma floor_div_mul_le {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) :
    (⌊s / h⌋₊ : ℝ) * h ≤ s ∧ s < ((⌊s / h⌋₊ : ℝ) + 1) * h := by
  constructor
  · have := Nat.floor_le (div_nonneg hs hh.le)
    rwa [le_div_iff₀ hh] at this
  · have := Nat.lt_floor_add_one (s / h)
    rwa [div_lt_iff₀ hh] at this

/-- The piecewise-constant interpolant of iterates with steps `‖Y (j+1) - Y j‖ ≤ h ‖c (j h)‖ / α`
is Lipschitz up to one step. -/
private lemma norm_interp_sub_le {E : Type*} [SeminormedAddCommGroup E] {Y : ℕ → E}
    {c : ℝ → E} {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (hY : ∀ j : ℕ, ‖Y (j + 1) - Y j‖ ≤ h * ‖c (j * h)‖ / α) {T M s t : ℝ}
    (hM : ∀ r ∈ Icc 0 T, ‖c r‖ ≤ M) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ‖Y ⌊t / h⌋₊ - Y ⌊s / h⌋₊‖ ≤ (t - s + h) * M / α := by
  have hab : ⌊s / h⌋₊ ≤ ⌊t / h⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right hst hh.le)
  obtain ⟨ha1, ha2⟩ := floor_div_mul_le hh hs
  obtain ⟨hb1, -⟩ := floor_div_mul_le hh (hs.trans hst)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hs.trans (hst.trans htT)⟩)
  obtain ⟨m, hm⟩ : ∃ m, ⌊t / h⌋₊ = ⌊s / h⌋₊ + m := ⟨_, (Nat.add_sub_cancel' hab).symm⟩
  rw [hm] at hb1 ⊢
  generalize ⌊s / h⌋₊ = a at ha1 ha2 hb1 ⊢
  push_cast at hb1
  have key := norm_sub_le_mul_of_step (y := Y) (a := a) (m := m) (b := h * M / α)
    fun j hj1 hj2 => by
      refine (hY j).trans ?_
      have hj : ((j : ℝ) + 1) ≤ (a : ℝ) + m := by exact_mod_cast hj2
      have hjT : (j : ℝ) * h ≤ T := by nlinarith
      have := hM (j * h) ⟨by positivity, hjT⟩
      gcongr
  have hmh : (m : ℝ) * h ≤ t - s + h := by nlinarith
  calc ‖Y (a + m) - Y a‖ ≤ m * (h * M / α) := key
    _ = (m * h) * M / α := by ring
    _ ≤ (t - s + h) * M / α := by gcongr

/-- The one-sided Bregman (evolution variational) inequality for the interpolant, with an error
that vanishes with the step `h`. -/
private lemma bregman_interp_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {Φ : E → ℝ} {Y : ℕ → E} {c : ℝ → E} {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (hYK : ∀ j, Y j ∈ K) (hYn : ∀ j : ℕ, ‖Y (j + 1) - Y j‖ ≤ h * ‖c (j * h)‖ / α)
    (hYb : ∀ j : ℕ, ∀ z ∈ K, bregman Φ (fderiv ℝ Φ) (Y (j + 1)) z -
      bregman Φ (fderiv ℝ Φ) (Y j) z ≤ h * inner ℝ (c (j * h)) (z - Y (j + 1)))
    {DK : ℝ} (hDK : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ DK) {s ε ε₁ δ : ℝ} (hs : 0 ≤ s)
    (hcs : ∀ r, 0 ≤ r → |r - s| < δ → ‖c r - c s‖ < ε₁) (hε₁ : ε₁ ≤ 1)
    (hε₁DK : ε₁ * DK ≤ ε / 2) (hδ : 2 * δ * (‖c s‖ + 1) ^ 2 / α ≤ ε / 2) (hhδ : h ≤ δ)
    {t : ℝ} (hst : s < t) (htδ : t < s + δ) {z : E} (hz : z ∈ K) :
    bregman Φ (fderiv ℝ Φ) (Y ⌊t / h⌋₊) z - bregman Φ (fderiv ℝ Φ) (Y ⌊s / h⌋₊) z ≤
      (t - s) * (inner ℝ (c s) (z - Y ⌊s / h⌋₊) + ε) + h * (‖c s‖ * DK + ε) := by
  have hab : ⌊s / h⌋₊ ≤ ⌊t / h⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right hst.le hh.le)
  obtain ⟨ha1, ha2⟩ := floor_div_mul_le hh hs
  obtain ⟨hb1, hb2⟩ := floor_div_mul_le hh (hs.trans hst.le)
  obtain ⟨m, hm⟩ : ∃ m, ⌊t / h⌋₊ = ⌊s / h⌋₊ + m := ⟨_, (Nat.add_sub_cancel' hab).symm⟩
  rw [hm] at hb1 hb2 ⊢
  generalize ⌊s / h⌋₊ = a at ha1 ha2 hb1 hb2 ⊢
  push_cast at hb1 hb2
  have hDK0 : 0 ≤ DK := (norm_nonneg _).trans (hDK z hz z hz)
  have hε₁0 : 0 ≤ ε₁ := (norm_nonneg _).trans (hcs s hs (by simpa using hh.trans_le hhδ)).le
  have hmh : (m : ℝ) * h < t - s + h := by nlinarith
  have hmh' : t - s - h < (m : ℝ) * h := by nlinarith
  have hwin : ∀ j : ℕ, a ≤ j → j < a + m → 0 ≤ (j : ℝ) * h ∧ |(j : ℝ) * h - s| < δ := by
    intro j hj1 hj2
    have h1 : (a : ℝ) ≤ j := by exact_mod_cast hj1
    have h2 : (j : ℝ) + 1 ≤ a + m := by exact_mod_cast hj2
    refine ⟨by positivity, abs_sub_lt_iff.2 ⟨by nlinarith, by nlinarith⟩⟩
  have hcj : ∀ j : ℕ, a ≤ j → j < a + m → ‖c (j * h) - c s‖ < ε₁ := fun j hj1 hj2 =>
    hcs _ (hwin j hj1 hj2).1 (hwin j hj1 hj2).2
  have hcj' : ∀ j : ℕ, a ≤ j → j < a + m → ‖c (j * h)‖ ≤ ‖c s‖ + 1 := fun j hj1 hj2 => by
    have := norm_le_norm_add_norm_sub' (c (j * h)) (c s)
    linarith [hcj j hj1 hj2]
  have hdisp : ∀ j : ℕ, a ≤ j → j < a + m →
      ‖Y (j + 1) - Y a‖ ≤ 2 * δ * (‖c s‖ + 1) / α := by
    intro j hj1 hj2
    obtain ⟨k, rfl⟩ : ∃ k, j = a + k := ⟨j - a, by omega⟩
    have := norm_sub_le_mul_of_step (y := Y) (a := a) (m := k + 1)
      (b := h * (‖c s‖ + 1) / α) fun i hi1 hi2 =>
        (hYn i).trans (by gcongr; exact hcj' i hi1 (by omega))
    have hk : ((k : ℝ) + 1) ≤ m := by exact_mod_cast (show k + 1 ≤ m by omega)
    calc ‖Y (a + k + 1) - Y a‖ ≤ ((k + 1 : ℕ) : ℝ) * (h * (‖c s‖ + 1) / α) := this
      _ = (((k : ℝ) + 1) * h) * (‖c s‖ + 1) / α := by push_cast; ring
      _ ≤ (2 * δ) * (‖c s‖ + 1) / α := by
        have : ((k : ℝ) + 1) * h ≤ 2 * δ := by nlinarith
        gcongr ?_ * _ / _
  set A := inner ℝ (c s) (z - Y a) + ε with hA
  have hstep : ∀ j, a ≤ j → j < a + m →
      bregman Φ (fderiv ℝ Φ) (Y (j + 1)) z - bregman Φ (fderiv ℝ Φ) (Y j) z ≤ h * A := by
    intro j hj1 hj2
    refine (hYb j z hz).trans (mul_le_mul_of_nonneg_left ?_ hh.le)
    have e : inner ℝ (c (j * h)) (z - Y (j + 1)) = inner ℝ (c s) (z - Y a) +
        inner ℝ (c (j * h) - c s) (z - Y (j + 1)) + inner ℝ (c s) (Y a - Y (j + 1)) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    have e1 : inner ℝ (c (j * h) - c s) (z - Y (j + 1)) ≤ ε₁ * DK :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul (hcj j hj1 hj2).le (hDK z hz _ (hYK _)) (norm_nonneg _) hε₁0)
    have e2 : inner ℝ (c s) (Y a - Y (j + 1)) ≤ ε / 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_sub_rev]
      calc ‖c s‖ * ‖Y (j + 1) - Y a‖ ≤ (‖c s‖ + 1) * (2 * δ * (‖c s‖ + 1) / α) :=
            mul_le_mul (by linarith) (hdisp j hj1 hj2) (norm_nonneg _) (by positivity)
        _ = 2 * δ * (‖c s‖ + 1) ^ 2 / α := by ring
        _ ≤ ε / 2 := hδ
    rw [e, hA]
    linarith
  have hsum := sub_le_mul_of_step (u := fun j => bregman Φ (fderiv ℝ Φ) (Y j) z) hstep
  have h1 : |(m : ℝ) * h - (t - s)| ≤ h := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have h2 : |A| ≤ ‖c s‖ * DK + ε := by
    have hε : 0 ≤ ε := by nlinarith [mul_nonneg hε₁0 hDK0]
    rw [hA]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hε]
    gcongr
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hDK z hz _ (hYK _)) (norm_nonneg _))
  have h3 : ((m : ℝ) * h - (t - s)) * A ≤ h * (‖c s‖ * DK + ε) :=
    calc ((m : ℝ) * h - (t - s)) * A ≤ |((m : ℝ) * h - (t - s)) * A| := le_abs_self _
      _ = |(m : ℝ) * h - (t - s)| * |A| := abs_mul _ _
      _ ≤ h * (‖c s‖ * DK + ε) := mul_le_mul h1 h2 (abs_nonneg _) hh.le
  nlinarith

private lemma continuousAt_bregman_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → ℝ} {p : E} (z : E) (h1 : DifferentiableAt ℝ Φ p)
    (h2 : DifferentiableAt ℝ (fderiv ℝ Φ) p) :
    ContinuousAt (fun q => bregman Φ (fderiv ℝ Φ) q z) p :=
  (continuousAt_const.sub h1.continuousAt).sub
    (h2.continuousAt.clm_apply (continuousAt_const.sub continuousAt_id))

/-- **Existence of a limit curve.** The piecewise-constant interpolants of the mirror-descent
iterates with steps `1 / (n + 1)` have a cluster point (pointwise convergence on a subnet) in the
compact set of curves in `K`. It starts at `x₀`, is Lipschitz with constant `M / α` wherever
`‖c‖ ≤ M`, and satisfies the one-sided Bregman inequality at every time `s ≥ 0`. -/
private lemma exists_limit_curve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) {Φ : E → ℝ}
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    {α : ℝ} (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {c : ℝ → E} (hc : ContinuousOn c (Ici 0)) {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ f : ℝ → E, f 0 = x₀ ∧ (∀ t, f t ∈ K) ∧
      (∀ T M : ℝ, (∀ r ∈ Icc 0 T, ‖c r‖ ≤ M) → ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ‖f t - f s‖ ≤ (t - s) * M / α) ∧
      (∀ s, 0 ≤ s → ∀ ε > 0, ∃ δ > 0, ∀ t, s < t → t < s + δ → ∀ z ∈ K,
        bregman Φ (fderiv ℝ Φ) (f t) z - bregman Φ (fderiv ℝ Φ) (f s) z ≤
          (t - s) * (inner ℝ (c s) (z - f s) + ε)) := by
  choose step hstepK hstep using
    exists_prox_step hKcompact hKconvex ⟨x₀, hx₀⟩ fun x hx => (hΦ x hx).1
  have hYK : ∀ h j, proxIterate step c x₀ h j ∈ K := by
    intro h j
    cases j with
    | zero => exact hx₀
    | succ j => exact hstepK _ _
  have hYopt : ∀ h (j : ℕ), ∀ z ∈ K, 0 ≤ (fderiv ℝ Φ (proxIterate step c x₀ h (j + 1)) -
      fderiv ℝ Φ (proxIterate step c x₀ h j)) (z - proxIterate step c x₀ h (j + 1)) +
      inner ℝ (h • c (j * h)) (z - proxIterate step c x₀ h (j + 1)) :=
    fun h j => hstep _ _
  have hYn : ∀ h, 0 < h → ∀ j : ℕ, ‖proxIterate step c x₀ h (j + 1) -
      proxIterate step c x₀ h j‖ ≤ h * ‖c (j * h)‖ / α := by
    intro h hh j
    have := norm_prox_step_le hα hstrong (hYK h j) (hYK h (j + 1)) (hYopt h j)
    rwa [norm_smul, Real.norm_of_nonneg hh.le] at this
  have hYb : ∀ h, 0 < h → ∀ j : ℕ, ∀ z ∈ K,
      bregman Φ (fderiv ℝ Φ) (proxIterate step c x₀ h (j + 1)) z -
        bregman Φ (fderiv ℝ Φ) (proxIterate step c x₀ h j) z ≤
        h * inner ℝ (c (j * h)) (z - proxIterate step c x₀ h (j + 1)) := by
    intro h hh j z hz
    have := bregman_prox_step_sub_le hα hstrong (hYK h j) (hYK h (j + 1)) (hYopt h j) hz
    rwa [real_inner_smul_left] at this
  set hn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hhn
  have hnpos : ∀ n, 0 < hn n := fun n => by positivity
  have hnlim : Tendsto hn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set F : ℕ → ℝ → E := fun n t => proxIterate step c x₀ (hn n) ⌊t / hn n⌋₊ with hF
  obtain ⟨f, hfU, hf⟩ := (isCompact_univ_pi fun _ : ℝ => hKcompact).exists_mapClusterPt
    (f := atTop) (u := F)
    (tendsto_principal.2 (Eventually.of_forall fun n => mem_univ_pi.2 fun t => hYK _ _))
  have hfK : ∀ t, f t ∈ K := fun t => mem_univ_pi.1 hfU t
  obtain ⟨DK, hDK⟩ : ∃ DK, ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ DK := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hKcompact.isBounded
    exact ⟨C, fun a ha b hb => by rw [← dist_eq_norm]; exact hC ha hb⟩
  have hDK0 : 0 ≤ DK := (norm_nonneg _).trans (hDK x₀ hx₀ x₀ hx₀)
  refine ⟨f, ?_, hfK, ?_, ?_⟩
  · have := le_zero_of_mapClusterPt hf (R := fun g => ‖g 0 - x₀‖)
      ((continuous_apply 0).sub continuous_const).norm.continuousAt tendsto_const_nhds
      (e := fun _ => 0) (Eventually.of_forall fun n => by simp [hF, proxIterate])
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · intro T M hM s t hs hst htT
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hs.trans (hst.trans htT)⟩)
    have := le_zero_of_mapClusterPt hf (R := fun g => ‖g t - g s‖ - (t - s) * M / α)
      (((continuous_apply t).sub (continuous_apply s)).norm.sub continuous_const).continuousAt
      (e := fun n => hn n * M / α) (by simpa using (hnlim.mul_const M).div_const α)
      (Eventually.of_forall fun n => by
        have := norm_interp_sub_le hα (hnpos n) (hYn _ (hnpos n)) hM hs hst htT
        have e : (t - s + hn n) * M / α = (t - s) * M / α + hn n * M / α := by ring
        simp only [hF]
        linarith)
    linarith
  · intro s hs ε hε
    set ε₁ := min 1 (ε / (2 * (DK + 1))) with hε₁
    have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
    obtain ⟨δ₁, hδ₁, hcδ⟩ := Metric.continuousWithinAt_iff.1 (hc s hs) ε₁ hε₁0
    set δ := min δ₁ (ε * α / (4 * (‖c s‖ + 1) ^ 2)) with hδdef
    have hδ : 0 < δ := lt_min hδ₁ (by positivity)
    refine ⟨δ, hδ, fun t hst htδ z hz => ?_⟩
    have hcs : ∀ r, 0 ≤ r → |r - s| < δ → ‖c r - c s‖ < ε₁ := fun r hr hrs => by
      rw [← dist_eq_norm]
      exact hcδ hr (by rw [Real.dist_eq]; exact hrs.trans_le (min_le_left _ _))
    have hε₁DK : ε₁ * DK ≤ ε / 2 := by
      have h1 : ε₁ ≤ ε / (2 * (DK + 1)) := min_le_right _ _
      calc ε₁ * DK ≤ ε / (2 * (DK + 1)) * (DK + 1) := by gcongr; linarith
        _ = ε / 2 := by field_simp
    have hδc : 2 * δ * (‖c s‖ + 1) ^ 2 / α ≤ ε / 2 := by
      have h1 : δ ≤ ε * α / (4 * (‖c s‖ + 1) ^ 2) := min_le_right _ _
      calc 2 * δ * (‖c s‖ + 1) ^ 2 / α
          ≤ 2 * (ε * α / (4 * (‖c s‖ + 1) ^ 2)) * (‖c s‖ + 1) ^ 2 / α := by gcongr
        _ = ε / 2 := by field_simp; ring
    have hcont : ContinuousAt (fun g : ℝ → E => bregman Φ (fderiv ℝ Φ) (g t) z -
        bregman Φ (fderiv ℝ Φ) (g s) z - (t - s) * (inner ℝ (c s) (z - g s) + ε)) f := by
      have ht := (continuousAt_bregman_left z (hΦ _ (hfK t)).1 (hΦ _ (hfK t)).2).comp
        (f := fun g : ℝ → E => g t) (continuous_apply t).continuousAt
      have hs' := (continuousAt_bregman_left z (hΦ _ (hfK s)).1 (hΦ _ (hfK s)).2).comp
        (f := fun g : ℝ → E => g s) (continuous_apply s).continuousAt
      exact (ht.sub hs').sub (continuousAt_const.mul
        ((continuous_const.inner (continuous_const.sub (continuous_apply s))).add
          continuous_const).continuousAt)
    have := le_zero_of_mapClusterPt hf hcont (e := fun n => hn n * (‖c s‖ * DK + ε))
      (by simpa using hnlim.mul_const (‖c s‖ * DK + ε)) (by
        filter_upwards [hnlim.eventually (gt_mem_nhds hδ)] with n hnδ
        have := bregman_interp_sub_le hα (hnpos n) (hYK _) (hYn _ (hnpos n))
          (hYb _ (hnpos n)) hDK hs hcs (min_le_left _ _) hε₁DK hδc hnδ.le hst htδ hz
        simp only [hF]
        linarith)
    linarith

/-- **Symmetry of the second derivative along `K`.** If `Φ` is differentiable at every point of
the convex set `K` and `Φ'` is differentiable at `p ∈ K`, then `Φ''(p)` is symmetric on
directions `a - p`, `b - p` with `a, b ∈ K`, even when `K` has empty interior: the function
`(s, r) ↦ Φ (p + s (a - p) + r (b - p))` on the square `[0, 1/2]²`, whose image lies in `K`, is
defined on a planar convex set with nonempty interior. -/
private lemma fderiv_fderiv_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {Φ : E → ℝ} (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x)
    {p a b : E} (hp : p ∈ K) (ha : a ∈ K) (hb : b ∈ K)
    (hp2 : DifferentiableAt ℝ (fderiv ℝ Φ) p) :
    fderiv ℝ (fderiv ℝ Φ) p (a - p) (b - p) = fderiv ℝ (fderiv ℝ Φ) p (b - p) (a - p) := by
  set A : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a - p) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b - p) with hA
  have hAapp : ∀ σ : ℝ × ℝ, A σ = σ.1 • (a - p) + σ.2 • (b - p) := fun σ => by simp [hA]
  set S : Set (ℝ × ℝ) := Icc 0 (1 / 2) ×ˢ Icc 0 (1 / 2) with hS
  have hSK : ∀ σ ∈ S, p + A σ ∈ K := by
    rintro ⟨s, r⟩ ⟨⟨hs0, hs1⟩, ⟨hr0, hr1⟩⟩
    have h1 : p + (2 * s) • (a - p) ∈ K :=
      hK.add_smul_sub_mem hp ha ⟨by linarith, by linarith⟩
    have h2 : p + (2 * r) • (b - p) ∈ K :=
      hK.add_smul_sub_mem hp hb ⟨by linarith, by linarith⟩
    have := hK h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    rw [hAapp]
    module
  have hint : interior S = Ioo 0 (1 / 2) ×ˢ Ioo 0 (1 / 2) := by
    rw [hS, interior_prod_eq, interior_Icc]
  have hne : (interior S).Nonempty := ⟨(1 / 4, 1 / 4), by rw [hint]; norm_num⟩
  have hf : ∀ σ ∈ interior S, HasFDerivAt (fun σ => Φ (p + A σ))
      ((fderiv ℝ Φ (p + A σ)).comp A) σ := fun σ hσ =>
    (hΦ _ (hSK σ (interior_subset hσ))).hasFDerivAt.comp σ (A.hasFDerivAt.const_add p)
  have h1 : HasFDerivAt (fun σ => fderiv ℝ Φ (p + A σ))
      ((fderiv ℝ (fderiv ℝ Φ) p).comp A) 0 := by
    have : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) p) (p + A 0) := by
      simpa using hp2.hasFDerivAt
    exact this.comp (0 : ℝ × ℝ) (A.hasFDerivAt.const_add p)
  have key := ((convex_Icc _ _).prod (convex_Icc _ _)).second_derivative_within_at_symmetric
    hne hf ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
    (h1.clm_comp (hasFDerivAt_const A 0)).hasFDerivWithinAt (1, 0) (0, 1)
  simpa [hAapp] using key

/-- The symmetry of `fderiv_fderiv_symm` extends to the velocity of a curve that stays in `K`
after time `t`. -/
private lemma fderiv_fderiv_symm_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) {Φ : E → ℝ}
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x) {γ : ℝ → E} {u : E} {t : ℝ}
    (hu : HasDerivAt γ u t) (hγK : ∀ r, t ≤ r → γ r ∈ K)
    (hp2 : DifferentiableAt ℝ (fderiv ℝ Φ) (γ t)) {q : E} (hq : q ∈ K) :
    fderiv ℝ (fderiv ℝ Φ) (γ t) u (q - γ t) = fderiv ℝ (fderiv ℝ Φ) (γ t) (q - γ t) u := by
  set B := fderiv ℝ (fderiv ℝ Φ) (γ t)
  have hs : Tendsto (slope γ t) (𝓝[>] t) (𝓝 u) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hu.hasDerivWithinAt
  have h1 := ((B.flip (q - γ t)).continuous.tendsto u).comp hs
  have h2 := ((B (q - γ t)).continuous.tendsto u).comp hs
  rw [ContinuousLinearMap.flip_apply] at h1
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply, ContinuousLinearMap.flip_apply, slope_def_module, map_smul]
  rw [fderiv_fderiv_symm hK hΦ (hγK t le_rfl) (hγK r (le_of_lt hr)) hq hp2]

/-- A bilinear form represented by an operator through the inner product has norm at most the
operator norm. -/
private lemma opNorm_le_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {H : E →L[ℝ] E} (h : ∀ v w, B v w = inner ℝ (H v) w) :
    ‖B‖ ≤ ‖H‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [h, Real.norm_eq_abs]
  calc |inner ℝ (H v) w| ≤ ‖H v‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖H‖ * ‖v‖ * ‖w‖ := by gcongr; exact H.le_opNorm v

/-- **Second-order Taylor bound for the gradient.** If `Φ''` is `L`-Lipschitz on the convex set
`K`, then `‖Φ'(q) - Φ'(p) - Φ''(p) (q - p)‖ ≤ L ‖q - p‖²` on `K`. -/
private lemma norm_fderiv_sub_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {Φ : E → ℝ}
    (hΦ2 : ∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ Φ) x) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ Φ) x - fderiv ℝ (fderiv ℝ Φ) y‖ ≤ L * ‖x - y‖)
    {p q : E} (hp : p ∈ K) (hq : q ∈ K) :
    ‖fderiv ℝ Φ q - fderiv ℝ Φ p - fderiv ℝ (fderiv ℝ Φ) p (q - p)‖ ≤
      L * ‖q - p‖ * ‖q - p‖ := by
  have hseg : segment ℝ p q ⊆ K := hK.segment_subset hp hq
  have := (convex_segment p q).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => fderiv ℝ Φ z - fderiv ℝ (fderiv ℝ Φ) p z)
    (f' := fun z => fderiv ℝ (fderiv ℝ Φ) z - fderiv ℝ (fderiv ℝ Φ) p)
    (C := L * ‖q - p‖)
    (fun z hz => ((hΦ2 z (hseg hz)).hasFDerivAt.sub
      (fderiv ℝ (fderiv ℝ Φ) p).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz => by
      refine (hL z (hseg hz) p hp).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [segment_eq_image'] at hz
      obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ0]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ1)
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  convert this using 2
  rw [map_sub]
  abel

/-- A curve with `‖f t - f s‖ ≤ (t - s) C` for `0 ≤ s ≤ t ≤ T` is `C`-Lipschitz on `[0, T]`. -/
private lemma lipschitzOnWith_Icc_of_le {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E}
    {T C : ℝ} (hC : 0 ≤ C) (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ‖f t - f s‖ ≤ (t - s) * C) :
    LipschitzOnWith (Real.toNNReal C) f (Icc 0 T) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [Real.coe_toNNReal _ hC, dist_eq_norm, Real.dist_eq]
  rcases le_total a b with hab | hab
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.2 hab), neg_sub, mul_comm]
    exact h a b ha.1 hab hb.2
  · rw [abs_of_nonneg (sub_nonneg.2 hab), mul_comm]
    exact h b a hb.1 hab ha.2

/-- The Bregman divergence `(a, b) ↦ D(a; b)` is Lipschitz on `K × K` when `Φ` and `Φ'` are
Lipschitz and bounded there. -/
private lemma lipschitzOnWith_bregman {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {Φ : E → ℝ} {CΦ CB DK : ℝ} (hCΦ0 : 0 ≤ CΦ) (hCB0 : 0 ≤ CB)
    (hΦL : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ CΦ * ‖x - y‖)
    (hdΦ : ∀ x ∈ K, ‖fderiv ℝ Φ x‖ ≤ CΦ)
    (hdΦL : ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ CB * ‖x - y‖)
    (hDK : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ DK) :
    LipschitzOnWith (Real.toNNReal (4 * CΦ + CB * DK))
      (fun z : E × E => bregman Φ (fderiv ℝ Φ) z.2 z.1) (K ×ˢ K) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  obtain ⟨a, b⟩ := z
  obtain ⟨a', b'⟩ := w
  obtain ⟨ha, hb⟩ := hz
  obtain ⟨ha', hb'⟩ := hw
  have hDK0 : 0 ≤ DK := (norm_nonneg _).trans (hDK a ha a ha)
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Prod.dist_eq, dist_eq_norm,
    dist_eq_norm]
  set d := max ‖a - a'‖ ‖b - b'‖
  have h1 : ‖a - a'‖ ≤ d := le_max_left _ _
  have h2 : ‖b - b'‖ ≤ d := le_max_right _ _
  have e1 := hΦL a ha a' ha'
  have e2 := hΦL b hb b' hb'
  have e3 : ‖fderiv ℝ Φ b (a - b) - fderiv ℝ Φ b' (a' - b')‖ ≤
      CB * d * DK + CΦ * (d + d) := by
    have : fderiv ℝ Φ b (a - b) - fderiv ℝ Φ b' (a' - b') =
        (fderiv ℝ Φ b - fderiv ℝ Φ b') (a - b) + fderiv ℝ Φ b' ((a - a') - (b - b')) := by
      simp only [sub_apply, map_sub]; abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc _ ≤ ‖fderiv ℝ Φ b - fderiv ℝ Φ b'‖ * ‖a - b‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (CB * d) * DK := mul_le_mul ((hdΦL b hb b' hb').trans
            (mul_le_mul_of_nonneg_left h2 hCB0)) (hDK a ha b hb) (norm_nonneg _) (by positivity)
    · calc _ ≤ ‖fderiv ℝ Φ b'‖ * ‖(a - a') - (b - b')‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ CΦ * (d + d) := mul_le_mul (hdΦ b' hb')
            ((norm_sub_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _) hCΦ0
  rw [Real.norm_eq_abs] at e1 e2 e3
  have e1' : CΦ * ‖a - a'‖ ≤ CΦ * d := mul_le_mul_of_nonneg_left h1 hCΦ0
  have e2' : CΦ * ‖b - b'‖ ≤ CΦ * d := mul_le_mul_of_nonneg_left h2 hCΦ0
  simp only [bregman]
  rw [abs_le] at e1 e2 e3 ⊢
  constructor <;> nlinarith

/-- **Uniqueness against a Lipschitz solution.** If the Hessian is Lipschitz on `K`, any solution
`y` agrees with a solution `f` whose increments satisfy `‖f t - f s‖ ≤ (t - s) M / α` wherever
`‖c‖ ≤ M`: the Bregman divergence `V t = D(f t; y t)` satisfies `V' ≤ k V` almost everywhere and
vanishes at `0`, so `e^{-k t} V t` is nonincreasing by the fundamental theorem of calculus for
absolutely continuous functions. -/
private lemma eq_of_isContinuousTimeMirrorDescent {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    {α : ℝ} (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {L : ℝ≥0} (hL : LipschitzOnWith L (hessian Φ) K)
    {c : ℝ → EuclideanSpace ℝ (Fin N)} (hc : ContinuousOn c (Ici 0))
    {x₀ : EuclideanSpace ℝ (Fin N)} {f y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hfK : ∀ t, f t ∈ K)
    (hfLip : ∀ T M : ℝ, (∀ r ∈ Icc 0 T, ‖c r‖ ≤ M) → ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖f t - f s‖ ≤ (t - s) * M / α)
    (hf : IsContinuousTimeMirrorDescent K Φ c f x₀)
    (hy : IsContinuousTimeMirrorDescent K Φ c y x₀) {T : ℝ} (hT : 0 ≤ T) : y T = f T := by
  obtain ⟨hf0, -, hfAC, hfae⟩ := hf
  obtain ⟨hy0, hyK, hyAC, hyae⟩ := hy
  have hBH : ∀ x v w, fderiv ℝ (fderiv ℝ Φ) x v w = inner ℝ (hessian Φ x v) w :=
    fun x v w => by rw [hessian, InnerProductSpace.continuousLinearMapOfBilin_apply]
  obtain ⟨DK, hDK⟩ : ∃ DK, ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ DK := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hKcompact.isBounded
    exact ⟨C, fun a ha b hb => by rw [← dist_eq_norm]; exact hC ha hb⟩
  obtain ⟨CΦ, hCΦ⟩ := hKcompact.exists_bound_of_continuousOn (f := fderiv ℝ Φ)
    fun x hx => (hΦ x hx).2.continuousAt.continuousWithinAt
  obtain ⟨CH, hCH⟩ := hKcompact.exists_bound_of_continuousOn hL.continuousOn
  have hCΦ0 : 0 ≤ CΦ := (norm_nonneg _).trans (hCΦ _ (hfK 0))
  have hCH0 : 0 ≤ CH := (norm_nonneg _).trans (hCH _ (hfK 0))
  have hCB : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ CH := fun x hx =>
    (opNorm_le_of_inner (hBH x)).trans (hCH x hx)
  have hBL : ∀ x ∈ K, ∀ z ∈ K,
      ‖fderiv ℝ (fderiv ℝ Φ) x - fderiv ℝ (fderiv ℝ Φ) z‖ ≤ L * ‖x - z‖ := by
    intro x hx z hz
    refine (opNorm_le_of_inner (H := hessian Φ x - hessian Φ z) fun v w => ?_).trans ?_
    · rw [sub_apply, sub_apply, hBH, hBH, sub_apply, inner_sub_left]
    · rw [← dist_eq_norm, ← dist_eq_norm]
      exact hL.dist_le_mul x hx z hz
  have hΦL : ∀ x ∈ K, ∀ z ∈ K, ‖Φ x - Φ z‖ ≤ CΦ * ‖x - z‖ := fun x hx z hz =>
    hKconvex.norm_image_sub_le_of_norm_fderiv_le (fun w hw => (hΦ w hw).1) hCΦ hz hx
  have hdΦL : ∀ x ∈ K, ∀ z ∈ K, ‖fderiv ℝ Φ x - fderiv ℝ Φ z‖ ≤ CH * ‖x - z‖ :=
    fun x hx z hz =>
      hKconvex.norm_image_sub_le_of_norm_fderiv_le (fun w hw => (hΦ w hw).2) hCB hz hx
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (T + 1) ⊆ Ici 0))
  have hM' : ∀ r ∈ Icc 0 (T + 1), ‖c r‖ ≤ max M 0 := fun r hr =>
    (hM r hr).trans (le_max_left _ _)
  have hM'0 : 0 ≤ max M 0 := le_max_right _ _
  have hfLipT : LipschitzOnWith (Real.toNNReal (max M 0 / α)) f (Icc 0 (T + 1)) :=
    lipschitzOnWith_Icc_of_le (by positivity) fun s t hs hst htT => by
      have := hfLip (T + 1) (max M 0) hM' s t hs hst htT
      rwa [mul_div_assoc] at this
  set k := 2 * L * max M 0 / α ^ 2 with hk
  set V : ℝ → ℝ := fun t => bregman Φ (fderiv ℝ Φ) (y t) (f t) with hV
  set W : ℝ → ℝ := fun t => Real.exp (-k * t) * V t with hW
  have hVAC : AbsolutelyContinuousOnInterval V 0 T :=
    (lipschitzOnWith_bregman hCΦ0 hCH0 hΦL hCΦ hdΦL hDK).comp_absolutelyContinuousOnInterval
      (g := fun t => (f t, y t))
      (fun t ht => ⟨hfK t, hyK t (by rw [uIcc_of_le hT] at ht; exact ht.1)⟩)
      (absolutelyContinuousOnInterval_prodMk (hfAC T hT) (hyAC T hT))
  have hWAC : AbsolutelyContinuousOnInterval W 0 T :=
    (ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)).fun_mul hVAC
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ -deriv W t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ ({0} : Set ℝ)ᶜ :=
      compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).1 hfae,
      (ae_restrict_iff' measurableSet_Ici).1 hyae, h0] with t hft hyt ht0 htT
    have ht : 0 < t := lt_of_le_of_ne htT.1 (Ne.symm (mem_compl_singleton_iff.1 ht0))
    obtain ⟨u, hu, hfinc⟩ := hft htT.1
    obtain ⟨w, hw, hyinc⟩ := hyt htT.1
    have hpK : f t ∈ K := hfK t
    have hqK : y t ∈ K := hyK t ht.le
    have hub : ‖u‖ ≤ max M 0 / α := by
      have := hu.le_of_lipschitzOn (isOpen_Ioo.mem_nhds ⟨ht, by linarith [htT.2]⟩)
        (hfLipT.mono Ioo_subset_Icc_self)
      rwa [Real.coe_toNNReal _ (by positivity)] at this
    have hVd : HasDerivAt V (fderiv ℝ Φ (f t) u - fderiv ℝ Φ (y t) w -
        (fderiv ℝ (fderiv ℝ Φ) (y t) w (f t - y t) + fderiv ℝ Φ (y t) (u - w))) t :=
      hasDerivAt_bregman hu hw (hΦ _ hpK).1 (hΦ _ hqK).1 (hΦ _ hqK).2
    have i1 : inner ℝ (-(hessian Φ (f t) u + c t)) (y t - f t) ≤ 0 := hfinc.2 (y t) hqK
    have i2 : inner ℝ (-(hessian Φ (y t) w + c t)) (f t - y t) ≤ 0 := hyinc.2 (f t) hpK
    rw [inner_neg_left, inner_add_left, ← hBH, inner_sub_right] at i1 i2
    have hsym := fderiv_fderiv_symm_of_hasDerivAt hKconvex (fun x hx => (hΦ x hx).1) hu
      (fun r _ => hfK r) (hΦ _ hpK).2 hqK
    have htay := norm_fderiv_sub_sub_le hKconvex (fun x hx => (hΦ x hx).2) L.2 hBL hpK hqK
    have hX : -(fderiv ℝ Φ (y t) - fderiv ℝ Φ (f t) -
        fderiv ℝ (fderiv ℝ Φ) (f t) (y t - f t)) u ≤
        ‖fderiv ℝ Φ (y t) - fderiv ℝ Φ (f t) - fderiv ℝ (fderiv ℝ Φ) (f t) (y t - f t)‖ *
          ‖u‖ :=
      (neg_le_abs _).trans (by rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _)
    rw [sub_apply, sub_apply] at hX
    have hpq : ‖y t - f t‖ ^ 2 ≤ 2 / α * V t := by
      have := hstrong (y t) hqK (f t) hpK
      rw [norm_sub_rev] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]
      simp only [hV]
      nlinarith
    have hkey : fderiv ℝ Φ (f t) u - fderiv ℝ Φ (y t) w -
        (fderiv ℝ (fderiv ℝ Φ) (y t) w (f t - y t) + fderiv ℝ Φ (y t) (u - w)) ≤ k * V t := by
      rw [map_sub (fderiv ℝ Φ (y t)) u w]
      calc _ ≤ -(fderiv ℝ Φ (y t) u - fderiv ℝ Φ (f t) u -
            fderiv ℝ (fderiv ℝ Φ) (f t) (y t - f t) u) := by linarith
        _ ≤ ‖fderiv ℝ Φ (y t) - fderiv ℝ Φ (f t) - fderiv ℝ (fderiv ℝ Φ) (f t) (y t - f t)‖ *
              ‖u‖ := hX
        _ ≤ (L * ‖y t - f t‖ * ‖y t - f t‖) * (max M 0 / α) :=
            mul_le_mul htay hub (norm_nonneg _) (by positivity)
        _ = (L * max M 0 / α) * ‖y t - f t‖ ^ 2 := by ring
        _ ≤ (L * max M 0 / α) * (2 / α * V t) := by gcongr
        _ = k * V t := by rw [hk]; field_simp
    have hE : HasDerivAt (fun r => Real.exp (-k * r)) (Real.exp (-k * t) * (-k * 1)) t :=
      ((hasDerivAt_id' t).const_mul (-k)).exp
    have hWd : deriv W t = Real.exp (-k * t) * (-k * 1) * V t +
        Real.exp (-k * t) * (fderiv ℝ Φ (f t) u - fderiv ℝ Φ (y t) w -
          (fderiv ℝ (fderiv ℝ Φ) (y t) w (f t - y t) + fderiv ℝ Φ (y t) (u - w))) :=
      (hE.mul hVd).deriv
    rw [hWd]
    have := Real.exp_pos (-k * t)
    nlinarith
  have hint := hWAC.integral_deriv_eq_sub
  have hnonneg := intervalIntegral.integral_nonneg_of_ae_restrict hT hderiv
  rw [intervalIntegral.integral_neg, hint] at hnonneg
  have hW0 : W 0 = 0 := by simp [hW, hV, bregman, hf0, hy0]
  have hVT : V T ≤ 0 := by
    have := Real.exp_pos (-k * T)
    simp only [hW] at hnonneg
    nlinarith
  have hsc := hstrong (y T) (hyK T hT) (f T) (hfK T)
  have h0 : ‖f T - y T‖ ^ 2 = 0 := by
    simp only [hV] at hVT
    refine le_antisymm ?_ (sq_nonneg _)
    nlinarith
  rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero] at h0
  exact h0.symm

/-- **Existence.** The limit curve of `exists_limit_curve` is a solution: it is Lipschitz on
bounded intervals, hence absolutely continuous and (Rademacher) differentiable almost everywhere,
and at every point of differentiability `t > 0` the one-sided Bregman inequality, differentiated
at `t`, is the variational inequality defining the normal cone. -/
private lemma exists_lipschitz_isContinuousTimeMirrorDescent {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    {α : ℝ} (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {c : ℝ → EuclideanSpace ℝ (Fin N)} (hc : ContinuousOn c (Ici 0))
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ K) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin N), IsContinuousTimeMirrorDescent K Φ c f x₀ ∧
      (∀ t, f t ∈ K) ∧
      ∀ T M : ℝ, (∀ r ∈ Icc 0 T, ‖c r‖ ≤ M) → ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ‖f t - f s‖ ≤ (t - s) * M / α := by
  obtain ⟨f, hf0, hfK, hfLip, hfEVI⟩ :=
    exists_limit_curve hKcompact hKconvex hΦ hα hstrong hc hx₀
  have hfLipOn : ∀ T : ℝ, ∃ C : ℝ≥0, LipschitzOnWith C f (Icc 0 T) := by
    intro T
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0))
    refine ⟨_, lipschitzOnWith_Icc_of_le (C := max M 0 / α) (by positivity)
      fun s t hs hst htT => ?_⟩
    have := hfLip T (max M 0) (fun r hr => (hM r hr).trans (le_max_left _ _)) s t hs hst htT
    rwa [mul_div_assoc] at this
  have hBH : ∀ x v w, fderiv ℝ (fderiv ℝ Φ) x v w = inner ℝ (hessian Φ x v) w :=
    fun x v w => by rw [hessian, InnerProductSpace.continuousLinearMapOfBilin_apply]
  have hinc : ∀ t, 0 < t → ∀ v, HasDerivAt f v t →
      -(hessian Φ (f t) v + c t) ∈ normalCone K (f t) := by
    intro t ht v hv
    refine ⟨hfK t, fun z hz => ?_⟩
    have hder := hasDerivAt_bregman (hasDerivAt_const t z) hv (hΦ z hz).1 (hΦ _ (hfK t)).1
      (hΦ _ (hfK t)).2
    have hle : ∀ ε, 0 < ε →
        -(fderiv ℝ (fderiv ℝ Φ) (f t) v (z - f t)) ≤ inner ℝ (c t) (z - f t) + ε := by
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := hfEVI t ht.le ε hε
      have := le_of_hasDerivAt_of_sub_le hder (B := inner ℝ (c t) (z - f t) + ε) <| by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : t < t + δ)] with r hr
        exact hδ' r hr.1 hr.2 z hz
      simp only [map_zero, zero_sub, map_neg] at this
      linarith
    have := le_of_forall_pos_le_add hle
    rw [inner_neg_left, inner_add_left, ← hBH]
    linarith
  have hfdiff : ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → DifferentiableAt ℝ f t := by
    have h : ∀ n : ℕ, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo 0 (n : ℝ) →
        DifferentiableAt ℝ f t := by
      intro n
      obtain ⟨C, hC⟩ := hfLipOn n
      filter_upwards [(hC.mono Ioo_subset_Icc_self).ae_differentiableWithinAt_of_mem
        (μ := volume)] with t ht htn
      exact (ht htn).differentiableAt (isOpen_Ioo.mem_nhds htn)
    filter_upwards [ae_all_iff.2 h] with t ht htpos
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ht n ⟨htpos, hn⟩
  have hCMD : IsContinuousTimeMirrorDescent K Φ c f x₀ := by
    refine ⟨hf0, fun t _ => hfK t, fun T hT => ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hfLipOn T
      exact LipschitzOnWith.absolutelyContinuousOnInterval (by rwa [uIcc_of_le hT])
    · rw [ae_restrict_iff' measurableSet_Ici]
      have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ ({0} : Set ℝ)ᶜ :=
        compl_mem_ae_iff.2 (measure_singleton 0)
      filter_upwards [hfdiff, h0] with t ht ht0 htpos
      have htpos' : 0 < t := lt_of_le_of_ne htpos (Ne.symm (mem_compl_singleton_iff.1 ht0))
      exact ⟨deriv f t, (ht htpos').hasDerivAt, hinc t htpos' _ (ht htpos').hasDerivAt⟩
  exact ⟨f, hCMD, hfK, hfLip⟩

end Auxiliary

/-- **Existence of continuous-time mirror descent.** Equip $\mathbb{R}^N$ with the Euclidean
inner product $\langle \cdot, \cdot \rangle$ and norm $\|\cdot\|$, and let
$K \subseteq \mathbb{R}^N$ be compact and convex. Let $\Phi : \mathbb{R}^N \to \mathbb{R}$ be
twice differentiable at every point of $K$ (both $\Phi$ and its derivative $\Phi'$ are
differentiable there) and strongly convex on $K$ with modulus $\alpha > 0$ in the Bregman form:
for all $p, q \in K$, $\frac{\alpha}{2} \|q - p\|^2 \le \Phi(q) - \Phi(p) - \Phi'(p)(q - p)$.
Let the cost $c : \mathbb{R} \to \mathbb{R}^N$ be continuous on $[0, \infty)$, and let
$x_0 \in K$. Then there is a curve $x : \mathbb{R} \to \mathbb{R}^N$ with $x(0) = x_0$ and
$x(t) \in K$ for all $t \ge 0$, absolutely continuous on $[0, T]$ for every $T \ge 0$, such that
for almost every $t \ge 0$ it is differentiable at $t$ and
$\nabla^2 \Phi(x(t))\, \dot{x}(t) \in -c(t) - N_K(x(t))$, that is,
$-(\nabla^2 \Phi(x(t))\, \dot{x}(t) + c(t)) \in N_K(x(t))$. Here the Hessian $\nabla^2 \Phi(p)$
is the linear map of $\mathbb{R}^N$ with $\langle \nabla^2 \Phi(p)\, v, w \rangle = \Phi''(p)(v, w)$
for all $v, w$, and the normal cone $N_K(p)$ of $K$ at $p \in K$ is the set of all
$n \in \mathbb{R}^N$ with $\langle n, z - p \rangle \le 0$ for all $z \in K$.

Theorem 2.2 of Bubeck, Cohen, Lee, Lee and Mądry allows a cost $f(t, x)$ that also depends on
the state, and assumes that $\nabla^2 \Phi(x)^{-1}$ is continuous. This theorem is its case of a
cost that depends on time only, $f(t, x) = -c(t)$, with the inclusion written, as in (2.3) of
Bubeck, Cohen, Lee and Lee, in the form $\nabla^2 \Phi(x)\, \dot{x} \in -c - N_K(x)$. The
statement without the inverse-Hessian hypothesis is derived here.

Sources:
- [S. Bubeck, M. B. Cohen, J. R. Lee, Y. T. Lee and A. Mądry, *k-server via multiscale entropic
  regularization* (Theorem 2.2)][bubeck2017kserver]
- [S. Bubeck, M. B. Cohen, J. R. Lee and Y. T. Lee, *Metrical task systems on trees via mirror
  descent and unfair gluing* (§2.4, (2.3))][bubeck2020mts] -/
public theorem exists_isContinuousTimeMirrorDescent {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    {α : ℝ} (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {c : ℝ → EuclideanSpace ℝ (Fin N)} (hc : ContinuousOn c (Set.Ici 0))
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ K) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin N), IsContinuousTimeMirrorDescent K Φ c x x₀ :=
  let ⟨f, hf, _⟩ :=
    exists_lipschitz_isContinuousTimeMirrorDescent hKcompact hKconvex hΦ hα hstrong hc hx₀
  ⟨f, hf⟩

/-- **Uniqueness of continuous-time mirror descent.** Equip $\mathbb{R}^N$ with the Euclidean
inner product $\langle \cdot, \cdot \rangle$ and norm $\|\cdot\|$, and let
$K \subseteq \mathbb{R}^N$ be compact and convex. Let $\Phi : \mathbb{R}^N \to \mathbb{R}$ be
twice differentiable at every point of $K$ (both $\Phi$ and its derivative $\Phi'$ are
differentiable there) and strongly convex on $K$ with modulus $\alpha > 0$ in the Bregman form:
for all $p, q \in K$, $\frac{\alpha}{2} \|q - p\|^2 \le \Phi(q) - \Phi(p) - \Phi'(p)(q - p)$.
Let its Hessian be Lipschitz on $K$: for some $L \ge 0$,
$\|\nabla^2 \Phi(p) - \nabla^2 \Phi(q)\| \le L \|p - q\|$ in the operator norm for all
$p, q \in K$. Let the cost $c : \mathbb{R} \to \mathbb{R}^N$ be continuous on $[0, \infty)$. If
two curves $x, y : \mathbb{R} \to \mathbb{R}^N$ are both continuous-time mirror descent from the
same point $x_0$, then $x(t) = y(t)$ for every $t \ge 0$. Here a curve $x$ is continuous-time
mirror descent from $x_0$ when $x(0) = x_0$, $x(t) \in K$ for all $t \ge 0$, $x$ is absolutely
continuous on $[0, T]$ for every $T \ge 0$, and for almost every $t \ge 0$ it is differentiable
at $t$ and $\nabla^2 \Phi(x(t))\, \dot{x}(t) \in -c(t) - N_K(x(t))$, that is,
$-(\nabla^2 \Phi(x(t))\, \dot{x}(t) + c(t)) \in N_K(x(t))$. The Hessian $\nabla^2 \Phi(p)$ is
the linear map of $\mathbb{R}^N$ with $\langle \nabla^2 \Phi(p)\, v, w \rangle = \Phi''(p)(v, w)$
for all $v, w$, and the normal cone $N_K(p)$ of $K$ at $p \in K$ is the set of all
$n \in \mathbb{R}^N$ with $\langle n, z - p \rangle \le 0$ for all $z \in K$.

Theorem 2.2 of Bubeck, Cohen, Lee, Lee and Mądry allows a cost $f(t, x)$ that also depends on
the state; it assumes that $\nabla^2 \Phi(x)^{-1}$ is continuous and, for uniqueness, that
$\nabla^2 \Phi$ is Lipschitz and $f$ is locally Lipschitz. This theorem is its uniqueness
statement for a cost that depends on time only, $f(t, x) = -c(t)$, with the inclusion written,
as in (2.3) of Bubeck, Cohen, Lee and Lee, in the form
$\nabla^2 \Phi(x)\, \dot{x} \in -c - N_K(x)$. The statement without the inverse-Hessian
hypothesis and without the local Lipschitz hypothesis on the cost is derived here.

Sources:
- [S. Bubeck, M. B. Cohen, J. R. Lee, Y. T. Lee and A. Mądry, *k-server via multiscale entropic
  regularization* (Theorem 2.2)][bubeck2017kserver]
- [S. Bubeck, M. B. Cohen, J. R. Lee and Y. T. Lee, *Metrical task systems on trees via mirror
  descent and unfair gluing* (§2.4, (2.3))][bubeck2020mts] -/
public theorem IsContinuousTimeMirrorDescent.eqOn {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    {α : ℝ} (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {L : ℝ≥0} (hL : LipschitzOnWith L (hessian Φ) K)
    {c : ℝ → EuclideanSpace ℝ (Fin N)} (hc : ContinuousOn c (Set.Ici 0))
    {x₀ : EuclideanSpace ℝ (Fin N)} {x y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsContinuousTimeMirrorDescent K Φ c x x₀)
    (hy : IsContinuousTimeMirrorDescent K Φ c y x₀) :
    Set.EqOn x y (Set.Ici 0) := by
  obtain ⟨f, hf, hfK, hfLip⟩ := exists_lipschitz_isContinuousTimeMirrorDescent hKcompact
    hKconvex hΦ hα hstrong hc (hx.1 ▸ hx.2.1 0 le_rfl)
  intro t ht
  have hxt := eq_of_isContinuousTimeMirrorDescent hKcompact hKconvex hΦ hα hstrong hL hc hfK
    hfLip hf hx ht
  have hyt := eq_of_isContinuousTimeMirrorDescent hKcompact hKconvex hΦ hα hstrong hL hc hfK
    hfLip hf hy ht
  rw [hxt, hyt]

-- `hinverse` and `hHinv` keep the source's statement; the two general theorems above drop them.
set_option linter.unusedVariables false in
/-- **Existence and conditional uniqueness of continuous-time mirror descent.** A continuous
cost on nonnegative time and a twice differentiable, strongly convex regularizer on a compact
convex set, with continuous inverse Hessian, admit an absolutely continuous trajectory from
each initial point, satisfying `∇²Φ(x(t)) ẋ(t) ∈ -c(t) - N_K(x(t))` almost everywhere.
If the Hessian is Lipschitz on the set and the cost is locally Lipschitz on nonnegative time,
the trajectory is unique there.

The regularizer is represented by an ambient extension: both Fréchet derivatives exist at
every point of `K`, including its boundary. Strong convexity is expressed by the equivalent
Bregman lower bound with positive modulus `α`. The inverse is explicitly two-sided; no
totalized inverse is used. Absolute continuity means absolute continuity on every bounded
time interval. Membership of `x₀` supplies nonemptiness, and uniqueness compares only
nonnegative times.

Sources: S. Bubeck, M. B. Cohen, Y. T. Lee, J. R. Lee and A. Mądry,
*k-Server via Multiscale Entropic Regularization*, STOC (2018), arXiv:1711.01085;
S. Bubeck, M. B. Cohen, J. R. Lee and Y. T. Lee,
*Metrical Task Systems on Trees via Mirror Descent and Unfair Gluing*, SODA (2019),
SIAM Journal on Computing 50(3) (2021), arXiv:1807.04404. -/
@[nolint unusedArguments]
public theorem continuous_time_mirror_descent_exists_unique
    (N : ℕ) (K : Set (EuclideanSpace ℝ (Fin N)))
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    (α : ℝ) (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K,
      α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    (Hinv : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hinverse : ∀ x ∈ K,
      (hessian Φ x).comp (Hinv x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) ∧
      (Hinv x).comp (hessian Φ x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
    (hHinv : ContinuousOn Hinv K)
    (c : ℝ → EuclideanSpace ℝ (Fin N)) (hc : ContinuousOn c (Set.Ici 0))
    (x₀ : EuclideanSpace ℝ (Fin N)) (hx₀ : x₀ ∈ K) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin N),
      IsContinuousTimeMirrorDescent K Φ c x x₀ ∧
        ((∃ L : ℝ≥0, LipschitzOnWith L (hessian Φ) K) →
          LocallyLipschitzOn (Set.Ici 0) c →
          ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
            IsContinuousTimeMirrorDescent K Φ c y x₀ → Set.EqOn y x (Set.Ici 0)) :=
  (exists_isContinuousTimeMirrorDescent hKcompact hKconvex hΦ hα hstrong hc hx₀).imp fun _ hx =>
    ⟨hx, fun ⟨_, hL⟩ _ _ hy => hy.eqOn hKcompact hKconvex hΦ hα hstrong hL hc hx⟩

end MathlibExt.Analysis.Convex.MirrorDescent
