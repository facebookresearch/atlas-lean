/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import MathlibExt.Analysis.Convex.Subdifferential
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.Sequences
import MathlibExt.Analysis.Convex.FirstOrderCondition

/-!
# Differentiability and singleton subdifferentials

Let `f` be a function with values in `(-∞, +∞]` on a finite-dimensional real inner product space,
finite somewhere and with closed convex epigraph. Then `f` is Fréchet differentiable at a point if
and only if its subdifferential there has exactly one element, which is then the gradient
(`differentiableAt_iff_existsUnique_mem_convexSubdifferential`).

## Implementation notes

* The function takes values in `EReal` and avoids `⊥`. Differentiability at `x` is stated as two
  conditions: `f y ≠ ⊤` for every `y` near `x`, and the real-valued function
  `fun y => (f y).toReal` has a Fréchet derivative at `x`. The second alone is not enough, as
  `EReal.toReal` sends `⊤` to `0`.
* `convexSubdifferential` is a set of continuous linear functionals. `InnerProductSpace.toDual`
  identifies them with vectors.

## References

* [D. Drusvyatskiy, *Convex Analysis and Nonsmooth Optimization*
  (§3.6, Exercise 3.51, p. 74)][drusvyatskiy2020convex]
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 25.1.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace MetaMathlibExt

/-- **Differentiability and singleton subdifferentials.** Let $E$ be a finite-dimensional real
inner product space, and let $f : E \to \mathbb{R} \cup \{+\infty\}$ be finite somewhere, with
closed convex epigraph $\{(y, t) \in E \times \mathbb{R} : f(y) \le t\}$. For $x \in E$, let
$\partial f(x)$ be the convex subdifferential of $f$ at $x$, where a vector $v \in E$ stands for
the linear functional $h \mapsto \langle v, h \rangle$: thus $v \in \partial f(x)$ means that
$f(x)$ is finite and $f(x) + \langle v, y - x \rangle \le f(y)$ for every $y \in E$, and
$\partial f(x)$ is empty when $f(x) = +\infty$. Then $f$ is Fréchet differentiable at $x$ if and
only if $\partial f(x)$ has exactly one element. In that case

$$
\partial f(x) = \{\nabla f(x)\}.
$$

Here $f$ is differentiable at $x$ when it is finite on a neighborhood of $x$ and, as a real-valued
function there, has a Fréchet derivative at $x$. The gradient $\nabla f(x)$ is the vector that
represents the derivative: $Df(x)h = \langle \nabla f(x), h \rangle$ for every $h \in E$.

The hypothesis that $f$ is finite somewhere belongs to the usual statement, for proper functions,
but the proof does not use it: if $f$ is $+\infty$ everywhere, then $f$ is differentiable at no
point and every $\partial f(x)$ is empty.

Source: [D. Drusvyatskiy, *Convex Analysis and Nonsmooth Optimization*
(§3.6, Exercise 3.51, p. 74)][drusvyatskiy2020convex]. -/
theorem differentiableAt_iff_existsUnique_mem_convexSubdifferential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hbot : ∀ y, f y ≠ ⊥) (_hfin : ∃ y, f y ≠ ⊤)
    (hclosed : IsClosed {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hconvex : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (x : E) :
    (((∀ᶠ y in 𝓝 x, f y ≠ ⊤) ∧ DifferentiableAt ℝ (fun y => (f y).toReal) x) ↔
      ∃! v : E, InnerProductSpace.toDual ℝ E v ∈ convexSubdifferential f x) ∧
    ∀ v : E, (∀ᶠ y in 𝓝 x, f y ≠ ⊤) →
      HasFDerivAt (fun y => (f y).toReal) (InnerProductSpace.toDual ℝ E v) x →
      {w : E | InnerProductSpace.toDual ℝ E w ∈ convexSubdifferential f x} = {v} := by
  set g : E → ℝ := fun y => (f y).toReal
  -- The epigraph of `f` is the epigraph of the real-valued function `g` on the finite domain.
  have hcoe {y : E} (hy : f y ≠ ⊤) : (g y : EReal) = f y := EReal.coe_toReal hy (hbot y)
  have hepi (y : E) (t : ℝ) : f y ≤ (t : EReal) ↔ f y ≠ ⊤ ∧ g y ≤ t := by
    refine ⟨fun h => ⟨ne_top_of_le_ne_top (EReal.coe_ne_top t) h,
      EReal.toReal_le_toReal h (hbot y) (EReal.coe_ne_top t)⟩, fun h => ?_⟩
    rw [← hcoe h.1]
    exact EReal.coe_le_coe_iff.2 h.2
  have hself {y : E} (hy : f y ≠ ⊤) : f y ≤ (g y : EReal) := (hcoe hy).ge
  -- Subgradients at a point of the finite domain, in terms of `g`.
  have hsub (hx : f x ≠ ⊤) (w : E) : InnerProductSpace.toDual ℝ E w ∈ convexSubdifferential f x ↔
      ∀ y, f y ≠ ⊤ → g x + ⟪w, y - x⟫_ℝ ≤ g y := by
    rw [mem_convexSubdifferential_iff]
    refine ⟨fun h y hy => ?_, fun h => ⟨hbot x, hx, fun y => ?_⟩⟩
    · have h' := h.2.2 y
      rwa [← hcoe hx, ← hcoe hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at h'
    · by_cases hy : f y = ⊤
      · exact hy ▸ le_top
      · rw [← hcoe hx, ← hcoe hy, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact h y hy
  -- If `v` represents the derivative at `x`, then `v` is the only subgradient at `x`.
  have hderiv (v : E) (hnear : ∀ᶠ y in 𝓝 x, f y ≠ ⊤)
      (hv : HasFDerivAt g (InnerProductSpace.toDual ℝ E v) x) (w : E) :
      InnerProductSpace.toDual ℝ E w ∈ convexSubdifferential f x ↔ w = v := by
    have hx : f x ≠ ⊤ := hnear.self_of_nhds
    rw [hsub hx]
    constructor
    · intro hw
      -- The function `g - ⟪w, ·⟫` has a local minimum at `x`, so its derivative vanishes there.
      have hmin : IsLocalMin (fun y => g y - InnerProductSpace.toDual ℝ E w y) x := by
        filter_upwards [hnear] with y hy
        have h := hw y hy
        rw [inner_sub_right] at h
        simp only [InnerProductSpace.toDual_apply_apply]
        linarith
      have h0 := hmin.hasFDerivAt_eq_zero (hv.sub (InnerProductSpace.toDual ℝ E w).hasFDerivAt)
      exact ((InnerProductSpace.toDual ℝ E).injective (sub_eq_zero.1 h0)).symm
    · rintro rfl y hy
      -- The first-order condition for the convex function `g` on the finite domain.
      have hg : ConvexOn ℝ {y | f y ≠ ⊤} g :=
        convexOn_iff_convex_epigraph.2 (by simpa only [hepi, Set.mem_ofPred_eq] using hconvex)
      exact MathlibExt.Analysis.Convex.FirstOrderCondition.add_fderiv_le_of_convexOn hg hx hy hv
  -- If `v` is the only subgradient at `x`, then `f` is finite near `x` and `v` represents its
  -- derivative at `x`.
  have hunique (v : E)
      (hv : ∀ w, InnerProductSpace.toDual ℝ E w ∈ convexSubdifferential f x ↔ w = v) :
      (∀ᶠ y in 𝓝 x, f y ≠ ⊤) ∧ HasFDerivAt g (InnerProductSpace.toDual ℝ E v) x := by
    have hx : f x ≠ ⊤ := (mem_convexSubdifferential_iff.1 ((hv v).2 rfl)).2.1
    have hlow := (hsub hx v).1 ((hv v).2 rfl)
    -- Near `x`, the graph of `f` lies at most `ε ‖y - x‖` above the supporting affine function.
    have hup (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ y in 𝓝 x, f y ≤ ((g x + ⟪v, y - x⟫_ℝ + ε * ‖y - x‖ : ℝ) : EReal) := by
      by_contra hcon
      -- Otherwise points `y n → x`, taken at that height, lie below the epigraph.
      obtain ⟨y, hyx, hy⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
      -- Separate each of them strictly from the epigraph by a unit normal `N n`.
      have hsep (n : ℕ) : ∃ N ∈ Metric.sphere (0 : E × ℝ) 1, ∀ p : E × ℝ, f p.1 ≤ (p.2 : EReal) →
          ⟪N.1, y n⟫_ℝ + N.2 * (g x + ⟪v, y n - x⟫_ℝ + ε * ‖y n - x‖) <
            ⟪N.1, p.1⟫_ℝ + N.2 * p.2 := by
        obtain ⟨L, u, hL, hLu⟩ := geometric_hahn_banach_point_closed hconvex hclosed
          (x := (y n, g x + ⟪v, y n - x⟫_ℝ + ε * ‖y n - x‖)) (hy n)
        set N : E × ℝ :=
          ((InnerProductSpace.toDual ℝ E).symm (L.comp (.inl ℝ E ℝ)), L (0, 1)) with hN
        have hLN (p : E × ℝ) : L p = ⟪N.1, p.1⟫_ℝ + N.2 * p.2 := by
          have hp : p = (p.1, 0) + p.2 • ((0 : E), (1 : ℝ)) := by simp
          conv_lhs => rw [hp, map_add, map_smul]
          simp [hN, mul_comm]
        have hN0 : 0 < ‖N‖ := by
          rw [norm_pos_iff]
          intro h0
          have h := hL.trans (hLu (x, g x) (hself hx))
          simp [hLN, h0] at h
        refine ⟨‖N‖⁻¹ • N, ?_, fun p hp => ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN0.ne']
        · have h := mul_lt_mul_of_pos_left (hL.trans (hLu p hp)) (inv_pos.2 hN0)
          rw [hLN, hLN] at h
          simpa only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul,
            mul_assoc, ← mul_add] using h
      choose N hN hsep using hsep
      -- The unit sphere is compact, so a subsequence of the normals tends to a unit normal `M`.
      have hcpt : IsCompact (Metric.sphere (0 : E × ℝ) 1) :=
        Metric.isCompact_iff_isClosed_bounded.2 ⟨Metric.isClosed_sphere, Metric.isBounded_sphere⟩
      obtain ⟨M, hM, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hcpt.isBounded hN
      rw [hcpt.isClosed.closure_eq, mem_sphere_zero_iff_norm] at hM
      have hyφ : Tendsto (fun n => y (φ n)) atTop (𝓝 x) := hyx.comp hφ.tendsto_atTop
      have h1 : Tendsto (fun n => (N (φ n)).1) atTop (𝓝 M.1) := (continuous_fst.tendsto M).comp hlim
      have h2 : Tendsto (fun n => (N (φ n)).2) atTop (𝓝 M.2) := (continuous_snd.tendsto M).comp hlim
      -- The limit `M` supports the epigraph at `(x, f x)`.
      have hsupp (p : E × ℝ) (hp : f p.1 ≤ (p.2 : EReal)) :
          ⟪M.1, x⟫_ℝ + M.2 * g x ≤ ⟪M.1, p.1⟫_ℝ + M.2 * p.2 := by
        have hheight : Tendsto (fun n => g x + ⟪v, y (φ n) - x⟫_ℝ + ε * ‖y (φ n) - x‖) atTop
            (𝓝 (g x)) := by
          have hc : Continuous fun z => g x + ⟪v, z - x⟫_ℝ + ε * ‖z - x‖ := by fun_prop
          exact (hc.tendsto' x _ (by simp)).comp hyφ
        exact le_of_tendsto_of_tendsto' ((h1.inner hyφ).add (h2.mul hheight))
          ((h1.inner tendsto_const_nhds).add (h2.mul_const _)) fun n => (hsep (φ n) p hp).le
      have hM0 : 0 ≤ M.2 := by
        have h := hsupp (x, g x + 1) ((hepi x _).2 ⟨hx, (lt_add_one (g x)).le⟩)
        linarith
      have hM1 : M.2 ≤ 1 := (Real.le_norm_self _).trans ((norm_snd_le M).trans hM.le)
      -- So `(1 - M.2) v - M.1` is a subgradient at `x`, hence equal to `v`.
      have hslope : M.1 + M.2 • v = 0 := by
        have hw : (1 - M.2) • v - M.1 = v := by
          refine (hv _).1 ((hsub hx _).2 fun z hz => ?_)
          have h3 := hsupp (z, g z) (hself hz)
          have h4 := mul_le_mul_of_nonneg_left (hlow z hz) (sub_nonneg.2 hM1)
          rw [inner_sub_left, real_inner_smul_left, inner_sub_right M.1]
          linarith
        rwa [sub_smul, one_smul, sub_sub, sub_eq_self, add_comm] at hw
      -- But the errors `N.1 + N.2 v` of the separating slopes are bounded below along the sequence.
      have herr : M.2 * ε ≤ ‖M.1 + M.2 • v‖ := by
        refine le_of_tendsto_of_tendsto' (h2.mul_const ε) (h1.add (h2.smul_const v)).norm
          fun n => ?_
        have h := hsep (φ n) (x, g x) (hself hx)
        have hcs := (neg_le_abs _).trans
          (norm_inner_le_norm (𝕜 := ℝ) ((N (φ n)).1 + (N (φ n)).2 • v) (y (φ n) - x))
        rw [inner_add_left, real_inner_smul_left, inner_sub_right (N (φ n)).1] at hcs
        have hlt : (N (φ n)).2 * ε * ‖y (φ n) - x‖ <
            ‖(N (φ n)).1 + (N (φ n)).2 • v‖ * ‖y (φ n) - x‖ := by
          linarith
        exact (lt_of_mul_lt_mul_right hlt (norm_nonneg _)).le
      rw [hslope, norm_zero] at herr
      have hM2 : M.2 = 0 := le_antisymm (nonpos_of_mul_nonpos_left herr hε) hM0
      rw [hM2, zero_smul, add_zero] at hslope
      have hM' : M = 0 := Prod.ext hslope hM2
      simp [hM'] at hM
    have hnear : ∀ᶠ y in 𝓝 x, f y ≠ ⊤ := (hup 1 one_pos).mono fun y hy => ((hepi y _).1 hy).1
    refine ⟨hnear, hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)⟩
    filter_upwards [hup ε hε] with y hy
    obtain ⟨hy, hyε⟩ := (hepi y _).1 hy
    have h := hlow y hy
    have h0 := mul_nonneg hε.le (norm_nonneg (y - x))
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine ⟨⟨?_, ?_⟩, fun v hnear hv => Set.ext fun w => hderiv v hnear hv w⟩
  · rintro ⟨hnear, L, hL⟩
    obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective L
    exact ⟨v, (hderiv v hnear hL v).2 rfl, fun w => (hderiv v hnear hL w).1⟩
  · rintro ⟨v, hv, huniq⟩
    obtain ⟨hnear, hd⟩ := hunique v fun w => ⟨huniq w, fun h => h ▸ hv⟩
    exact ⟨hnear, hd.differentiableAt⟩

end MetaMathlibExt
