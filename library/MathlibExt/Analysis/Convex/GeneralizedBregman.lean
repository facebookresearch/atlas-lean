/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import MathlibExt.Analysis.Convex.MirrorDescent
public import MathlibExt.Analysis.Convex.Subdifferential
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Generalized Bregman distances

The generalized Bregman distance `generalizedBregmanDistance R u v ξ` of a functional `R` with
extended real values on a real normed space, taken with respect to a subgradient `ξ` of `R` at
`v`, is `R u - R v - ξ (u - v)`. The theorem `generalizedBregmanDistance_properties` collects its
nonnegativity, the formula for the symmetric Bregman distance, the subdifferential at an interior
point of the domain where a proper convex functional is Gâteaux differentiable, and the agreement
with the smooth Bregman divergence `MathlibExt.Analysis.Convex.MirrorDescent.bregman` for a
finite functional.

## References

* [L. M. Bregman, *The relaxation method of finding the common point of convex sets and its
  application to the solution of problems in convex programming*][bregman1967relaxation]
  (not read; unverified).
* [M. Burger and S. Osher, *Convergence rates of convex variational regularization*
  (Section 2)][burger2004convergence] (not read; unverified).
-/

public section

namespace MetaMathlibExt

open Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Generalized Bregman distance.** Let $X$ be a real normed space, let
$\mathcal R : X \to [-\infty, \infty]$ be a functional with extended real values, let
$u, v \in X$, and let $\xi \in \partial \mathcal R(v)$ be a subgradient of $\mathcal R$ at $v$
(`convexSubdifferential`), so that $\mathcal R(v)$ is finite. The generalized Bregman distance
from $v$ to $u$ with respect to $\xi$ is the extended real number
$D_{\mathcal R}^{\xi}(u, v) = \mathcal R(u) - \mathcal R(v) - \langle \xi, u - v \rangle$.

Source: [L. M. Bregman, *The relaxation method of finding the common point of convex sets and its
application to the solution of problems in convex programming*][bregman1967relaxation];
[M. Burger and S. Osher, *Convergence rates of convex variational regularization*
(Section 2)][burger2004convergence] (not read; unverified). -/
noncomputable def generalizedBregmanDistance (R : X → EReal) (u v : X)
    (ξ : convexSubdifferential R v) : EReal :=
  R u - R v - ((ξ : X →L[ℝ] ℝ) (u - v) : EReal)

-- The defining formula of the generalized Bregman distance.
theorem generalizedBregmanDistance_eq (R : X → EReal) (u v : X) (ξ : convexSubdifferential R v) :
    generalizedBregmanDistance R u v ξ = R u - R v - ((ξ : X →L[ℝ] ℝ) (u - v) : EReal) := by
  rw [generalizedBregmanDistance]

-- A subgradient at `v` gives a nonnegative distance from `v`, which is `⊤` off the domain.
private theorem nonneg_of_mem {R : X → EReal} {u v : X} (ξ : convexSubdifferential R v) :
    0 ≤ generalizedBregmanDistance R u v ξ ∧
      (R u = ⊤ → generalizedBregmanDistance R u v ξ = ⊤) := by
  obtain ⟨hbot, htop, hle⟩ := mem_convexSubdifferential_iff.mp ξ.2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, R v = a := ⟨_, (EReal.coe_toReal htop hbot).symm⟩
  have key := hle u
  rw [ha] at key
  refine ⟨?_, fun hu => ?_⟩
  · by_cases hu : R u = ⊤
    · rw [generalizedBregmanDistance, hu, ha, EReal.top_sub_coe, EReal.top_sub_coe]
      exact le_top
    · have hub : R u ≠ ⊥ := by
        intro h
        rw [h, ← EReal.coe_add] at key
        exact absurd key (not_le.mpr (EReal.bot_lt_coe _))
      obtain ⟨b, hb⟩ : ∃ b : ℝ, R u = b := ⟨_, (EReal.coe_toReal hu hub).symm⟩
      rw [hb, ← EReal.coe_add, EReal.coe_le_coe_iff] at key
      rw [generalizedBregmanDistance, hb, ha, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_nonneg]
      linarith
  · rw [generalizedBregmanDistance, hu, ha, EReal.top_sub_coe, EReal.top_sub_coe]

-- Two subgradients give the symmetric distance `⟨ξu - ξv, u - v⟩`, which is nonnegative.
private theorem symm_of_mem {R : X → EReal} {u v : X} (ξu : convexSubdifferential R u)
    (ξv : convexSubdifferential R v) :
    generalizedBregmanDistance R u v ξv + generalizedBregmanDistance R v u ξu =
        ((((ξu : X →L[ℝ] ℝ) - ξv) (u - v) : ℝ) : EReal) ∧
      0 ≤ ((ξu : X →L[ℝ] ℝ) - ξv) (u - v) := by
  obtain ⟨hub, hut, hule⟩ := mem_convexSubdifferential_iff.mp ξu.2
  obtain ⟨hvb, hvt, hvle⟩ := mem_convexSubdifferential_iff.mp ξv.2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, R v = a := ⟨_, (EReal.coe_toReal hvt hvb).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, R u = b := ⟨_, (EReal.coe_toReal hut hub).symm⟩
  have h1 := hvle u
  have h2 := hule v
  rw [ha, hb, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  rw [ha, hb, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  have hvu : v - u = -(u - v) := (neg_sub u v).symm
  rw [hvu, map_neg] at h2
  refine ⟨?_, ?_⟩
  · rw [generalizedBregmanDistance, generalizedBregmanDistance, ha, hb, hvu, map_neg,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add,
      sub_apply]
    congr 1
    ring
  · rw [sub_apply]
    linarith

-- At an interior point of the domain where the line derivatives are given by `L`, a subgradient
-- is `L`, and `L` is a subgradient by convexity along segments.
private theorem subdiff_eq_singleton {R : X → EReal} {v : X} {L : X →L[ℝ] ℝ}
    (hbot : ∀ x, R x ≠ ⊥) (hconv : ConvexOn ℝ {x | R x ≠ ⊤} fun x => (R x).toReal)
    (hv : v ∈ interior {x | R x ≠ ⊤})
    (hL : ∀ h : X, HasLineDerivAt ℝ (fun x => (R x).toReal) (L h) v h) :
    convexSubdifferential R v = {L} := by
  have hvdom : R v ≠ ⊤ := interior_subset hv
  ext ξ
  rw [Set.mem_singleton_iff, mem_convexSubdifferential_iff]
  constructor
  · rintro ⟨-, -, hle⟩
    ext h
    have hlim : Tendsto (fun t : ℝ => v + t • h) (𝓝 0) (𝓝 v) := by
      have hc : Continuous fun t : ℝ => v + t • h := by fun_prop
      simpa only [zero_smul, add_zero] using hc.tendsto 0
    have hineq : ∀ᶠ t : ℝ in 𝓝 0, (R v).toReal + t * ξ h ≤ (R (v + t • h)).toReal := by
      filter_upwards [hlim (mem_interior_iff_mem_nhds.mp hv)] with t ht
      have key := hle (v + t • h)
      rw [add_sub_cancel_left, map_smul, smul_eq_mul, ← EReal.coe_toReal hvdom (hbot v),
        ← EReal.coe_toReal ht (hbot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at key
      exact key
    have hd : HasDerivAt (fun t : ℝ => (R (v + t • h)).toReal) (L h) 0 := hL h
    have hr := hd.tendsto_slope_zero_right
    have hl := hd.tendsto_slope_zero_left
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hr hl
    have h1 : ξ h ≤ L h := by
      refine ge_of_tendsto hr ?_
      filter_upwards [nhdsWithin_le_nhds hineq, self_mem_nhdsWithin] with t ht htpos
      rw [le_inv_mul_iff₀ htpos]
      linarith
    have h2 : L h ≤ ξ h := by
      refine le_of_tendsto hl ?_
      filter_upwards [nhdsWithin_le_nhds hineq, self_mem_nhdsWithin] with t ht htneg
      have hti : t⁻¹ ≤ 0 := inv_nonpos.mpr (le_of_lt htneg)
      have hsub : t * ξ h ≤ (R (v + t • h)).toReal - (R v).toReal := by linarith
      calc t⁻¹ * ((R (v + t • h)).toReal - (R v).toReal) ≤ t⁻¹ * (t * ξ h) :=
            mul_le_mul_of_nonpos_left hsub hti
        _ = ξ h := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_lt htneg), one_mul]
    exact le_antisymm h1 h2
  · intro hξ
    rw [hξ]
    refine ⟨hbot v, hvdom, fun y => ?_⟩
    by_cases hy : R y = ⊤
    · rw [hy]
      exact le_top
    · have hseg : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          (R (v + t • (y - v))).toReal - (R v).toReal ≤ t * ((R y).toReal - (R v).toReal) := by
        intro t ht
        have hc := hconv.2 (show v ∈ {x | R x ≠ ⊤} from hvdom) (show y ∈ {x | R x ≠ ⊤} from hy)
          (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le (show (1 - t) + t = 1 by ring)
        have heq : (1 - t) • v + t • y = v + t • (y - v) := by
          rw [smul_sub, sub_smul, one_smul]
          abel
        rw [heq, smul_eq_mul, smul_eq_mul] at hc
        linarith
      have hd : HasDerivAt (fun t : ℝ => (R (v + t • (y - v))).toReal) (L (y - v)) 0 :=
        hL (y - v)
      have hr := hd.tendsto_slope_zero_right
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hr
      have hle : L (y - v) ≤ (R y).toReal - (R v).toReal := by
        refine le_of_tendsto hr ?_
        filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        rw [inv_mul_le_iff₀ ht.1]
        exact hseg t ht
      rw [← EReal.coe_toReal hvdom (hbot v), ← EReal.coe_toReal hy (hbot y), ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith

-- For a finite functional the distance is the smooth Bregman divergence at base point `v`.
private theorem eq_bregman {R : X → EReal} {v : X} {L : X →L[ℝ] ℝ} {ω' : X → X →L[ℝ] ℝ}
    (hL : L ∈ convexSubdifferential R v) (hfin : ∀ x, R x ≠ ⊥ ∧ R x ≠ ⊤) (hω : ω' v = L)
    (u : X) :
    generalizedBregmanDistance R u v ⟨L, hL⟩ =
      ((MathlibExt.Analysis.Convex.MirrorDescent.bregman (fun x => (R x).toReal) ω' v u : ℝ) :
        EReal) := by
  rw [generalizedBregmanDistance, MathlibExt.Analysis.Convex.MirrorDescent.bregman, hω,
    EReal.coe_sub, EReal.coe_sub, EReal.coe_toReal (hfin u).2 (hfin u).1,
    EReal.coe_toReal (hfin v).2 (hfin v).1]

/-- **Generalized Bregman distances.** Let $X$ be a real normed space, let
$\mathcal R : X \to [-\infty, \infty]$ be a functional with extended real values, and write
$D_{\mathcal R}^{\xi}(u, v) = \mathcal R(u) - \mathcal R(v) - \langle \xi, u - v \rangle$ for
$u, v \in X$ and a subgradient $\xi$ of $\mathcal R$ at $v$, that is, a continuous linear
functional on $X$ such that $\mathcal R(v)$ is finite and
$\mathcal R(y) \ge \mathcal R(v) + \langle \xi, y - v \rangle$ for every $y \in X$. Then:
(i) $D_{\mathcal R}^{\xi}(u, v) \ge 0$, and $D_{\mathcal R}^{\xi}(u, v) = +\infty$ when
$\mathcal R(u) = +\infty$;
(ii) if $\xi_u$ and $\xi_v$ are subgradients of $\mathcal R$ at $u$ and at $v$, then
$D_{\mathcal R}^{\xi_v}(u, v) + D_{\mathcal R}^{\xi_u}(v, u) = \langle \xi_u - \xi_v, u - v \rangle
\ge 0$;
(iii) let $\mathcal R$ be proper and convex: it never takes the value $-\infty$, and it is convex
on its effective domain $\operatorname{dom} \mathcal R = \{x \in X : \mathcal R(x) < +\infty\}$,
which is convex; if $v$ is an interior point of $\operatorname{dom} \mathcal R$ and $\mathcal R$
is Gâteaux differentiable at $v$ with derivative $L$, a continuous linear functional on $X$ with
$\frac{d}{dt} \mathcal R(v + t h) \big|_{t = 0} = L h$ for every $h \in X$, then the
subdifferential of $\mathcal R$ at $v$ is $\{L\}$;
(iv) if $\mathcal R$ is finite on all of $X$, $L$ is a subgradient of $\mathcal R$ at $v$, and
$\omega'$ assigns to each point of $X$ a continuous linear functional on $X$ with
$\omega'(v) = L$, then for every $u \in X$, $D_{\mathcal R}^{L}(u, v)$ equals the smooth Bregman
divergence
$\mathcal R(u) - \mathcal R(v) - \omega'(v)(u - v)$ of $\mathcal R$ with derivative selection
$\omega'$ at base point $v$.

Source: [M. Burger and S. Osher, *Convergence rates of convex variational regularization*
(Section 2)][burger2004convergence] (not read; unverified). -/
theorem generalizedBregmanDistance_properties (R : X → EReal) :
    (∀ (u v : X) (ξ : convexSubdifferential R v),
      0 ≤ generalizedBregmanDistance R u v ξ ∧
        (R u = ⊤ → generalizedBregmanDistance R u v ξ = ⊤)) ∧
    (∀ (u v : X) (ξu : convexSubdifferential R u) (ξv : convexSubdifferential R v),
      generalizedBregmanDistance R u v ξv + generalizedBregmanDistance R v u ξu =
          ((((ξu : X →L[ℝ] ℝ) - ξv) (u - v) : ℝ) : EReal) ∧
        0 ≤ ((ξu : X →L[ℝ] ℝ) - ξv) (u - v)) ∧
    (∀ (v : X) (L : X →L[ℝ] ℝ), (∀ x, R x ≠ ⊥) →
      ConvexOn ℝ {x | R x ≠ ⊤} (fun x => (R x).toReal) →
      v ∈ interior {x | R x ≠ ⊤} →
      (∀ h : X, HasLineDerivAt ℝ (fun x => (R x).toReal) (L h) v h) →
      convexSubdifferential R v = {L}) ∧
    (∀ (v : X) (L : X →L[ℝ] ℝ) (hL : L ∈ convexSubdifferential R v) (ω' : X → X →L[ℝ] ℝ),
      (∀ x, R x ≠ ⊥ ∧ R x ≠ ⊤) → ω' v = L →
      ∀ u : X, generalizedBregmanDistance R u v ⟨L, hL⟩ =
        ((MathlibExt.Analysis.Convex.MirrorDescent.bregman (fun x => (R x).toReal) ω' v u :
          ℝ) : EReal)) :=
  ⟨fun _ _ ξ => nonneg_of_mem ξ, fun _ _ ξu ξv => symm_of_mem ξu ξv,
    fun _ _ hb hc hv hL => subdiff_eq_singleton hb hc hv hL,
    fun _ _ hL _ hf hω u => eq_bregman hL hf hω u⟩

end MetaMathlibExt
