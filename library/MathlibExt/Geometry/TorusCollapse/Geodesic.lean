/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.MinimizingLimit
public import MathlibExt.Geometry.TorusCollapse.ExtendSolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Smooth geodesics with prescribed endpoints

The momentum equation implies that the velocity is parallel. Hence
one slow instant bounds the speed on the entire closed interval.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V)

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "I" => Set.Icc (0 : ℝ) 1

/-- Parallel transport of a field along a curve on the closed unit interval. -/
@[expose] public def Parallel (X P : ℝ → V) : Prop :=
  ∀ t ∈ I, HasDerivAt P (-G.gamma (X t) (deriv X t) (P t)) t

/-- A smooth curve whose velocity is parallel on the closed unit interval. -/
public structure Geodesic (X : ℝ → V) : Prop where
  smooth : ContDiff ℝ ∞ X
  parallel : G.Parallel X (deriv X)

variable {G} {X P : ℝ → V}

/-- A parallel field along a smooth curve has constant squared length
on the closed unit interval. -/
public theorem Parallel.sq_eq (h : G.Parallel X P) (hx : ContDiff ℝ ∞ X)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : G.sq (X t) (P t) = G.sq (X s) (P s) := by
  have hd (u : ℝ) (hu : u ∈ I) : HasDerivAt (fun r => G.sq (X r) (P r)) 0 u := by
    have ha := (G.smooth.differentiable (by simp) (X u)).hasFDerivAt.comp_hasDerivAt
      u (hx.differentiable (by simp) u).hasDerivAt
    refine (((ha.clm_apply (h u hu)).clm_apply (h u hu))).congr_deriv ?_
    simp only [Function.comp_apply, add_apply, map_neg, neg_apply, G.compatible]
    ring
  have hc : ContinuousOn (fun r => G.sq (X r) (P r)) I :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have he := constant_of_has_deriv_right_zero hc
    (fun u hu => (hd u (Set.mem_Icc_of_Ico hu)).hasDerivWithinAt)
  exact (he t ht).trans (he s hs).symm

private theorem equation (G : SmoothMetric V) (x v a : V)
    (he : fderiv ℝ G.g x v v + G.g x a = G.force x v) :
    a = -G.gamma x v v := by
  have hz : G.g x (a + G.gamma x v v) = 0 := by
    ext u
    have h := congrArg (fun p : V →L[ℝ] ℝ => p u) he
    change fderiv ℝ G.g x v v u + G.g x a u = (1/2 : ℝ) * fderiv ℝ G.g x u v v at h
    rw [G.compatible, G.compatible, G.torsion x u v, G.symm x _ v] at h
    rw [map_add, add_apply, zero_apply]
    linarith only [h]
  apply eq_neg_iff_add_eq_zero.mpr
  by_contra h
  have hp := G.pos x _ h
  rw [hz, zero_apply] at hp
  exact lt_irrefl _ hp

variable [FiniteDimensional ℝ V]

private theorem geodesic_of_evolution {z : ℝ → V × (V →L[ℝ] ℝ)} (hz : ContDiff ℝ ∞ z)
    (hd : ∀ t ∈ I, HasDerivAt z (G.evolution (z t) (z t)) t) :
    G.Geodesic (fun t => (z t).1) := by
  let X := fun t => (z t).1
  let Y := G.rate ∘ z
  have hx : ContDiff ℝ ∞ X := hz.fst
  have hy : ContDiff ℝ ∞ Y := G.smooth_rate.comp hz
  have he (t) (ht : t ∈ I) : deriv X t = Y t :=
    (show HasDerivAt X (Y t) t from (hd t ht).fst).deriv
  refine ⟨hx, fun t ht => ?_⟩
  have hd' := (contDiff_infty_iff_deriv.mp hx).2.differentiable (by simp) t
  have he' : deriv (deriv X) t = deriv Y t :=
    let hu := uniqueDiffOn_Icc zero_lt_one t ht
    (hd'.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans
      (((hy.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.congr
        he (he t ht)).derivWithin hu)
  have ha := (G.smooth.differentiable (by simp) (X t)).hasFDerivAt.comp_hasDerivAt
    t (hx.differentiable (by simp) t).hasDerivAt
  have hb := ha.clm_apply (hy.differentiable (by simp) t).hasDerivAt
  have hc : (fun s => (G.g ∘ X) s (Y s)) = fun s => (z s).2 :=
    funext fun s => (invertible_of_pos (G.pos (X s))).self_apply_inverse _
  rw [hc] at hb
  have h := hb.unique (hd t ht).snd
  change HasDerivAt (deriv X) (-G.gamma (X t) (deriv X t) (deriv X t)) t
  rw [he t ht]
  refine hd'.hasDerivAt.congr_deriv (he'.trans (G.equation _ _ _ ?_))
  rw [he t ht] at h
  exact h

/-- For a uniformly bounded metric in finite dimensions, any two points
are joined by a smooth curve geodesic on the closed unit interval with
squared speed at most the square of the discrete distance there. -/
public theorem exists_geodesic {B : ℝ} (h : G.Bounds B) (x y : V) :
    ∃ X : ℝ → V, G.Geodesic X ∧ X 0 = x ∧ X 1 = y ∧
      ∀ t ∈ I, G.sq (X t) (deriv X t) ≤ G.distance x y ^ 2 := by
  let := FiniteDimensional.completeSpace ℝ V
  obtain ⟨z, hx, hy, hd, s, hs, hslow⟩ := minimizing_limit h x y
  have hf : ContDiff ℝ ∞ (fun w => G.evolution w w) :=
    G.smooth_evolution.comp (contDiff_id.prodMk contDiff_id)
  obtain ⟨w, hw, he, hd'⟩ := extend_solution hf hd
  have hg := geodesic_of_evolution (G := G) hw hd'
  refine ⟨_, hg, by rw [he (Set.left_mem_Icc.mpr zero_le_one), hx],
    by rw [he (Set.right_mem_Icc.mpr zero_le_one), hy], fun t ht => ?_⟩
  have hv : HasDerivAt (fun t => (w t).1) (G.rate (w s)) s := (hd' s hs).fst
  rw [hg.parallel.sq_eq hg.smooth hs ht, hv.deriv, he hs]
  exact hslow

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
