/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.LiouvilleHamiltonianFlow

/-! # Tests for Liouville's theorem in canonical coordinates -/

open Set MeasureTheory
open MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold
open WantedExt.Physics WantedExt.Physics.LiouvilleHamiltonianFlow

-- For H(p,q,t) = tp + q, Hamilton's equations give (p',q') = (-1,t).
private lemma affine_field (t : ℝ) (x : E 1) :
    hamiltonianVectorField (fun z : E 1 × ℝ => z.2 * z.1 0 + z.1 1) t x =
      t • EuclideanSpace.single 1 (1 : ℝ) - EuclideanSpace.single 0 (1 : ℝ) := by
  let L : E 1 →L[ℝ] ℝ := t • EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  have hD : fderiv ℝ (fun y : E 1 => t * y 0 + y 1) x = L := L.fderiv
  simp [hamiltonianVectorField, coordinateDerivative, hD, L, idxP, idxQ, EuclideanSpace.proj,
    PiLp.proj_apply, EuclideanSpace.single]

-- The totalized spatial derivative gives the zero vector at a nonsmooth point.
example {n : ℕ} {H : E n × ℝ → ℝ} {x : E n} {t : ℝ}
    (h : ¬DifferentiableAt ℝ (fun y => H (y, t)) x) : hamiltonianVectorField H t x = 0 := by
  simp [hamiltonianVectorField, coordinateDerivative, fderiv_zero_of_not_differentiableAt h]

-- At time t the source is the open ball of radius t, not the ball at the initial time.
example {n : ℕ} : flowDomain (fun t => OpenPartialHomeomorph.ofSet
      (Metric.ball (0 : E n) t) Metric.isOpen_ball) (Ioo (-1) 2) =
    {z : E n × ℝ | -1 < z.2 ∧ z.2 < 2 ∧ ‖z.1‖ < z.2} := by
  ext z
  simp [flowDomain, and_assoc]

-- Both mixed partials of pq are nonzero, but they cancel in the divergence.
example (x : E 1) (t : ℝ) :
    LinearMap.trace ℝ (E 1) (fderiv ℝ
      (hamiltonianVectorField (fun z : E 1 × ℝ => z.1 0 * z.1 1) t) x).toLinearMap = 0 := by
  have h := (liouville_hamiltonian_flow univ univ isOpen_univ
    ⟨isOpen_univ, ordConnected_univ, univ_nonempty⟩ (fun z : E 1 × ℝ => z.1 0 * z.1 1)
    (by fun_prop)).1 t (mem_univ _) x (mem_univ _)
  exact h.1.trans h.2

-- Integrate the time-dependent field above. Its flow translates by (-t,t²/2),
-- so the volume conclusion applies to every measurable D, including unbounded sets.
example (D : Set (E 1)) (hD : MeasurableSet D) (t : ℝ) :
    volume ((fun x : E 1 => x + ((t ^ 2 / 2) • EuclideanSpace.single 1 (1 : ℝ) -
      t • EuclideanSpace.single 0 (1 : ℝ))) '' D) = volume D := by
  let v (r : ℝ) : E 1 := (r ^ 2 / 2) • EuclideanSpace.single 1 (1 : ℝ) -
    r • EuclideanSpace.single 0 (1 : ℝ)
  let Φ (r : ℝ) := (Homeomorph.addRight (v r)).toOpenPartialHomeomorph
  have hsrc (r) : (Φ r).source = univ := rfl
  have hdom : flowDomain Φ univ = univ := by ext; simp [flowDomain, hsrc]
  apply ((liouville_hamiltonian_flow univ univ isOpen_univ
    ⟨isOpen_univ, ordConnected_univ, univ_nonempty⟩ (fun z : E 1 × ℝ => z.2 * z.1 0 + z.1 1)
    (by fun_prop)).2 0 trivial Φ ?_ ?_ ?_ ?_ ?_ ?_).2.1 t trivial D hD (by simp [hsrc])
  · rw [hdom]; exact isOpen_univ
  · simp [hsrc]
  · refine ⟨subset_univ _, fun x _ => ?_⟩
    change x + v 0 = x
    simp [v]
  · simp [hsrc, ordConnected_univ]
  · change ContDiffOn ℝ 1 (fun z : E 1 × ℝ => z.1 + v z.2) _
    dsimp [v]
    fun_prop
  · intro x _ r _
    rw [affine_field]
    apply HasDerivAt.hasDerivWithinAt
    have hd : HasDerivAt (fun u : ℝ => u ^ 2 / 2) r r := by
      simpa using ((hasDerivAt_pow 2 r).div_const 2)
    change HasDerivAt (fun u => x + v u) _ r
    simpa only [v, one_smul, Pi.sub_apply, id_eq] using (((hd.smul_const
      (EuclideanSpace.single 1 (1 : ℝ))).sub
      ((hasDerivAt_id r).smul_const (EuclideanSpace.single 0 (1 : ℝ)))).const_add x)
