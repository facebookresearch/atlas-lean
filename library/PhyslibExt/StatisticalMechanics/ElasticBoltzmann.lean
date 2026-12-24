/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Elastic Boltzmann collision operator

Binary collisions in three velocity dimensions, in the outgoing direction parametrisation.

## i. Overview

At fixed centre velocity and relative speed, a collision exchanges the incoming and outgoing
unit directions. In polar coordinates for relative velocity these directions carry the same
surface measure. This proves microreversibility without differentiating a map at zero speed.

## ii. Key results

* `post_add`, `post_energy`, `post_speed` and `post_exchange` describe the outgoing pair.
* `reverseCollision_involutive`, `rate_reverseCollision` and `measurePreserving_reverseCollision`
  describe the change of variables interchanging the incoming and outgoing pairs.
* `collisionOperator` gives the homogeneous gain-minus-loss integral.

## iii. Table of contents

* A. Elastic collision geometry
* B. Invariance of the collision measure
* C. Kernel, collision operator and cutoff

## iv. References

ATLAS roadmap, *Elastic Boltzmann collision operator*, Definition, Properties of the collision
map and Standing cutoff assumption. The proofs below are derived here.
-/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped RealInnerProductSpace NNReal

namespace Boltzmann

/-! ## A. Elastic collision geometry -/

/-- Three-dimensional velocity space with its Euclidean metric and Lebesgue measure. -/
abbrev Velocity := EuclideanSpace ℝ (Fin 3)

/-- Unit relative-velocity directions. -/
abbrev Direction := Metric.sphere (0 : Velocity) 1

/-- The two velocities with centre `c` and relative velocity `u`. -/
def pair (c u : Velocity) : Velocity × Velocity :=
  (c + (1 / 2 : ℝ) • u, c - (1 / 2 : ℝ) • u)

/-- The outgoing pair for incident velocities `v,w` and outgoing direction `σ`. -/
def post (v w : Velocity) (σ : Direction) : Velocity × Velocity :=
  pair ((1 / 2 : ℝ) • (v + w)) (‖v - w‖ • (σ : Velocity))

variable (v w : Velocity) (σ : Direction)

/-- Momentum is conserved for equal masses. -/
lemma post_add : (post v w σ).1 + (post v w σ).2 = v + w := by
  unfold post pair
  dsimp
  module

/-- The outgoing relative velocity points along `σ` and has the incident speed. -/
lemma post_sub : (post v w σ).1 - (post v w σ).2 = ‖v - w‖ • (σ : Velocity) := by
  unfold post pair
  dsimp
  module

/-- Elastic collisions conserve relative speed, including at equal velocities. -/
lemma post_speed : ‖(post v w σ).1 - (post v w σ).2‖ = ‖v - w‖ := by
  simp [post_sub, norm_smul]

/-- Elastic collisions conserve the sum of squared speeds. -/
lemma post_energy : ‖(post v w σ).1‖ ^ 2 + ‖(post v w σ).2‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ (post v w σ).1 (post v w σ).2
  rw [post_add, post_speed] at h
  linarith only [h, parallelogram_law_with_norm ℝ v w]

/-- Exchanging the incident particles and negating the direction exchanges the outgoing pair. -/
lemma post_exchange : post w v (-σ) = (post v w σ).swap := by
  unfold post
  rw [norm_sub_rev w v, add_comm w v]
  simp [pair, sub_eq_add_neg]

/-- Unit vector along `u`; at zero speed keep the supplied direction `σ`. -/
def direction (u : Velocity) (σ : Direction) : Direction :=
  ⟨if u = 0 then (σ : Velocity) else ‖u‖⁻¹ • u, by
    rw [mem_sphere_zero_iff_norm]
    split
    · exact norm_eq_of_mem_sphere σ
    · next h => simp [norm_smul, h]⟩

private lemma direction_smul (r : ℝ) (hr : 0 < r) (k : Direction) :
    direction (r • (k : Velocity)) σ = k := by
  have hn : ‖r • (k : Velocity)‖ = r := by simp [norm_smul, abs_of_pos hr]
  have hne := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
  exact Subtype.ext (by simp [direction, hne, hn, inv_smul_smul₀ hr.ne'])

/-- Replace the velocities by the outgoing pair and the outgoing direction by the incoming
one. Equal incident velocities give a fixed point. -/
def reverseCollision (x : (Velocity × Velocity) × Direction) :
    (Velocity × Velocity) × Direction :=
  (post x.1.1 x.1.2 x.2, direction (x.1.1 - x.1.2) x.2)

/-- Pre/post exchange is an involution, extended by the identity on the diagonal. -/
lemma reverseCollision_involutive : Function.Involutive reverseCollision := by
  rintro ⟨⟨v, w⟩, σ⟩
  by_cases h : v = w
  · subst w
    have hp : post v v σ = (v, v) := by
      simp only [post, pair, sub_self, norm_zero, zero_smul, smul_zero, add_zero, sub_zero]
      apply Prod.ext <;> dsimp <;> module
    simp [reverseCollision, hp, direction]
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hu : ‖v - w‖ • (direction (v - w) σ : Velocity) = v - w := by
    simp [direction, sub_ne_zero.mpr h, smul_inv_smul₀ hr.ne']
  apply Prod.ext
  · change post (post v w σ).1 (post v w σ).2 (direction (v - w) σ) = (v, w)
    rw [post, post_add, post_speed, hu]
    apply Prod.ext <;> simp only [pair] <;> module
  · change direction ((post v w σ).1 - (post v w σ).2) (direction (v - w) σ) = σ
    rw [post_sub, direction_smul _ _ hr]

/-! ## B. Invariance of the collision measure -/

/-- Unnormalised surface measure on the unit sphere, induced by Lebesgue measure. -/
abbrev surface : Measure Direction := (volume : Measure Velocity).toSphere

/-- Lebesgue measure on the two velocities times surface measure on the outgoing direction. -/
abbrev collisionMeasure :=
  ((volume : Measure Velocity).prod (volume : Measure Velocity)).prod surface

private lemma measurable_reverseCollision : Measurable reverseCollision := by
  unfold reverseCollision post pair direction
  refine Measurable.prodMk (by fun_prop) (Measurable.subtype_mk ?_)
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) (by fun_prop)
    (by fun_prop)

private lemma measurePreserving_pair :
    MeasurePreserving (fun x : Velocity × Velocity => pair x.1 x.2)
      (volume.prod volume) (volume.prod volume) := by
  have shift : MeasurePreserving (fun x : Velocity × Velocity => (x.1, x.2 - (1 / 2 : ℝ) • x.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun u c => c - (1 / 2 : ℝ) • u)
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun u => (measurePreserving_sub_right volume ((1 / 2 : ℝ) • u)).map_eq)
  convert (measurePreserving_add_prod volume volume).comp
    (shift.comp measurePreserving_swap) using 1
  funext x
  apply Prod.ext <;> simp only [pair, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  module

private abbrev Radius := Ioi (0 : ℝ)

private abbrev radial := Measure.volumeIoiPow (Module.finrank ℝ Velocity - 1)

private lemma measurePreserving_radial :
    MeasurePreserving (fun p : Radius × Direction => (p.1 : ℝ) • (p.2 : Velocity))
      (radial.prod surface) volume := by
  have h := (volume : Measure Velocity).measurePreserving_homeomorphUnitSphereProd.symm
    (homeomorphUnitSphereProd Velocity).toMeasurableEquiv
  have hc := measurePreserving_subtype_coe (μa := (volume : Measure Velocity))
    (measurableSet_singleton (0 : Velocity)).compl
  rw [restrict_compl_singleton] at hc
  exact hc.comp (h.comp measurePreserving_swap)

/-- Polar coordinates for the relative velocity, keeping the centre velocity fixed. -/
private def sample (x : Velocity × Radius × Direction × Direction) :
    (Velocity × Velocity) × Direction :=
  (pair x.1 ((x.2.1 : ℝ) • (x.2.2.1 : Velocity)), x.2.2.2)

private lemma measurePreserving_sample :
    MeasurePreserving sample (volume.prod (radial.prod (surface.prod surface)))
      collisionMeasure := by
  have h := (measurePreserving_radial.prod (MeasurePreserving.id surface)).comp
    ((measurePreserving_prodAssoc radial surface surface).symm MeasurableEquiv.prodAssoc)
  exact (measurePreserving_pair.prod (MeasurePreserving.id surface)).comp
    (((measurePreserving_prodAssoc volume volume surface).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id volume).prod h))

/-- The pre/post exchange preserves the product of both velocity measures and surface measure. -/
theorem measurePreserving_reverseCollision :
    MeasurePreserving reverseCollision collisionMeasure collisionMeasure := by
  refine measurePreserving_sample.of_semiconj ((MeasurePreserving.id volume).prod
    ((MeasurePreserving.id radial).prod measurePreserving_swap)) ?_ measurable_reverseCollision
  rintro ⟨c, r, k, σ⟩
  let u := (r : ℝ) • (k : Velocity)
  have hd : (pair c u).1 - (pair c u).2 = u := by simp only [pair]; module
  have hc : (1 / 2 : ℝ) • ((pair c u).1 + (pair c u).2) = c := by simp only [pair]; module
  have hn : ‖u‖ = r := by simp [u, norm_smul, abs_of_pos r.2]
  change (pair c ((r : ℝ) • (σ : Velocity)), k) =
    (post (pair c u).1 (pair c u).2 σ, direction ((pair c u).1 - (pair c u).2) σ)
  rw [post, hd, hc, hn, direction_smul σ _ r.2]

/-! ## C. Kernel, collision operator and cutoff -/

/-- A nonnegative measurable kernel depending only on relative speed and scattering cosine. -/
structure Kernel where
  /-- Value at a strictly positive speed and a cosine in the closed unit interval. -/
  value : Ioi (0 : ℝ) × Icc (-1 : ℝ) 1 → ℝ≥0
  /-- Joint measurability in speed and cosine. -/
  measurable_value : Measurable value

/-- Scattering cosine, the dot product of two unit directions. -/
def cosine (σ k : Direction) : Icc (-1 : ℝ) 1 :=
  ⟨⟪(σ : Velocity), (k : Velocity)⟫, real_inner_mem_Icc_of_norm_eq_one
    (norm_eq_of_mem_sphere σ) (norm_eq_of_mem_sphere k)⟩

variable (B : Kernel)

/-- Collision rate, extended by zero where the incident velocities agree. -/
def rate (x : (Velocity × Velocity) × Direction) : ℝ :=
  if h : 0 < ‖x.1.1 - x.1.2‖ then
    B.value (⟨‖x.1.1 - x.1.2‖, h⟩, cosine x.2 (direction (x.1.1 - x.1.2) x.2))
  else 0

/-- Pre/post exchange preserves the collision kernel, since the scattering cosine is symmetric. -/
lemma rate_reverseCollision (x : (Velocity × Velocity) × Direction) :
    rate B (reverseCollision x) = rate B x := by
  rcases x with ⟨⟨v, w⟩, σ⟩
  have hc (k : Direction) : cosine k σ = cosine σ k := Subtype.ext (real_inner_comm _ _)
  simp only [rate, reverseCollision, post_speed]
  split
  · next h => rw [post_sub, direction_smul _ _ h, hc]
  · rfl

/-- The kernel times the difference of outgoing and incoming pair densities. -/
def collisionIntegrand (f : Velocity → ℝ≥0) (v w : Velocity) (σ : Direction) : ℝ :=
  rate B ((v, w), σ) * ((f (post v w σ).1 : ℝ) * f (post v w σ).2 - (f v : ℝ) * f w)

/-- Absolute convergence at a velocity, with respect to partner velocity and solid angle. -/
def ConvergesAt (f : Velocity → ℝ≥0) (v : Velocity) : Prop :=
  Integrable (Function.uncurry (collisionIntegrand B f v)) (volume.prod surface)

/-- Spatially homogeneous elastic Boltzmann collision operator. The iterated integral is
interpreted physically where `ConvergesAt` holds; elsewhere it uses Lean's total integrals. -/
def collisionOperator (f : Velocity → ℝ≥0) (v : Velocity) : ℝ :=
  ∫ w, ∫ σ, collisionIntegrand B f v w σ ∂surface

/-- Pointwise homogeneous Boltzmann equation at time `t` and velocity `v`, including absolute
convergence of the collision integral. -/
def SatisfiesAt (f : ℝ → Velocity → ℝ≥0) (t : ℝ) (v : Velocity) : Prop :=
  ConvergesAt B (f t) v ∧ HasDerivAt (fun s => (f s v : ℝ)) (collisionOperator B (f t) v) t

/-- Angular cutoff with exponent `γ ∈ [0,1]`, uniformly in the incoming direction.
Integrability excludes a divergent angular integral that Lean would totalise to zero. -/
def HasCutoff (γ : ℝ) : Prop :=
  γ ∈ Icc (0 : ℝ) 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : Ioi (0 : ℝ)) (k : Direction),
    Integrable (fun σ => (B.value (r, cosine σ k) : ℝ)) surface ∧
    (∫ σ, (B.value (r, cosine σ k) : ℝ) ∂surface) ≤ C * (1 + (r : ℝ)) ^ γ

/-- The cutoff regime for exponent `γ`: a measurable density with the matching `2 + γ` moment. -/
def CutoffData (γ : ℝ) (f : Velocity → ℝ≥0) : Prop :=
  HasCutoff B γ ∧ Measurable f ∧ Integrable (fun v => (1 + ‖v‖) ^ (2 + γ) * (f v : ℝ))

/-- Hard spheres: the rate is the relative speed, independent of angle. -/
def hardSpheres : Kernel where
  value x := ⟨x.1, x.1.2.le⟩
  measurable_value := by
    apply measurable_coe_nnreal_real_iff.mp
    change Measurable (fun x : Ioi (0 : ℝ) × Icc (-1 : ℝ) 1 => (x.1 : ℝ))
    fun_prop

/-- Hard spheres satisfy the cutoff with exponent one. -/
lemma hardSpheres_hasCutoff : HasCutoff hardSpheres 1 := by
  refine ⟨⟨zero_le_one, le_rfl⟩, surface.real univ, measureReal_nonneg, fun r _ =>
    ⟨integrable_const (μ := surface) (r : ℝ), ?_⟩⟩
  change (∫ _ : Direction, (r : ℝ) ∂surface) ≤ _
  rw [integral_const, smul_eq_mul, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) measureReal_nonneg

/-- A uniform pointwise bound implies the cutoff with exponent zero. -/
lemma hasCutoff_of_bounded (M : ℝ≥0) (h : ∀ x, B.value x ≤ M) : HasCutoff B 0 := by
  refine ⟨⟨le_rfl, zero_le_one⟩, surface.real univ * M,
    mul_nonneg measureReal_nonneg M.2, fun r k => ?_⟩
  have hm : Measurable (fun σ => (B.value (r, cosine σ k) : ℝ)) := by
    apply measurable_coe_nnreal_real.comp
    apply B.measurable_value.comp
    unfold cosine
    exact measurable_const.prodMk (Measurable.subtype_mk (by fun_prop))
  have hi : Integrable (fun σ => (B.value (r, cosine σ k) : ℝ)) surface := by
    refine (integrable_const (μ := surface) (M : ℝ)).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun σ => (Real.norm_of_nonneg (B.value (r, cosine σ k)).2).le.trans (h _)
  refine ⟨hi, ?_⟩
  rw [Real.rpow_zero, mul_one, ← smul_eq_mul, ← integral_const]
  exact integral_mono hi (integrable_const _) fun σ => h (r, cosine σ k)

end Boltzmann
