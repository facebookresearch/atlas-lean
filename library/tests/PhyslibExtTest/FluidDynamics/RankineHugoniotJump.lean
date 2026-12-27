/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.RankineHugoniotJump
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A moving Burgers discontinuity

Left state 3 and right state 1 give speed 2. The value assigned on the shock
is independent of both traces. The equivalence tests both directions and rules
out a sign error in either the normal or the speed.
-/

open Filter Set WantedExt.Physics MathlibExt.Analysis.PDE.Shock
open scoped ContDiff Topology

noncomputable section

/-- The time interval (0, 2) contains a known shock point at time 1. -/
private def slab : Set (Space 1) := univ ×ˢ Ioo 0 2

/-- A line of slope s, passing through x = 0 at time 1. -/
private def level (s : ℝ) (p : Space 1) : ℝ := p.1 0 - s * (p.2 - 1)

/-- A real value represented as a single-component state vector. -/
private def state (c : ℝ) : State 1 := EuclideanSpace.single 0 c

/-- Constant left and right states, with a free value on the shock. -/
private def field (s c : ℝ) (p : Space 1) : State 1 :=
  if level s p < 0 then state 3 else if 0 < level s p then state 1 else state c

/-- The scalar Burgers flux in matrix form. -/
private def flux : Flux 1 1 := fun u _ _ => (u 0) ^ 2 / 2

private lemma level_smooth (s : ℝ) : ContDiff ℝ ∞ (level s) := by
  let P := PiLp.proj 2 (fun _ : Fin 1 => ℝ) (0 : Fin 1) (𝕜 := ℝ)
  exact (P.contDiff.comp contDiff_fst).sub
    (contDiff_const.mul (contDiff_snd.sub contDiff_const))

private lemma normal_component (s : ℝ) (p : Space 1) :
    shockSpatialGrad 1 (level s) p = state 1 := by
  have h := (level_smooth s).differentiable (by simp) p
  apply PiLp.ext
  intro j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [shockSpatialGrad, ← spatial_gradient h, space_dir h]
  simp [level, spatial, state, PiLp.smul_apply]

private lemma speed (s : ℝ) (p : Space 1) : shockSpeed 1 (level s) p = s := by
  have ht : shockTimeDeriv 1 (level s) p = -s := by
    simp [shockTimeDeriv, level]
  simp [shockSpeed, ht, normal_component, state]

private lemma constant_residual (U : Space 1 → State 1) (p : Space 1) (a : State 1)
    (h : ∀ᶠ q in 𝓝 p, U q = a) (i : Fin 1) : conservationResidual 1 1 flux U p i = 0 := by
  have ht : (fun t => U (p.1, t) i) =ᶠ[𝓝 p.2] fun _ => a i := by
    filter_upwards [(time_line p).continuousAt.tendsto.eventually h] with t ht
    rw [ht]
  have hx (j : Fin 1) :
      (fun r => flux (U (spatial p j r)) i j) =ᶠ[𝓝 0] fun _ => flux a i j := by
    have hs := (spatial_line p j).continuousAt.tendsto
    rw [spatial_zero] at hs
    filter_upwards [hs.eventually h] with r hr
    rw [hr]
  unfold conservationResidual
  rw [ht.deriv_eq, deriv_const, zero_add]
  exact Finset.sum_eq_zero fun j _ => (hx j).deriv_eq.trans (deriv_const _ _)

private theorem burgers (s c : ℝ) :
    (∀ φ : Space 1 → State 1, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ slab →
      ∫ p in slab, weakIntegrand 1 1 flux (field s c) φ p = 0) ↔ s = 2 := by
  have ho : IsOpen slab := isOpen_univ.prod isOpen_Ioo
  have hm : ∀ p ∈ shockSideMinus 1 slab (level s), field s c p = state 3 :=
    fun p hp => by simp [field, hp.2]
  have hp : ∀ p ∈ shockSidePlus 1 slab (level s), field s c p = state 1 := by
    intro p hp
    simp [field, hp.2, not_lt_of_ge hp.2.le]
  have hn : ∀ p ∈ shockSurface 1 slab (level s), shockSpatialGrad 1 (level s) p ≠ 0 := by
    intro p _
    simp [normal_component, state]
  have hf : ∀ i j, ContDiffOn ℝ 1 (fun u => flux u i j) univ := by
    intro i j
    let P := PiLp.proj 2 (fun _ : Fin 1 => ℝ) (0 : Fin 1) (𝕜 := ℝ)
    exact ((P.contDiff.pow 2).div_const 2).contDiffOn
  rw [rankine_hugoniot_jump_condition 1 1 le_rfl 2 slab ho (Subset.refl _) univ isOpen_univ
    flux hf (level s) (level_smooth s).contDiffOn hn (field s c) (fun _ _ => mem_univ _)
    (contDiffOn_const.congr hm) (contDiffOn_const.congr hp) (fun _ => state 3) (fun _ => state 1)
    continuousOn_const continuousOn_const (fun p h => (hm p h).symm) (fun p h => (hp p h).symm)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)]
  constructor
  · rintro ⟨_, hj⟩
    have hz : ((0, 1) : Space 1) ∈ shockSurface 1 slab (level s) := by
      norm_num [shockSurface, slab, level]
    have h := hj _ hz 0
    norm_num [speed, shockNormal, normal_component, flux, state] at h
    linarith
  · rintro rfl
    constructor
    · rintro p (h | h) i
      · have hs : IsOpen (shockSideMinus 1 slab (level 2)) :=
          ho.inter (isOpen_lt (level_smooth 2).continuous continuous_const)
        exact constant_residual _ _ _
          (Filter.eventually_of_mem (hs.mem_nhds h) (fun {q} hq => hm q hq)) i
      · have hs : IsOpen (shockSidePlus 1 slab (level 2)) :=
          ho.inter (isOpen_lt continuous_const (level_smooth 2).continuous)
        exact constant_residual _ _ _
          (Filter.eventually_of_mem (hs.mem_nhds h) (fun {q} hq => hp q hq)) i
    · intro p _ i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      norm_num [speed, shockNormal, normal_component, flux, state]

example (c : ℝ) (φ : Space 1 → State 1) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ slab) :
    ∫ p in slab, weakIntegrand 1 1 flux (field 2 c) φ p = 0 :=
  (burgers 2 c).mpr rfl φ hφ hc hs

example (c : ℝ) :
    ¬ ∀ φ : Space 1 → State 1, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ slab →
      ∫ p in slab, weakIntegrand 1 1 flux (field (-2) c) φ p = 0 := by
  rw [burgers]
  norm_num

/-!
## Two uncoupled Burgers equations

The jumps from `(3, 6)` to `(1, 2)` require speeds 2 and 4 respectively. At speed
2 both interior equations hold, but only the first row balances on the interface.
-/

/-- Pair a scalar state with twice its value. -/
private def pairedState (c : ℝ) : State 2 :=
  EuclideanSpace.single 0 c + EuclideanSpace.single 1 (2 * c)

/-- Both components travel with the same discontinuity. -/
private def pairedField (p : Space 1) : State 2 :=
  if level 2 p < 0 then pairedState 3 else pairedState 1

/-- Apply the Burgers flux independently to each component. -/
private def pairedFlux : Flux 1 2 := fun u i _ => (u i) ^ 2 / 2

example :
    let jump := fun (p : Space 1) (i : Fin 2) =>
      shockSpeed 1 (level 2) p * (pairedState 1 i - pairedState 3 i) =
        ∑ j, (pairedFlux (pairedState 1) i j - pairedFlux (pairedState 3) i j) *
          shockNormal 1 (level 2) p j
    (∀ p ∈ shockSideMinus 1 slab (level 2) ∪ shockSidePlus 1 slab (level 2), ∀ i,
      conservationResidual 1 2 pairedFlux pairedField p i = 0) ∧
    (∀ p ∈ shockSurface 1 slab (level 2), ∀ i, jump p i ↔ i = 0) ∧
    ¬ ∀ φ : Space 1 → State 2, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ slab →
      ∫ p in slab, weakIntegrand 1 2 pairedFlux pairedField φ p = 0 := by
  intro jump
  have ho : IsOpen slab := isOpen_univ.prod isOpen_Ioo
  have hm : ∀ p ∈ shockSideMinus 1 slab (level 2), pairedField p = pairedState 3 :=
    fun p hp => ite_eq_left hp.2
  have hp : ∀ p ∈ shockSidePlus 1 slab (level 2), pairedField p = pairedState 1 :=
    fun p h => ite_eq_right (not_lt_of_ge h.2.le)
  have hj (p : Space 1) (i : Fin 2) : jump p i ↔ i = 0 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      norm_num [jump, speed, shockNormal, normal_component, pairedFlux, pairedState, state]
  refine ⟨?_, fun p _ => hj p, ?_⟩
  · intro p h i
    have hc : ∃ a, ∀ᶠ q in 𝓝 p, pairedField q = a := by
      rcases h with h | h
      · have hs : IsOpen (shockSideMinus 1 slab (level 2)) :=
          ho.inter (isOpen_lt (level_smooth 2).continuous continuous_const)
        exact ⟨_, eventually_of_mem (hs.mem_nhds h) (fun {q} hq => hm q hq)⟩
      · have hs : IsOpen (shockSidePlus 1 slab (level 2)) :=
          ho.inter (isOpen_lt continuous_const (level_smooth 2).continuous)
        exact ⟨_, eventually_of_mem (hs.mem_nhds h) (fun {q} hq => hp q hq)⟩
    obtain ⟨a, ha⟩ := hc
    let project : State 2 → State 1 := fun u => WithLp.toLp 2 (fun _ => u i)
    exact constant_residual (fun q => project (pairedField q)) p (project a)
      (ha.mono fun _ hq => congrArg project hq) 0
  · have hn : ∀ p ∈ shockSurface 1 slab (level 2), shockSpatialGrad 1 (level 2) p ≠ 0 :=
      fun p _ => by simp [normal_component, state]
    have hf : ∀ i j, ContDiffOn ℝ 1 (fun u => pairedFlux u i j) univ := by
      intro i j
      let P := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i (𝕜 := ℝ)
      exact ((P.contDiff.pow 2).div_const 2).contDiffOn
    intro hw
    have h := (rankine_hugoniot_jump_condition 1 2 le_rfl 2 slab ho (Subset.refl _) univ
      isOpen_univ pairedFlux hf (level 2) (level_smooth 2).contDiffOn hn pairedField
      (fun _ _ => mem_univ _) (contDiffOn_const.congr hm) (contDiffOn_const.congr hp)
      (fun _ => pairedState 3) (fun _ => pairedState 1) continuousOn_const continuousOn_const
      (fun p h => (hm p h).symm) (fun p h => (hp p h).symm)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)).mp hw
    have hz : ((0, 1) : Space 1) ∈ shockSurface 1 slab (level 2) := by
      norm_num [shockSurface, slab, level]
    exact one_ne_zero ((hj _ 1).mp (h.2 _ hz 1))
