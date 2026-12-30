/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.MeshLimit
public import MathlibExt.Geometry.TorusCollapse.MomentumBound
import Mathlib.Tactic.Linarith

/-!
# Position and momentum as one state

In finite dimensions a minimizing chain obeys a two-point equation for
consecutive states with outgoing edges. The position difference uses the
velocity at the first state, and the change in momentum uses the force at
the next state. Fix the starting point and assume uniform metric bounds.
A bound on scaled action then keeps the states in a compact set and bounds
the scaled increments.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V)

local notation "∞" => ((⊤ : ENat) : WithTop ENat)

/-- The inverse metric applied to momentum, recovering velocity
when the metric map is invertible. -/
@[expose] public noncomputable def rate (z : V × (V →L[ℝ] ℝ)) := (G.g z.1).inverse z.2

/-- The two-point right-hand side in position and momentum coordinates. -/
@[expose] public noncomputable def evolution (z w : V × (V →L[ℝ] ℝ)) :=
  (G.rate z, G.force w.1 (G.rate w))

/-- The position and outgoing momentum at step `i` of a chain with `n` steps. -/
@[expose] public noncomputable def state (X : ℕ → V) (n i : ℕ) := (X i, G.momentum X n i)

variable [FiniteDimensional ℝ V]

/-- The velocity is smooth in position and momentum in finite dimensions. -/
public theorem smooth_rate : ContDiff ℝ ∞ G.rate :=
  ((smooth_inverse G.smooth G.pos).comp contDiff_fst).clm_apply contDiff_snd

/-- The two-point right-hand side is smooth in both states in finite dimensions. -/
public theorem smooth_evolution : ContDiff ℝ ∞ (Function.uncurry G.evolution) := by
  apply (G.smooth_rate.comp contDiff_fst).prodMk
  refine contDiff_clm_apply_iff.mpr fun u => ?_
  have hd := G.smooth.fderiv_right (m := ∞) (by simp)
  have hr := G.smooth_rate
  change ContDiff ℝ ∞ (fun z : (V × (V →L[ℝ] ℝ)) × (V × (V →L[ℝ] ℝ)) =>
    (1 / 2 : ℝ) * fderiv ℝ G.g z.2.1 u (G.rate z.2) (G.rate z.2))
  fun_prop

/-- In finite dimensions the velocity recovered from a discrete state
is exactly the scaled displacement on that step. -/
public theorem rate_state (X : ℕ → V) (n i : ℕ) :
    G.rate (G.state X n i) = velocity X n i :=
  (invertible_of_pos (G.pos (X i))).inverse_apply_self _

variable {G} {X : ℕ → V} {n : ℕ} {x y : V} {A B : ℝ}

private theorem Minimizes.state_step (h : G.Minimizes X n x y) (i : ℕ) (hi : i + 1 < n) :
    (n : ℝ) • (G.state X n (i + 1) - G.state X n i) =
      G.evolution (G.state X n i) (G.state X n (i + 1)) := by
  rw [evolution, rate_state, rate_state]
  exact Prod.ext rfl (h.equation hi)

/-- In finite dimensions, under uniform metric bounds, all nonempty
minimizing chains from a fixed starting point with scaled action at
most `A ≥ 0` have states, velocities, and scaled increments
bounded by one constant.
The velocity bound also holds on the final step. -/
public theorem state_bounds (h : G.Bounds B) (x : V) {A : ℝ} (ha : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X : ℕ → V} {n : ℕ} {y : V}, 0 < n → G.Minimizes X n x y →
      n * G.action X n ≤ A → Scheme G.evolution K (G.state X n) n ∧
      ∀ i < n, ‖G.state X n i‖ ≤ K ∧ ‖velocity X n i‖ ≤ K := by
  let P := B * Real.sqrt (B * A) + 2 * (B ^ 2 * A)
  let D := B * P
  let K := max (max P (D + ‖x‖)) (max D (B * D ^ 2))
  have hb : 0 ≤ B := le_trans zero_le_one h.one
  have hd : 0 ≤ D := by unfold D P; positivity
  have hd' : D ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨K, hd.trans hd', fun {X n y} hn hm hu => ?_⟩
  have hp (i) (hi : i < n) : ‖G.momentum X n i‖ ≤ P := momentum_bound h hm hu i hi
  have hv (i) (hi : i < n) : ‖velocity X n i‖ ≤ D := by
    rw [← G.rate_state]
    exact ((G.g (X i)).inverse.le_opNorm _).trans
      (mul_le_mul (h.inverse _) (hp i hi) (norm_nonneg _) hb)
  refine ⟨⟨hn, ?_, hm.state_step⟩, fun i hi => ⟨?_, (hv i hi).trans hd'⟩⟩
  · intro i hi
    rw [hm.state_step i hi, evolution, rate_state, rate_state, Prod.norm_def]
    refine max_le ((hv i (by omega)).trans hd') ?_
    exact (h.force_le _ _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hv _ hi) 2) hb).trans
        (le_trans (le_max_right _ _) (le_max_right _ _)))
  · have he := mesh_error (Z := X) (i := 0) (j := i) (a := 0) (c := D) hn
      (fun k _ hk => by simpa [velocity] using hv k (by omega))
    have ht : stamp n i ≤ 1 := (div_le_one (by positivity : 0 < (n : ℝ))).mpr
      (Nat.cast_le.mpr hi.le)
    have ht' : 0 ≤ stamp n i := by unfold stamp; positivity
    simp only [hm.start, smul_zero, sub_zero, show stamp n 0 = 0 by simp [stamp],
      abs_of_nonneg ht'] at he
    have hx : ‖X i‖ ≤ D + ‖x‖ := by
      linarith only [norm_le_norm_sub_add (X i) x, he, mul_le_mul_of_nonneg_left ht hd]
    rw [state, Prod.norm_def]
    exact le_trans (max_le ((hx).trans (le_max_right _ _)) ((hp _ hi).trans
      (le_max_left _ _))) (le_max_left _ _)

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
