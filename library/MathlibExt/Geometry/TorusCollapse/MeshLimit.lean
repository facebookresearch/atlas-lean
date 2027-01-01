/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Mesh
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-!
# Limits of two-point difference equations

For states in a compact set, a common ultrafilter selects limits at
all times. Consider meshes whose step counts tend to infinity along it.
Bounded scaled steps force all states between two nearby times to
stay near the state at the first time. Continuity of the right-hand
side and the sum estimate on the mesh give the derivative of the limit.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "I" => Set.Icc (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonempty mesh of states with a uniform bound on scaled increments
satisfying a difference equation with a two-point right-hand side. -/
public structure Scheme (F : E → E → E) (K : ℝ) (Z : ℕ → E) (n : ℕ) : Prop where
  pos : 0 < n
  bounded : ∀ i, i + 1 < n → ‖(n : ℝ) • (Z (i + 1) - Z i)‖ ≤ K
  step : ∀ i, i + 1 < n → (n : ℝ) • (Z (i + 1) - Z i) = F (Z i) (Z (i + 1))

variable {F : E → E → E} {K : ℝ} {Z : ℕ → E} {n : ℕ}

/-- A bound on scaled increments controls the distance between arbitrary
states in the scheme by their elapsed mesh time. -/
public theorem Scheme.dist_le (h : Scheme F K Z n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    dist (Z j) (Z i) ≤ K * |stamp n j - stamp n i| := by
  rw [dist_eq_norm]
  simpa using mesh_error (Z := Z) (i := i) (j := j) (a := 0) (c := K) h.pos
    (fun k _ hk => by simpa using h.bounded k (by omega))

private theorem Scheme.between (h : Scheme F K Z n) (hk : 0 ≤ K)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hl : min i j ≤ k) (hu : k ≤ max i j) :
    dist (Z k) (Z i) ≤ K * |stamp n j - stamp n i| := by
  have hm : Monotone (stamp n) :=
    fun _ _ he => div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)
  apply (h.dist_le hi (show k < n by omega)).trans
  apply mul_le_mul_of_nonneg_left _ hk
  rcases le_total i j with hij | hji
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm (show i ≤ k by omega))),
      abs_of_nonneg (sub_nonneg.mpr (hm hij))]
    exact sub_le_sub (hm (by omega : k ≤ j)) le_rfl
  · rw [abs_of_nonpos (sub_nonpos.mpr (hm (show k ≤ i by omega))),
      abs_of_nonpos (sub_nonpos.mpr (hm hji))]
    exact neg_le_neg (sub_le_sub (hm (by omega : j ≤ k)) le_rfl)

private theorem Scheme.approx (h : Scheme F K Z n) (hk : 0 ≤ K)
    {x : E} {δ ε : ℝ} (hf : ∀ u v, dist u x < δ → dist v x < δ → dist (F u v) (F x x) < ε)
    {i j : ℕ} (hi : i < n) (hj : j < n)
    (hb : K * |stamp n j - stamp n i| + dist (Z i) x < δ) :
    ‖Z j - Z i - (stamp n j - stamp n i) • F x x‖ ≤ ε * |stamp n j - stamp n i| := by
  have ha (k : ℕ) (hl : min i j ≤ k) (hu : k ≤ max i j) : dist (Z k) x < δ :=
    (dist_triangle _ (Z i) _).trans_lt ((add_le_add_left
      (h.between hk hi hj hl hu) _).trans_lt hb)
  refine mesh_error h.pos fun k hl hu => ?_
  rw [h.step k (by omega), ← dist_eq_norm]
  exact (hf _ _ (ha k hl hu.le) (ha (k + 1) (by omega) hu)).le

variable {U : Ultrafilter ℕ} {N : ℕ → ℕ} {W : ℕ → ℕ → E} {z : ℝ → E}

/-- If the numbers of steps tend to infinity along a common ultrafilter,
a pointwise limit on the closed unit interval of schemes with the same
nonnegative bound and continuous right-hand side solves the differential
equation there, with one-sided derivatives at the endpoints. -/
public theorem mesh_derivative (hk : 0 ≤ K) (hf : Continuous (Function.uncurry F))
    (h : ∀ m, Scheme F K (W m) (N m)) (hn : Filter.Tendsto N U Filter.atTop)
    (hz : ∀ t ∈ I, Filter.Tendsto (fun m => W m (slot (N m) t)) U (nhds (z t)))
    {t : ℝ} (ht : t ∈ I) : HasDerivWithinAt z (F (z t) (z t)) I t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (z t, z t))) ε hε
  have hδ' (u v : E) (hu : dist u (z t) < δ) (hv : dist v (z t) < δ) :
      dist (F u v) (F (z t) (z t)) < ε :=
    hd (x := (u, v)) (by rw [Prod.dist_eq]; exact max_lt hu hv)
  have hl : ∀ᶠ s in nhdsWithin t I, K * |s - t| + dist (z t) (z t) < δ :=
    (show ContinuousWithinAt (fun s => K * |s - t| + dist (z t) (z t)) I t by
      fun_prop).eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hl, self_mem_nhdsWithin] with s hs hs'
  have htime := ((stamp_tendsto hs').comp hn).sub ((stamp_tendsto ht).comp hn)
  have hbound := ((htime.abs.const_mul K).add ((hz t ht).dist tendsto_const_nhds)).eventually
    (gt_mem_nhds hs)
  rw [Real.norm_eq_abs]
  refine le_of_tendsto_of_tendsto
    (((hz s hs').sub (hz t ht)).sub (htime.smul tendsto_const_nhds)).norm
    (htime.abs.const_mul ε) (hbound.mono fun m hm => ?_)
  exact (h m).approx hk hδ' (slot_lt (h m).pos t) (slot_lt (h m).pos s) hm

/-- For schemes with a common step bound, suppose the step counts tend
to infinity along an ultrafilter. Convergence along it at the selected
slot of a time in the unit interval implies the same limit along valid
step indices whose starting times converge to that time along it. -/
public theorem mesh_limit_at (h : ∀ m, Scheme F K (W m) (N m))
    (hn : Filter.Tendsto N U Filter.atTop) {t : ℝ} (ht : t ∈ I) {p : E}
    (hz : Filter.Tendsto (fun m => W m (slot (N m) t)) U (nhds p))
    {j : ℕ → ℕ} (hj : ∀ m, j m < N m)
    (htime : Filter.Tendsto (fun m => stamp (N m) (j m)) U (nhds t)) :
    Filter.Tendsto (fun m => W m (j m)) U (nhds p) := by
  have hl := ((htime.sub ((stamp_tendsto ht).comp hn)).abs.const_mul K).add
    (hz.dist (tendsto_const_nhds (x := p)))
  simp only [sub_self, abs_zero, mul_zero, dist_self, add_zero] at hl
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => dist_nonneg)
  exact fun m => (dist_triangle _ _ _).trans
    (add_le_add ((h m).dist_le (slot_lt (h m).pos t) (hj m)) le_rfl)

end MathlibExt.Geometry.TorusCollapse
