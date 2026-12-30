/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Attractors of two weakly coupled Allee patches

Two patches carry populations that reproduce by the Ricker map with a strong Allee effect
`f(x) = x exp (r (1 - x / K) (x / A - 1))`, `r > 0`, `0 < A < K`, and exchange a fraction `d` of
their offspring. When `f` has a positive linearly stable cycle of exact period `n`, the uncoupled
system has `n + 3` stable cycles: extinction, the two one-patch cycles and the `n` relative phases
of the cycle in both patches.

## Main definitions

* `WantedExt.Biology.AlleeTwoPatchAttractorsWanted.alleeMap` and
  `WantedExt.Biology.AlleeTwoPatchAttractorsWanted.coupledMap`: the local and the coupled map.
* `WantedExt.Biology.AlleeTwoPatchAttractorsWanted.quadrant`: the state space.
* `WantedExt.Biology.AlleeTwoPatchAttractorsWanted.uncoupledRepresentative`: one point on each of
  the `n + 3` stable cycles of the uncoupled map.
* `WantedExt.Biology.AlleeTwoPatchAttractorsWanted.returnMatrix`,
  `WantedExt.Biology.AlleeTwoPatchAttractorsWanted.IsLinearlyStableCycle` and
  `WantedExt.Biology.AlleeTwoPatchAttractorsWanted.IsLinearlyUnstableCycle`: linear stability of
  a cycle through the eigenvalues of the derivative of its return map.

## Main results

* `WantedExt.Biology.AlleeTwoPatchAttractorsWanted.weak_coupling_attractors`: for `r > 0`,
  `0 < A < K`, a positive linearly stable orbit of `f` of exact period `n ≥ 1`, and a relatively
  open `U` that contains the uncoupled cycles, all sufficiently small `d > 0` have `n + 3` distinct
  linearly stable cycles in `U` that continue the uncoupled ones, and almost every nonnegative
  initial state approaches one of them. If `n` is not a power of two, there are infinitely many
  linearly unstable cycles in the quadrant.

## Proof outline

* *Local map.* The quotient `f'' / f'` decreases on each of the two monotone branches of `f`, so `f`
  expands the hyperbolic metric between components of an open set and of its preimage. Hence the
  critical orbit accumulates at the stable cycle, and there is a trapping neighbourhood of the
  attractor that contains the critical point. The points that avoid it for `T` steps are covered by
  countably many pieces on which `f^T` expands by factors whose reciprocals have a small sum.
* *Coupled map.* For small `d` the coordinates of an orbit are approximate orbits of `f`, so a
  coordinate that meets the trapping region is captured. The states with an uncaptured coordinate
  form a null set: Hausdorff measure handles two uncaptured coordinates, and one captured and one
  uncaptured coordinate are handled along nearly horizontal sets and by Fubini's theorem.
* *Stable cycles.* The return map contracts a square about each pair of points of the attractor, and
  its fixed points depend continuously on `d`.
* *Unstable cycles.* A period that is not a power of two gives a horseshoe for an iterate of `f`,
  hence infinitely many periodic points of `f`. Those off the attractor are repelling, and the
  diagonal carries them to unstable cycles of the coupled map for every `d`.

Source: proof derived here for the weak-coupling attractor theorem stated in
`WantedExt.Biology.AlleeTwoPatchAttractorsWanted` (I. Vortkamp, S. J. Schreiber, A. Hastings,
and F. M. Hilker, "Multiple Attractors and Long Transients in Spatially Structured Populations
with an Allee Effect", Bulletin of Mathematical Biology 82 (2020), 82 (not read; unverified)).
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.AlleeTwoPatchAttractorsWanted

open Filter MeasureTheory Set Topology

/-- The Ricker map with a strong Allee effect, `f(x) = x * exp (r * (1 - x / K) * (x / A - 1))`,
defined for every real `x`. -/
def alleeMap (r A K x : ℝ) : ℝ :=
  x * Real.exp (r * (1 - x / K) * (x / A - 1))

/-- Reproduction by the Allee map `f = alleeMap r A K` in each patch, followed by symmetric
dispersal of a fraction `d` between the two patches:
`(x, y) ↦ ((1 - d) * f x + d * f y, d * f x + (1 - d) * f y)`. -/
def coupledMap (r A K d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - d) * alleeMap r A K z.1 + d * alleeMap r A K z.2,
    d * alleeMap r A K z.1 + (1 - d) * alleeMap r A K z.2)

/-- The population state space, the closed nonnegative quadrant `[0, ∞) × [0, ∞)`. -/
def quadrant : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0

/-- For `j = 0, …, n + 2`: the points `(0, 0)`, `(0, p)`, `(p, 0)`, then `(p, f^k(p))` for
`k = 0, …, n - 1`, where `f = alleeMap r A K`. For `p` on a positive cycle of `f` of period
`n`, these represent extinction, the two one-patch cycles and the `n` relative phases of the
cycle in both patches. -/
def uncoupledRepresentative (r A K p : ℝ) (n : ℕ) (j : Fin (n + 3)) : ℝ × ℝ :=
  if j.val = 0 then (0, 0)
  else if j.val = 1 then (0, p)
  else if j.val = 2 then (p, 0)
  else (p, (alleeMap r A K)^[j.val - 3] p)

/-- The matrix of the derivative of the minimal-period return map in the coordinate basis. -/
def returnMatrix (G : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let L := fderiv ℝ (G^[Function.minimalPeriod G z]) z
  !![(L (1, 0)).1, (L (0, 1)).1; (L (1, 0)).2, (L (0, 1)).2]

/-- A periodic orbit whose return-map eigenvalues all have modulus strictly less than one. -/
def IsLinearlyStableCycle (G : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  z ∈ Function.periodicPts G ∧
    DifferentiableAt ℝ (G^[Function.minimalPeriod G z]) z ∧
    ∀ μ ∈ spectrum ℂ ((returnMatrix G z).map Complex.ofReal), ‖μ‖ < 1

/-- A periodic orbit with a return-map eigenvalue of modulus strictly greater than one. -/
def IsLinearlyUnstableCycle (G : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  z ∈ Function.periodicPts G ∧
    DifferentiableAt ℝ (G^[Function.minimalPeriod G z]) z ∧
    ∃ μ ∈ spectrum ℂ ((returnMatrix G z).map Complex.ofReal), 1 < ‖μ‖

/-! ### Hyperbolic expansion on the branches of a unimodal map -/

private theorem monoOn_Icc {g g' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn g (Icc a b))
    (hd : ∀ u ∈ Ioo a b, HasDerivAt g (g' u) u) (hp : ∀ u ∈ Ioo a b, 0 ≤ g' u) :
    MonotoneOn g (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
  · intro u hu
    rw [interior_Icc] at hu
    exact (hd u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hd u hu).deriv]
    exact hp u hu

/-- One-sided Schwarzian-type estimate to the right of `x`, from monotonicity of `φ'' / φ'`. -/
private theorem half_right {φ φ' N : ℝ → ℝ} {x t : ℝ} (hxt : x < t)
    (h1 : ∀ u ∈ Icc x t, HasDerivAt φ (φ' u) u)
    (h2 : ∀ u ∈ Ico x t, HasDerivAt φ' (φ' u * N u) u)
    (hc : ContinuousOn φ' (Icc x t))
    (hpos : ∀ u ∈ Ico x t, 0 < φ' u)
    (hN : ∀ u ∈ Ico x t, N u ≤ N x) :
    (1 - N x / 2 * (t - x)) * (φ t - φ x) ≤ φ' x * (t - x) := by
  have hcφ : ContinuousOn φ (Icc x t) := fun u hu => (h1 u hu).continuousAt.continuousWithinAt
  have hmono : φ x ≤ φ t :=
    monoOn_Icc hcφ (fun u hu => h1 u (Ioo_subset_Icc_self hu))
      (fun u hu => (hpos u ⟨hu.1.le, hu.2⟩).le) (left_mem_Icc.2 hxt.le) (right_mem_Icc.2 hxt.le)
      hxt.le
  have hφx : 0 < φ' x := hpos x (left_mem_Ico.2 hxt)
  have hs : 0 < t - x := sub_pos.2 hxt
  obtain ⟨c, hcd⟩ : ∃ c, c = N x / 2 := ⟨_, rfl⟩
  rw [← hcd]
  rcases le_or_gt (1 - c * (t - x)) 0 with hneg | hneg
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.2 hmono)).trans
      (mul_nonneg hφx.le hs.le)
  · have hlin : ∀ u ∈ Icc x t, 0 < 1 - c * (u - x) := by
      intro u hu
      have h3 : (t - x) * (1 - c * (u - x)) = (t - u) + (u - x) * (1 - c * (t - x)) := by ring
      have h5 : 0 < (t - u) + (u - x) * (1 - c * (t - x)) := by
        rcases eq_or_lt_of_le hu.2 with h | h
        · rw [h]
          have := mul_pos hs hneg
          linarith
        · have := mul_nonneg (sub_nonneg.2 hu.1) hneg.le
          linarith
      rw [← h3] at h5
      exact (mul_pos_iff_of_pos_left hs).1 h5
    have hmono' : MonotoneOn (fun u => φ' x - (1 - c * (u - x)) * φ' u + c * (φ u - φ x))
        (Icc x t) := by
      refine monoOn_Icc (g' := fun u => φ' u * (2 * c - (1 - c * (u - x)) * N u)) ?_ ?_ ?_
      · fun_prop
      · intro u hu
        have hu1 : u ∈ Icc x t := Ioo_subset_Icc_self hu
        have hu2 : u ∈ Ico x t := ⟨hu.1.le, hu.2⟩
        have e1 : HasDerivAt (fun u => 1 - c * (u - x)) (-c) u := by
          have := (((hasDerivAt_id u).sub_const x).const_mul c).const_sub 1
          simpa using this
        have e2 := ((e1.mul (h2 u hu2)).const_sub (φ' x)).add
          (((h1 u hu1).sub_const (φ x)).const_mul c)
        refine e2.congr_deriv ?_
        ring
      · intro u hu
        have hu2 : u ∈ Ico x t := ⟨hu.1.le, hu.2⟩
        have hl := hlin u (Ioo_subset_Icc_self hu)
        have hN' : N u ≤ 2 * c := by
          have := hN u hu2
          rw [hcd]
          linarith
        apply mul_nonneg (hpos u hu2).le
        have h6 := mul_le_mul_of_nonneg_left hN' hl.le
        have h7 : 0 ≤ c ^ 2 * (u - x) := mul_nonneg (sq_nonneg c) (sub_nonneg.2 hu.1.le)
        nlinarith
    have hnn : ∀ u ∈ Icc x t, 0 ≤ φ' x - (1 - c * (u - x)) * φ' u + c * (φ u - φ x) := by
      intro u hu
      have := hmono' (left_mem_Icc.2 hxt.le) hu hu.1
      simpa using this
    have hmono2 : MonotoneOn (fun u => φ' x * (u - x) - (1 - c * (u - x)) * (φ u - φ x))
        (Icc x t) := by
      refine monoOn_Icc
        (g' := fun u => φ' x - (1 - c * (u - x)) * φ' u + c * (φ u - φ x)) ?_ ?_ ?_
      · fun_prop
      · intro u hu
        have hu1 : u ∈ Icc x t := Ioo_subset_Icc_self hu
        have e1 : HasDerivAt (fun u => 1 - c * (u - x)) (-c) u := by
          have := (((hasDerivAt_id u).sub_const x).const_mul c).const_sub 1
          simpa using this
        have e3 : HasDerivAt (fun u => φ' x * (u - x)) (φ' x) u := by
          have := ((hasDerivAt_id u).sub_const x).const_mul (φ' x)
          simpa using this
        have e2 := e3.sub (e1.mul ((h1 u hu1).sub_const (φ x)))
        refine e2.congr_deriv ?_
        ring
      · intro u hu
        exact hnn u (Ioo_subset_Icc_self hu)
    have := hmono2 (left_mem_Icc.2 hxt.le) (right_mem_Icc.2 hxt.le) hxt.le
    simp only [sub_self, mul_zero] at this
    linarith

/-- The mirror image of `half_right`. -/
private theorem half_left {φ φ' N : ℝ → ℝ} {x t : ℝ} (hxt : t < x)
    (h1 : ∀ u ∈ Icc t x, HasDerivAt φ (φ' u) u)
    (h2 : ∀ u ∈ Ioc t x, HasDerivAt φ' (φ' u * N u) u)
    (hc : ContinuousOn φ' (Icc t x))
    (hpos : ∀ u ∈ Ioc t x, 0 < φ' u)
    (hN : ∀ u ∈ Ioc t x, N x ≤ N u) :
    (1 + N x / 2 * (x - t)) * (φ x - φ t) ≤ φ' x * (x - t) := by
  have key := half_right (φ := fun u => -φ (-u)) (φ' := fun u => φ' (-u))
    (N := fun u => -N (-u)) (x := -x) (t := -t) (neg_lt_neg hxt) ?_ ?_ ?_ ?_ ?_
  · simp only [neg_neg] at key
    have e : -t - -x = x - t := by ring
    rw [e] at key
    linarith
  · intro u hu
    have hu' : -u ∈ Icc t x := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have := ((h1 (-u) hu').comp u (hasDerivAt_neg u)).neg
    exact this.congr_deriv (by ring)
  · intro u hu
    have hu' : -u ∈ Ioc t x := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have := (h2 (-u) hu').comp u (hasDerivAt_neg u)
    exact this.congr_deriv (by ring)
  · refine hc.comp continuousOn_neg ?_
    intro u hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · intro u hu
    exact hpos (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · intro u hu
    have := hN (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simp only [neg_neg]
    linarith

/-- The density of the hyperbolic metric of the interval `(a, b)`. -/
private def rho (a b x : ℝ) : ℝ := 1 / (x - a) + 1 / (b - x)

private theorem branch_pos {φ φ' N : ℝ → ℝ} {α x β : ℝ} (hx : x ∈ Ioo α β)
    (d1 : ∀ u ∈ Icc α β, HasDerivAt φ (φ' u) u)
    (d2 : ∀ u ∈ Ioo α β, HasDerivAt φ' (φ' u * N u) u)
    (hc : ContinuousOn φ' (Icc α β)) (hpos : ∀ u ∈ Ioo α β, 0 < φ' u)
    (hN : ∀ u ∈ Ioo α β, ∀ v ∈ Ioo α β, u ≤ v → N v ≤ N u)
    (hα : φ α < φ x) (hβ : φ x < φ β) :
    rho α β x ≤ φ' x * rho (φ α) (φ β) (φ x) := by
  have hr := half_right (φ := φ) (φ' := φ') (N := N) hx.2
    (fun u hu => d1 u ⟨hx.1.le.trans hu.1, hu.2⟩)
    (fun u hu => d2 u ⟨hx.1.trans_le hu.1, hu.2⟩)
    (hc.mono (Icc_subset_Icc_left hx.1.le))
    (fun u hu => hpos u ⟨hx.1.trans_le hu.1, hu.2⟩)
    (fun u hu => hN x hx u ⟨hx.1.trans_le hu.1, hu.2⟩ hu.1)
  have hl := half_left (φ := φ) (φ' := φ') (N := N) hx.1
    (fun u hu => d1 u ⟨hu.1, hu.2.trans hx.2.le⟩)
    (fun u hu => d2 u ⟨hu.1, hu.2.trans_lt hx.2⟩)
    (hc.mono (Icc_subset_Icc_right hx.2.le))
    (fun u hu => hpos u ⟨hu.1, hu.2.trans_lt hx.2⟩)
    (fun u hu => hN u ⟨hu.1, hu.2.trans_lt hx.2⟩ x hx hu.2)
  have ha : 0 < x - α := sub_pos.2 hx.1
  have hb : 0 < β - x := sub_pos.2 hx.2
  have hp : 0 < φ x - φ α := sub_pos.2 hα
  have hq : 0 < φ β - φ x := sub_pos.2 hβ
  have e1 : 1 / (β - x) - N x / 2 ≤ φ' x * (1 / (φ β - φ x)) := by
    rw [mul_one_div, le_div_iff₀ hq]
    have : (1 / (β - x) - N x / 2) * (φ β - φ x)
        = ((1 - N x / 2 * (β - x)) * (φ β - φ x)) / (β - x) := by
      field_simp
    rw [this, div_le_iff₀ hb]
    exact hr
  have e2 : 1 / (x - α) + N x / 2 ≤ φ' x * (1 / (φ x - φ α)) := by
    rw [mul_one_div, le_div_iff₀ hp]
    have : (1 / (x - α) + N x / 2) * (φ x - φ α)
        = ((1 + N x / 2 * (x - α)) * (φ x - φ α)) / (x - α) := by
      field_simp
    rw [this, div_le_iff₀ ha]
    exact hl
  unfold rho
  linarith

/-- The properties of the local map used below: `f` is `C¹` globally with a second derivative on
the two open positive branches `(0, D)` and `(D, ∞)`, rises from `0` at `0` to its maximum `M` at
`D`, decreases afterwards, and `f'' / f' = N` decreases on both branches. -/
private structure UMap (f f' N : ℝ → ℝ) (D M : ℝ) : Prop where
  posD : 0 < D
  der : ∀ x, HasDerivAt f (f' x) x
  der2 : ∀ x, 0 < x → x ≠ D → HasDerivAt f' (f' x * N x) x
  cont : Continuous f'
  pos : ∀ x, 0 ≤ x → x < D → 0 < f' x
  neg : ∀ x, D < x → f' x < 0
  anti1 : ∀ x y, 0 < x → x ≤ y → y < D → N y ≤ N x
  anti2 : ∀ x y, D < x → x ≤ y → N y ≤ N x
  zero : f 0 = 0
  max : f D = M
  nonneg : ∀ x, 0 ≤ x → 0 ≤ f x

namespace UMap

variable {f f' N : ℝ → ℝ} {D M : ℝ}

private theorem continuous (H : UMap f f' N D M) : Continuous f :=
  continuous_iff_continuousAt.2 fun x => (H.der x).continuousAt

private theorem mono (H : UMap f f' N D M) : StrictMonoOn f (Icc 0 D) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 D) H.continuous.continuousOn
  intro u hu
  rw [interior_Icc] at hu
  rw [(H.der u).deriv]
  exact H.pos u hu.1.le hu.2

private theorem anti (H : UMap f f' N D M) : StrictAntiOn f (Ici D) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici D) H.continuous.continuousOn
  intro u hu
  rw [interior_Ici] at hu
  rw [(H.der u).deriv]
  exact H.neg u hu

private theorem le_max (H : UMap f f' N D M) {x : ℝ} (hx : 0 ≤ x) : f x ≤ M := by
  rw [← H.max]
  rcases le_total x D with h | h
  · exact H.mono.monotoneOn ⟨hx, h⟩ ⟨H.posD.le, le_rfl⟩ h
  · exact H.anti.antitoneOn (mem_Ici.2 le_rfl) h h

private theorem mem_Icc (H : UMap f f' N D M) {x : ℝ} (hx : 0 ≤ x) : f x ∈ Icc 0 M :=
  ⟨H.nonneg x hx, H.le_max hx⟩

private theorem posM (H : UMap f f' N D M) : 0 < M := by
  rw [← H.max, ← H.zero]
  exact H.mono ⟨le_rfl, H.posD.le⟩ ⟨H.posD.le, le_rfl⟩ H.posD

private theorem iter_mem (H : UMap f f' N D M) {x : ℝ} (hx : x ∈ Icc 0 M) (t : ℕ) :
    f^[t] x ∈ Icc 0 M := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact H.mem_Icc ih.1

private theorem diff_iter (H : UMap f f' N D M) (t : ℕ) : Differentiable ℝ (f^[t]) :=
  Differentiable.iterate (fun x => (H.der x).differentiableAt) t

end UMap

/-- `(a, b)` is a connected component of the open set `O`. -/
private def IsComp (O : Set ℝ) (a b : ℝ) : Prop :=
  a < b ∧ Ioo a b ⊆ O ∧ a ∉ O ∧ b ∉ O

private theorem exists_comp {O : Set ℝ} (hO : IsOpen O) {L R : ℝ} (hb : O ⊆ Ioo L R) {x : ℝ}
    (hx : x ∈ O) : ∃ a b, IsComp O a b ∧ x ∈ Ioo a b := by
  have hLx := hb hx
  have hL : L ∉ O := fun h => lt_irrefl _ (hb h).1
  have hR : R ∉ O := fun h => lt_irrefl _ (hb h).2
  have hS1 : IsClosed (Oᶜ ∩ Iic x) := hO.isClosed_compl.inter isClosed_Iic
  have hS2 : IsClosed (Oᶜ ∩ Ici x) := hO.isClosed_compl.inter isClosed_Ici
  have hb1 : BddAbove (Oᶜ ∩ Iic x) := ⟨x, fun y hy => hy.2⟩
  have hb2 : BddBelow (Oᶜ ∩ Ici x) := ⟨x, fun y hy => hy.2⟩
  have ha := hS1.csSup_mem ⟨L, hL, hLx.1.le⟩ hb1
  have hb' := hS2.csInf_mem ⟨R, hR, hLx.2.le⟩ hb2
  have hax : sSup (Oᶜ ∩ Iic x) < x :=
    lt_of_le_of_ne ha.2 fun h => ha.1 (by rw [h]; exact hx)
  have hxb : x < sInf (Oᶜ ∩ Ici x) :=
    lt_of_le_of_ne hb'.2 fun h => hb'.1 (by rw [← h]; exact hx)
  refine ⟨_, _, ⟨hax.trans hxb, ?_, ha.1, hb'.1⟩, hax, hxb⟩
  intro y hy
  by_contra hyO
  rcases le_total y x with h | h
  · exact absurd (le_csSup hb1 ⟨hyO, h⟩) (not_le.2 hy.1)
  · exact absurd (csInf_le hb2 ⟨hyO, h⟩) (not_le.2 hy.2)

private theorem comp_unique {O : Set ℝ} {a b a' b' x : ℝ} (h : IsComp O a b)
    (h' : IsComp O a' b') (hx : x ∈ Ioo a b) (hx' : x ∈ Ioo a' b') : a = a' ∧ b = b' := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩ <;> by_contra hlt <;> push Not at hlt
  · exact h.2.2.1 (h'.2.1 ⟨hlt, hx.1.trans hx'.2⟩)
  · exact h'.2.2.1 (h.2.1 ⟨hlt, hx'.1.trans hx.2⟩)
  · exact h'.2.2.2 (h.2.1 ⟨hx.1.trans hx'.2, hlt⟩)
  · exact h.2.2.2 (h'.2.1 ⟨hx'.1.trans hx.2, hlt⟩)

namespace UMap

variable {f f' N : ℝ → ℝ} {D M : ℝ}

/-- `f` maps each component of a preimage onto a component, expanding the hyperbolic metric. -/
private theorem comp_step (H : UMap f f' N D M) {Z : Set ℝ} (hZ : IsOpen Z)
    (hZM : Z ⊆ Ioo 0 M) (hfM : f M ∉ Z) {α β : ℝ}
    (hC : IsComp {u | u ∈ Ioo 0 M ∧ f u ∈ Z} α β) :
    ∃ a b, IsComp Z a b ∧ (∀ u ∈ Ioo α β, f u ∈ Ioo a b) ∧
      ∀ u ∈ Ioo α β, rho α β u ≤ |f' u| * rho a b (f u) := by
  obtain ⟨hαβ, hsub, hα, hβ⟩ := hC
  obtain ⟨h0α, hβM⟩ := (Ioo_subset_Ioo_iff hαβ).1 fun u hu => (hsub hu).1
  have hD : D ∉ Ioo α β := fun h => by
    have := (hZM (hsub h).2).2
    rw [H.max] at this
    exact lt_irrefl _ this
  have hfα : f α ∉ Z := by
    intro h
    rcases eq_or_lt_of_le h0α with h' | h'
    · rw [← h', H.zero] at h
      exact lt_irrefl _ (hZM h).1
    · exact hα ⟨⟨h', hαβ.trans_le hβM⟩, h⟩
  have hfβ : f β ∉ Z := by
    intro h
    rcases eq_or_lt_of_le hβM with h' | h'
    · rw [h'] at h
      exact hfM h
    · exact hβ ⟨⟨h0α.trans_lt hαβ, h'⟩, h⟩
  obtain ⟨x, hx⟩ : (Ioo α β).Nonempty := nonempty_Ioo.2 hαβ
  obtain ⟨a, b, hab, hfx⟩ := exists_comp hZ hZM (hsub hx).2
  have hmaps : ∀ u ∈ Ioo α β, f u ∈ Ioo a b := by
    intro u hu
    have hint : ∀ v ∈ uIcc u x, f v ∈ Z := by
      intro v hv
      exact (hsub ((ordConnected_Ioo.uIcc_subset hu hx) hv)).2
    have hivt := intermediate_value_uIcc (f := f) (a := u) (b := x) H.continuous.continuousOn
    constructor <;> by_contra hlt <;> push Not at hlt
    · obtain ⟨v, hv, hva⟩ := hivt (mem_uIcc.2 (Or.inl ⟨hlt, hfx.1.le⟩))
      exact hab.2.2.1 (hva ▸ hint v hv)
    · obtain ⟨v, hv, hva⟩ := hivt (mem_uIcc.2 (Or.inr ⟨hfx.2.le, hlt⟩))
      exact hab.2.2.2 (hva ▸ hint v hv)
  have hend : ∀ e ∈ Icc α β, f e ∉ Z → f e = a ∨ f e = b := by
    intro e he hne
    have h1 : f e ∈ closure (Ioo a b) := by
      refine map_mem_closure H.continuous (s := Ioo α β) ?_ hmaps
      rw [closure_Ioo hαβ.ne]
      exact he
    rw [closure_Ioo hab.1.ne] at h1
    by_contra hcon
    push Not at hcon
    exact hne (hab.2.1 ⟨lt_of_le_of_ne h1.1 (Ne.symm hcon.1), lt_of_le_of_ne h1.2 hcon.2⟩)
  have hαe := hend α (left_mem_Icc.2 hαβ.le) hfα
  have hβe := hend β (right_mem_Icc.2 hαβ.le) hfβ
  refine ⟨a, b, hab, hmaps, ?_⟩
  intro u hu
  have hfu := hmaps u hu
  rcases le_or_gt β D with hβD | hβD
  · have m1 : f α < f u := H.mono ⟨h0α, hαβ.le.trans hβD⟩
      ⟨h0α.trans hu.1.le, hu.2.le.trans hβD⟩ hu.1
    have m2 : f u < f β := H.mono ⟨h0α.trans hu.1.le, hu.2.le.trans hβD⟩
      ⟨h0α.trans hαβ.le, hβD⟩ hu.2
    have ha : f α = a := hαe.resolve_right fun h => by
      rw [h] at m1
      exact lt_asymm m1 hfu.2
    have hb : f β = b := hβe.resolve_left fun h => by
      rw [h] at m2
      exact lt_asymm m2 hfu.1
    have hp : ∀ v ∈ Ioo α β, 0 < f' v := fun v hv =>
      H.pos v (h0α.trans hv.1.le) (hv.2.trans_le hβD)
    rw [abs_of_pos (hp u hu), ← ha, ← hb]
    exact branch_pos hu (fun v _ => H.der v)
      (fun v hv => H.der2 v (h0α.trans_lt hv.1) (hv.2.trans_le hβD).ne)
      H.cont.continuousOn hp
      (fun v hv w hw hvw => H.anti1 v w (h0α.trans_lt hv.1) hvw (hw.2.trans_le hβD)) m1 m2
  · have hDα : D ≤ α := by
      by_contra h
      push Not at h
      exact hD ⟨h, hβD⟩
    have m1 : f u < f α := H.anti hDα (hDα.trans hu.1.le) hu.1
    have m2 : f β < f u := H.anti (hDα.trans hu.1.le) (hDα.trans hαβ.le) hu.2
    have ha : f α = b := hαe.resolve_left fun h => by
      rw [h] at m1
      exact lt_asymm m1 hfu.1
    have hb : f β = a := hβe.resolve_right fun h => by
      rw [h] at m2
      exact lt_asymm m2 hfu.2
    have hp : ∀ v ∈ Ioo α β, f' v < 0 := fun v hv => H.neg v (hDα.trans_lt hv.1)
    have := branch_pos (φ := fun v => -f v) (φ' := fun v => -f' v) (N := N) hu
      (fun v _ => (H.der v).neg)
      (fun v hv => by
        have := (H.der2 v ((H.posD.trans_le hDα).trans hv.1) (hDα.trans_lt hv.1).ne').neg
        exact this.congr_deriv (by ring))
      H.cont.neg.continuousOn (fun v hv => neg_pos.2 (hp v hv))
      (fun v hv w hw hvw => H.anti2 v w (hDα.trans_lt hv.1) hvw)
      (neg_lt_neg m1) (neg_lt_neg m2)
    rw [abs_of_neg (hp u hu), ← ha, ← hb]
    refine this.trans_eq ?_
    unfold rho
    rw [show -f u - -f α = f α - f u by ring, show -f β - -f u = f u - f β by ring, add_comm]

end UMap

/-- Points whose iterates `f^[i] u` for `i < T` lie in `(0, M)` and whose `T`-th iterate lies in
`O` (for `T = 0`, just `O`). -/
private def Zs (f : ℝ → ℝ) (M : ℝ) (O : Set ℝ) : ℕ → Set ℝ
  | 0 => O
  | T + 1 => {u | u ∈ Ioo 0 M ∧ f u ∈ Zs f M O T}

namespace UMap

variable {f f' N : ℝ → ℝ} {D M : ℝ}

private theorem isOpen_Zs (H : UMap f f' N D M) {O : Set ℝ} (hO : IsOpen O) (T : ℕ) :
    IsOpen (Zs f M O T) := by
  induction T with
  | zero => exact hO
  | succ T ih => exact isOpen_Ioo.inter (ih.preimage H.continuous)

private theorem Zs_succ_subset {O : Set ℝ}
    (hback : ∀ x ∈ Icc 0 M, f x ∈ O → x ∈ O) (T : ℕ) : Zs f M O (T + 1) ⊆ Zs f M O T := by
  induction T with
  | zero => exact fun x hx => hback x (Ioo_subset_Icc_self hx.1) hx.2
  | succ T ih => exact fun x hx => ⟨hx.1, ih hx.2⟩

private theorem Zs_subset {O : Set ℝ}
    (hback : ∀ x ∈ Icc 0 M, f x ∈ O → x ∈ O) (T : ℕ) : Zs f M O T ⊆ O := by
  induction T with
  | zero => exact subset_rfl
  | succ T ih => exact (Zs_succ_subset hback T).trans ih

private theorem Zs_iterate {O : Set ℝ} (T : ℕ) : ∀ x ∈ Zs f M O T, f^[T] x ∈ O := by
  induction T with
  | zero => exact fun x hx => hx
  | succ T ih => exact fun x hx => ih (f x) hx.2

private theorem mem_Zs (H : UMap f f' N D M) {O : Set ℝ} (hOM : O ⊆ Ioo 0 M)
    (hback : ∀ x ∈ Icc 0 M, f x ∈ O → x ∈ O) (T : ℕ) :
    ∀ x ∈ Icc 0 M, f^[T] x ∈ O → x ∈ Zs f M O T := by
  induction T with
  | zero => exact fun x _ hx => hx
  | succ T ih =>
    intro x hx hT
    have h1 := ih (f x) (H.mem_Icc hx.1) hT
    exact ⟨hOM (hback x hx (Zs_subset hback T h1)), h1⟩

/-- Iterated form of `UMap.comp_step`. -/
private theorem comp_iter (H : UMap f f' N D M) {O : Set ℝ} (hO : IsOpen O) (hOM : O ⊆ Ioo 0 M)
    (hback : ∀ x ∈ Icc 0 M, f x ∈ O → x ∈ O) (T : ℕ) :
    ∀ α β, IsComp (Zs f M O T) α β → ∃ a b, IsComp O a b ∧
      (∀ u ∈ Ioo α β, f^[T] u ∈ Ioo a b) ∧
      ∀ u ∈ Ioo α β, rho α β u ≤ |deriv (f^[T]) u| * rho a b (f^[T] u) := by
  have hM : M ∉ O := fun h => lt_irrefl _ (hOM h).2
  induction T with
  | zero =>
    intro α β h
    refine ⟨α, β, h, fun u hu => hu, fun u _ => ?_⟩
    simp [Function.iterate_zero]
  | succ T ih =>
    intro α β h
    obtain ⟨a', b', hab', hm', hr'⟩ := H.comp_step (H.isOpen_Zs hO T)
      ((Zs_subset hback T).trans hOM)
      (fun hfM => hM (hback M ⟨H.posM.le, le_rfl⟩ (Zs_subset hback T hfM))) h
    obtain ⟨a, b, hab, hm, hr⟩ := ih a' b' hab'
    refine ⟨a, b, hab, fun u hu => hm (f u) (hm' u hu), fun u hu => ?_⟩
    have hd : deriv (f^[T + 1]) u = deriv (f^[T]) (f u) * f' u := by
      rw [Function.iterate_succ]
      exact (((H.diff_iter T) (f u)).hasDerivAt.comp u (H.der u)).deriv
    rw [hd, abs_mul, Function.iterate_succ_apply]
    calc rho α β u ≤ |f' u| * rho a' b' (f u) := hr' u hu
      _ ≤ |f' u| * (|deriv (f^[T]) (f u)| * rho a b (f^[T] (f u))) :=
        mul_le_mul_of_nonneg_left (hr (f u) (hm' u hu)) (abs_nonneg _)
      _ = _ := by ring

end UMap

/-- A primitive of `rho a b`. -/
private def hcoord (a b x : ℝ) : ℝ := Real.log (x - a) - Real.log (b - x)

private theorem hasDerivAt_hcoord {a b x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (hcoord a b) (rho a b x) x := by
  have h1 := ((hasDerivAt_id x).sub_const a).log (sub_pos.2 hx.1).ne'
  have h2 := ((hasDerivAt_id x).const_sub b).log (sub_pos.2 hx.2).ne'
  refine (h1.sub h2).congr_deriv ?_
  simp only [rho, id]
  ring

private theorem rho_pos {a b x : ℝ} (hx : x ∈ Ioo a b) : 0 < rho a b x :=
  add_pos (one_div_pos.2 (sub_pos.2 hx.1)) (one_div_pos.2 (sub_pos.2 hx.2))

private theorem hcoord_expand {F : ℝ → ℝ} (hF : Differentiable ℝ F) {α β a b ξ ζ : ℝ}
    (hm : ∀ u ∈ Ioo α β, F u ∈ Ioo a b)
    (hr : ∀ u ∈ Ioo α β, rho α β u ≤ |deriv F u| * rho a b (F u))
    (hξ : ξ ∈ Ioo α β) (hζ : ζ ∈ Ioo α β) (h : ξ < ζ) :
    hcoord α β ζ - hcoord α β ξ ≤ |hcoord a b (F ζ) - hcoord a b (F ξ)| := by
  have hsub : Icc ξ ζ ⊆ Ioo α β := fun u hu => ⟨hξ.1.trans_le hu.1, hu.2.trans_lt hζ.2⟩
  have d1 : ∀ u ∈ Icc ξ ζ, HasDerivAt (hcoord α β) (rho α β u) u :=
    fun u hu => hasDerivAt_hcoord (hsub hu)
  have d2 : ∀ u ∈ Icc ξ ζ,
      HasDerivAt (fun u => hcoord a b (F u)) (rho a b (F u) * deriv F u) u :=
    fun u hu => (hasDerivAt_hcoord (hm u (hsub hu))).comp u (hF u).hasDerivAt
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (hcoord α β) (rho α β) h
    (fun u hu => (d1 u hu).continuousAt.continuousWithinAt)
    (fun u hu => d1 u (Ioo_subset_Icc_self hu))
    (fun u => hcoord a b (F u)) (fun u => rho a b (F u) * deriv F u)
    (fun u hu => (d2 u hu).continuousAt.continuousWithinAt)
    (fun u hu => d2 u (Ioo_subset_Icc_self hu))
  have hc' := hsub (Ioo_subset_Icc_self hc)
  have hρ := rho_pos hc'
  have h1 := congrArg abs he
  rw [abs_mul, abs_mul, abs_of_pos hρ, abs_mul, abs_of_pos (rho_pos (hm c hc'))] at h1
  have h2 := mul_le_mul_of_nonneg_left (hr c hc') (abs_nonneg (hcoord α β ζ - hcoord α β ξ))
  have h3 : |hcoord α β ζ - hcoord α β ξ| * rho α β c
      ≤ |hcoord a b (F ζ) - hcoord a b (F ξ)| * rho α β c := by
    rw [h1]
    linarith
  exact (le_abs_self _).trans (le_of_mul_le_mul_right h3 hρ)

private theorem log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ (y - x) / x := by
  rw [← Real.log_div hy.ne' hx.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans_eq ?_
  field_simp

private theorem hcoord_lower {α β ξ ζ : ℝ} (hξ : ξ ∈ Ioo α β) (hζ : ζ ∈ Ioo α β) (h : ξ < ζ) :
    2 * (ζ - ξ) / (β - α) ≤ hcoord α β ζ - hcoord α β ξ := by
  have h1 := log_sub_log_le (sub_pos.2 hζ.1) (sub_pos.2 hξ.1)
  have h2 := log_sub_log_le (sub_pos.2 hξ.2) (sub_pos.2 hζ.2)
  have e1 : (ζ - ξ) / (β - α) ≤ (ζ - ξ) / (ζ - α) :=
    div_le_div_of_nonneg_left (sub_pos.2 h).le (sub_pos.2 hζ.1) (by linarith [hζ.2])
  have e2 : (ζ - ξ) / (β - α) ≤ (ζ - ξ) / (β - ξ) :=
    div_le_div_of_nonneg_left (sub_pos.2 h).le (sub_pos.2 hξ.2) (by linarith [hξ.1])
  have e3 : (ξ - α - (ζ - α)) / (ζ - α) = -((ζ - ξ) / (ζ - α)) := by ring
  have e4 : (β - ζ - (β - ξ)) / (β - ξ) = -((ζ - ξ) / (β - ξ)) := by ring
  rw [e3] at h1
  rw [e4] at h2
  unfold hcoord
  have e5 : 2 * (ζ - ξ) / (β - α) = (ζ - ξ) / (β - α) + (ζ - ξ) / (β - α) := by ring
  rw [e5]
  linarith

private theorem hcoord_upper {a b ε w w' : ℝ} (hε : 0 < ε) (h1 : a + ε ≤ w) (h2 : w ≤ b - ε)
    (h1' : a + ε ≤ w') (h2' : w' ≤ b - ε) :
    |hcoord a b w - hcoord a b w'| ≤ 2 * |w - w'| / ε := by
  have key : ∀ w w' : ℝ, a + ε ≤ w → w ≤ b - ε → a + ε ≤ w' → w' ≤ b - ε →
      hcoord a b w - hcoord a b w' ≤ 2 * |w - w'| / ε := by
    intro w w' h1 h2 h1' h2'
    have g1 := log_sub_log_le (x := w' - a) (y := w - a) (by linarith) (by linarith)
    have g2 := log_sub_log_le (x := b - w) (y := b - w') (by linarith) (by linarith)
    have g3 : (w - a - (w' - a)) / (w' - a) ≤ |w - w'| / ε := by
      refine div_le_div₀ (abs_nonneg _) ?_ hε (by linarith)
      rw [show w - a - (w' - a) = w - w' by ring]
      exact le_abs_self _
    have g4 : (b - w' - (b - w)) / (b - w) ≤ |w - w'| / ε := by
      refine div_le_div₀ (abs_nonneg _) ?_ hε (by linarith)
      rw [show b - w' - (b - w) = w - w' by ring]
      exact le_abs_self _
    unfold hcoord
    have e5 : 2 * |w - w'| / ε = |w - w'| / ε + |w - w'| / ε := by ring
    rw [e5]
    linarith
  rw [abs_le]
  constructor
  · have := key w' w h1' h2' h1 h2
    rw [abs_sub_comm] at this
    linarith
  · exact key w w' h1 h2 h1' h2'

/-- A set `O` whose preimage keeps a definite distance from the complement of `O`. -/
private structure Gap (f : ℝ → ℝ) (M : ℝ) (O : Set ℝ) (ε : ℝ) : Prop where
  op : IsOpen O
  sub : O ⊆ Ioo 0 M
  pos : 0 < ε
  gap : ∀ w ∈ Icc 0 M, f w ∈ O → ∀ y ∈ Icc 0 M, y ∉ O → ε ≤ |w - y|

namespace Gap

variable {f f' N : ℝ → ℝ} {D M : ℝ} {O : Set ℝ} {ε : ℝ}

private theorem back (G : Gap f M O ε) : ∀ x ∈ Icc 0 M, f x ∈ O → x ∈ O := by
  intro x hx hfx
  by_contra h
  have := G.gap x hx hfx x hx h
  rw [sub_self, abs_zero] at this
  exact absurd G.pos (not_lt.2 this)

private theorem margin (G : Gap f M O ε) {a b w : ℝ} (hC : IsComp O a b) (hw : w ∈ Ioo a b)
    (hfw : f w ∈ O) : a + ε ≤ w ∧ w ≤ b - ε := by
  obtain ⟨h0, h1⟩ := (Ioo_subset_Ioo_iff hC.1).1 (hC.2.1.trans G.sub)
  have hw' : w ∈ Icc 0 M := ⟨h0.trans hw.1.le, hw.2.le.trans h1⟩
  have g1 := G.gap w hw' hfw a ⟨h0, hC.1.le.trans h1⟩ hC.2.2.1
  have g2 := G.gap w hw' hfw b ⟨h0.trans hC.1.le, h1⟩ hC.2.2.2
  rw [abs_of_pos (sub_pos.2 hw.1)] at g1
  rw [abs_of_neg (sub_neg.2 hw.2)] at g2
  constructor <;> linarith

private theorem comp_facts (G : Gap f M O ε) (H : UMap f f' N D M) {T : ℕ} {α β : ℝ}
    (hC : IsComp (Zs f M O T) α β) :
    (∀ ξ ∈ Ioo α β ∩ Zs f M O (T + 1), ∀ ζ ∈ Ioo α β ∩ Zs f M O (T + 1),
      ε / (β - α) * |ξ - ζ| ≤ |f^[T] ξ - f^[T] ζ| ∧
      |ξ - ζ| ≤ (1 - Real.exp (-(2 * M / ε))) * (β - α)) ∧
    ∀ ξ ∈ Ioo α β ∩ Zs f M O (T + 1), ε / (β - α) ≤ |deriv (f^[T]) ξ| := by
  obtain ⟨a, b, hab, hm, hr⟩ := H.comp_iter G.op G.sub G.back T α β hC
  have hαβ : 0 < β - α := sub_pos.2 hC.1
  have hε := G.pos
  have hmar : ∀ ξ ∈ Ioo α β ∩ Zs f M O (T + 1), a + ε ≤ f^[T] ξ ∧ f^[T] ξ ≤ b - ε := by
    intro ξ hξ
    refine G.margin hab (hm ξ hξ.1) ?_
    have := UMap.Zs_iterate (T + 1) ξ hξ.2
    rwa [Function.iterate_succ_apply'] at this
  have hIcc : ∀ ξ ∈ Ioo α β ∩ Zs f M O (T + 1), f^[T] ξ ∈ Icc 0 M := fun ξ hξ =>
    Ioo_subset_Icc_self (G.sub (hab.2.1 (hm ξ hξ.1)))
  have key : ∀ ξ ∈ Ioo α β ∩ Zs f M O (T + 1), ∀ ζ ∈ Ioo α β ∩ Zs f M O (T + 1), ξ < ζ →
      ε / (β - α) * |ξ - ζ| ≤ |f^[T] ξ - f^[T] ζ| ∧
      |ξ - ζ| ≤ (1 - Real.exp (-(2 * M / ε))) * (β - α) := by
    intro ξ hξ ζ hζ h
    have h1 := hcoord_expand (H.diff_iter T) hm hr hξ.1 hζ.1 h
    have h2 := hcoord_upper hε (hmar ζ hζ).1 (hmar ζ hζ).2 (hmar ξ hξ).1 (hmar ξ hξ).2
    have h3 := hcoord_lower hξ.1 hζ.1 h
    have habs : |ξ - ζ| = ζ - ξ := by rw [abs_of_neg (sub_neg.2 h)]; ring
    rw [habs]
    constructor
    · have h4 := h3.trans (h1.trans h2)
      rw [div_le_div_iff₀ hαβ hε] at h4
      rw [abs_sub_comm, div_mul_eq_mul_div, div_le_iff₀ hαβ]
      linarith
    · have h5 : |f^[T] ζ - f^[T] ξ| ≤ M := by
        have a1 := hIcc ζ hζ
        have a2 := hIcc ξ hξ
        rw [abs_le]
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      have h6 : hcoord α β ζ - hcoord α β ξ ≤ 2 * M / ε := by
        refine (h1.trans h2).trans ?_
        gcongr
      have p1 : 0 < ξ - α := sub_pos.2 hξ.1.1
      have p2 : 0 < ζ - α := sub_pos.2 hζ.1.1
      have p3 : 0 < β - ξ := sub_pos.2 hξ.1.2
      have p4 : 0 < β - ζ := sub_pos.2 hζ.1.2
      have l1 : Real.log (ξ - α) ≤ Real.log (ζ - α) := Real.log_le_log p1 (by linarith)
      have l2 : Real.log (β - ζ) ≤ Real.log (β - ξ) := Real.log_le_log p4 (by linarith)
      unfold hcoord at h6
      have q : ∀ x y : ℝ, 0 < x → 0 < y → Real.log y - Real.log x ≤ 2 * M / ε →
          Real.exp (-(2 * M / ε)) * y ≤ x := by
        intro x y hx hy hxy
        have : Real.log y + -(2 * M / ε) ≤ Real.log x := by linarith
        have := Real.exp_le_exp.2 this
        rw [Real.exp_add, Real.exp_log hx, Real.exp_log hy] at this
        linarith
      have q1 := q _ _ p1 p2 (by linarith)
      have q2 := q _ _ p4 p3 (by linarith)
      have q3 := mul_pos (Real.exp_pos (-(2 * M / ε))) (sub_pos.2 h)
      nlinarith
  constructor
  · intro ξ hξ ζ hζ
    rcases lt_trichotomy ξ ζ with h | h | h
    · exact key ξ hξ ζ hζ h
    · subst h
      simp only [sub_self, abs_zero, mul_zero, le_refl, true_and]
      have hM : 0 < M := H.posM
      have : Real.exp (-(2 * M / ε)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 < 2 * M / ε := by positivity
        linarith)
      exact mul_nonneg (by linarith) hαβ.le
    · have := key ζ hζ ξ hξ h
      rwa [abs_sub_comm ζ ξ, abs_sub_comm (f^[T] ζ)] at this
  · intro ξ hξ
    have h1 := hr ξ hξ.1
    obtain ⟨m1, m2⟩ := hmar ξ hξ
    have h2 : rho a b (f^[T] ξ) ≤ 2 / ε := by
      have e1 : 1 / (f^[T] ξ - a) ≤ 1 / ε := one_div_le_one_div_of_le hε (by linarith)
      have e2 : 1 / (b - f^[T] ξ) ≤ 1 / ε := one_div_le_one_div_of_le hε (by linarith)
      unfold rho
      rw [show 2 / ε = 1 / ε + 1 / ε by ring]
      linarith
    have h3 : 2 / (β - α) ≤ rho α β ξ := by
      have e1 : 1 / (β - α) ≤ 1 / (ξ - α) :=
        one_div_le_one_div_of_le (sub_pos.2 hξ.1.1) (by linarith [hξ.1.2])
      have e2 : 1 / (β - α) ≤ 1 / (β - ξ) :=
        one_div_le_one_div_of_le (sub_pos.2 hξ.1.2) (by linarith [hξ.1.1])
      unfold rho
      rw [show 2 / (β - α) = 1 / (β - α) + 1 / (β - α) by ring]
      linarith
    have h4 := (h3.trans h1).trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    rw [mul_div_assoc', div_le_div_iff₀ hαβ hε] at h4
    rw [div_le_iff₀ hαβ]
    linarith

end Gap

/-- The connected components of an open set, as pairs of endpoints. -/
private def comps (Z : Set ℝ) : Set (ℝ × ℝ) := {c | IsComp Z c.1 c.2}

private theorem comps_disjoint (Z : Set ℝ) :
    Pairwise (Function.onFun Disjoint fun c : comps Z => Ioo c.1.1 c.1.2) := by
  intro c c' hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  have := comp_unique c.2 c'.2 hx hx'
  exact hne (Subtype.ext (Prod.ext this.1 this.2))

private theorem comps_countable (Z : Set ℝ) : Countable (comps Z) := by
  refine Set.countable_coe_iff.1 ?_ |>.to_subtype
  have h : (comps Z).PairwiseDisjoint fun c => Ioo c.1 c.2 := by
    intro c hc c' hc' hne
    exact comps_disjoint Z (i := ⟨c, hc⟩) (j := ⟨c', hc'⟩) fun h => hne (congrArg Subtype.val h)
  exact h.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun c hc => nonempty_Ioo.2 hc.1)

private theorem iUnion_comps {Z : Set ℝ} (hZ : IsOpen Z) {L R : ℝ} (hb : Z ⊆ Ioo L R) :
    ⋃ c : comps Z, Ioo c.1.1 c.1.2 = Z := by
  apply subset_antisymm
  · exact iUnion_subset fun c => c.2.2.1
  · intro x hx
    obtain ⟨a, b, hab, hxab⟩ := exists_comp hZ hb hx
    exact mem_iUnion.2 ⟨⟨(a, b), hab⟩, hxab⟩

private theorem tsum_comps {Z : Set ℝ} (hZ : IsOpen Z) {L R : ℝ} (hb : Z ⊆ Ioo L R) :
    ∑' c : comps Z, ENNReal.ofReal (c.1.2 - c.1.1) = volume Z := by
  have := comps_countable Z
  conv_rhs => rw [← iUnion_comps hZ hb]
  rw [measure_iUnion (comps_disjoint Z) fun _ => measurableSet_Ioo]
  simp [Real.volume_Ioo]

namespace Gap

variable {f f' N : ℝ → ℝ} {D M : ℝ} {O : Set ℝ} {ε : ℝ}

private theorem volume_Zs_succ (G : Gap f M O ε) (H : UMap f f' N D M) (T : ℕ) :
    volume (Zs f M O (T + 1)) ≤
      ENNReal.ofReal (1 - Real.exp (-(2 * M / ε))) * volume (Zs f M O T) := by
  have hb : Zs f M O T ⊆ Ioo 0 M := (UMap.Zs_subset G.back T).trans G.sub
  have := comps_countable (Zs f M O T)
  have hθ : 0 ≤ 1 - Real.exp (-(2 * M / ε)) := by
    have hM := H.posM
    have hε := G.pos
    have : Real.exp (-(2 * M / ε)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 < 2 * M / ε := by positivity
      linarith)
    linarith
  calc volume (Zs f M O (T + 1))
      ≤ volume (⋃ c : comps (Zs f M O T), Ioo c.1.1 c.1.2 ∩ Zs f M O (T + 1)) := by
        apply measure_mono
        intro x hx
        have hx' := UMap.Zs_succ_subset G.back T hx
        rw [← iUnion_comps (H.isOpen_Zs G.op T) hb] at hx'
        obtain ⟨c, hc⟩ := mem_iUnion.1 hx'
        exact mem_iUnion.2 ⟨c, hc, hx⟩
    _ ≤ ∑' c : comps (Zs f M O T), volume (Ioo c.1.1 c.1.2 ∩ Zs f M O (T + 1)) :=
        measure_iUnion_le _
    _ ≤ ∑' c : comps (Zs f M O T),
          ENNReal.ofReal (1 - Real.exp (-(2 * M / ε))) * ENNReal.ofReal (c.1.2 - c.1.1) := by
        refine tsum_le_tsum fun c => (Real.volume_le_diam _).trans ?_
        refine Metric.ediam_le fun x hx y hy => ?_
        rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul hθ]
        exact ENNReal.ofReal_le_ofReal (((G.comp_facts H c.2).1 x hx y hy).2)
    _ = _ := by rw [ENNReal.tsum_mul_left, tsum_comps (H.isOpen_Zs G.op T) hb]

private theorem tendsto_volume_Zs (G : Gap f M O ε) (H : UMap f f' N D M) :
    Tendsto (fun T => volume (Zs f M O T)) atTop (𝓝 0) := by
  have hθ : ENNReal.ofReal (1 - Real.exp (-(2 * M / ε))) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    linarith [Real.exp_pos (-(2 * M / ε))]
  have hle : ∀ T, volume (Zs f M O T) ≤
      ENNReal.ofReal (1 - Real.exp (-(2 * M / ε))) ^ T * volume (Zs f M O 0) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      refine (G.volume_Zs_succ H T).trans ?_
      rw [pow_succ', mul_assoc]
      gcongr
  have hfin : volume (Zs f M O 0) ≠ ⊤ :=
    ((measure_mono G.sub).trans_lt (by simp [Real.volume_Ioo])).ne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
  have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ)
    (Or.inr hfin)
  simpa using this

/-- For large `T` the points that stay in `O` for `T + 1` steps are covered by countably many
pieces on which `f^[T]` expands distances by factors whose reciprocals have a small sum. -/
private theorem expansion (G : Gap f M O ε) (H : UMap f f' N D M) {θ : ENNReal} (hθ : 0 < θ) :
    ∀ᶠ T in atTop, ∃ (ι : Type) (_ : Countable ι) (C : ι → Set ℝ) (Λ : ι → ℝ),
      (∀ i, 0 < Λ i) ∧ (∀ x ∈ Zs f M O (T + 1), ∃ i, x ∈ C i) ∧
      (∀ i, ∀ x ∈ C i ∩ Zs f M O (T + 1), ∀ y ∈ C i ∩ Zs f M O (T + 1),
        Λ i * |x - y| ≤ |f^[T] x - f^[T] y|) ∧
      (∀ i, ∀ x ∈ C i ∩ Zs f M O (T + 1), Λ i ≤ |deriv (f^[T]) x|) ∧
      ∑' i, ENNReal.ofReal (1 / Λ i) ≤ θ := by
  have hε := G.pos
  have h1 : Tendsto (fun T => ENNReal.ofReal (1 / ε) * volume (Zs f M O T)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (G.tendsto_volume_Zs H)
      (Or.inr (ENNReal.ofReal_ne_top (r := 1 / ε)))
    simpa using this
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h1) θ hθ] with T hT
  have hb : Zs f M O T ⊆ Ioo 0 M := (UMap.Zs_subset G.back T).trans G.sub
  refine ⟨comps (Zs f M O T), comps_countable _, fun c => Ioo c.1.1 c.1.2,
    fun c => ε / (c.1.2 - c.1.1), fun c => div_pos hε (sub_pos.2 c.2.1), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' := UMap.Zs_succ_subset G.back T hx
    rw [← iUnion_comps (H.isOpen_Zs G.op T) hb] at hx'
    exact mem_iUnion.1 hx'
  · exact fun c x hx y hy => ((G.comp_facts H c.2).1 x hx y hy).1
  · exact fun c x hx => (G.comp_facts H c.2).2 x hx
  · refine le_trans (le_of_eq ?_) hT
    rw [← tsum_comps (H.isOpen_Zs G.op T) hb, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp

end Gap

namespace UMap

variable {f f' N : ℝ → ℝ} {D M : ℝ}

/-- The critical orbit accumulates at every attracting positive cycle. -/
private theorem critical_orbit_near (H : UMap f f' N D M) {n : ℕ} {p : ℝ}
    (hp : p ≤ M) (hper : f^[n] p = p) (hpos : ∀ i, 0 < f^[i] p)
    (hs : |deriv (f^[n]) p| < 1) :
    ∃ i, f^[i] p ∈ closure (range fun j => f^[j + 1] D) := by
  by_contra hcon
  push Not at hcon
  have hpI : p ∈ Icc 0 M := ⟨(hpos 0).le, hp⟩
  have hMS : M ∈ closure (range fun j => f^[j + 1] D) := subset_closure ⟨0, H.max⟩
  have hSf : ∀ x ∈ closure (range fun j => f^[j + 1] D),
      f x ∈ closure (range fun j => f^[j + 1] D) := by
    intro x hx
    refine map_mem_closure H.continuous hx ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨j + 1, Function.iterate_succ_apply' f (j + 1) D⟩
  obtain ⟨O, hOdef⟩ : ∃ O, O = Ioo 0 M \ closure (range fun j => f^[j + 1] D) := ⟨_, rfl⟩
  have hO : IsOpen O := hOdef ▸ isOpen_Ioo.sdiff isClosed_closure
  have hOM : O ⊆ Ioo 0 M := hOdef ▸ sdiff_subset
  have hback : ∀ x ∈ Icc 0 M, f x ∈ O → x ∈ O := by
    intro x hx hfx
    rw [hOdef] at hfx ⊢
    have hxS : x ∉ closure (range fun j => f^[j + 1] D) := fun h => hfx.2 (hSf x h)
    refine ⟨⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hxS⟩
    · rintro rfl
      rw [H.zero] at hfx
      exact lt_irrefl _ hfx.1.1
    · rintro rfl
      exact hxS hMS
  have hpO : ∀ i, f^[i] p ∈ O := by
    intro i
    rw [hOdef]
    refine ⟨⟨hpos i, lt_of_le_of_ne (H.iter_mem hpI i).2 fun h => hcon i (h ▸ hMS)⟩, hcon i⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO p (hpO 0)
  have hM := H.posM
  have hbound : ∀ m : ℕ, 1 / M ≤ |deriv (f^[n]) p| ^ m * (2 / ε) := by
    intro m
    have hpZ : p ∈ Zs f M O (n * m) := H.mem_Zs hOM hback _ p hpI (hpO _)
    obtain ⟨α, β, hC, hpC⟩ := exists_comp (H.isOpen_Zs hO (n * m))
      ((Zs_subset hback _).trans hOM) hpZ
    obtain ⟨a, b, hab, hm, hr⟩ := H.comp_iter hO hOM hback (n * m) α β hC
    obtain ⟨h0α, hβM⟩ := (Ioo_subset_Ioo_iff hC.1).1 (hC.2.1.trans
      ((Zs_subset hback _).trans hOM))
    have hit : f^[n * m] p = p := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hper m
    have hd : deriv (f^[n * m]) p = deriv (f^[n]) p ^ m := by
      rw [Function.iterate_mul]
      exact (HasDerivAt.iterate p ((H.diff_iter n) p).hasDerivAt hper m).deriv
    have h1 := hr p hpC
    have h2 := hm p hpC
    rw [hit] at h1 h2
    rw [hd, abs_pow] at h1
    have hfar : ∀ y, y ∉ O → ε ≤ |y - p| := by
      intro y hy
      by_contra h
      push Not at h
      exact hy (hball (by rwa [Metric.mem_ball, Real.dist_eq]))
    have ha := hfar a hab.2.2.1
    have hb := hfar b hab.2.2.2
    rw [abs_of_neg (sub_neg.2 h2.1)] at ha
    rw [abs_of_pos (sub_pos.2 h2.2)] at hb
    have h3 : rho a b p ≤ 2 / ε := by
      have e1 : 1 / (p - a) ≤ 1 / ε := one_div_le_one_div_of_le hε (by linarith)
      have e2 : 1 / (b - p) ≤ 1 / ε := one_div_le_one_div_of_le hε (by linarith)
      unfold rho
      rw [show 2 / ε = 1 / ε + 1 / ε by ring]
      linarith
    have h4 : 1 / M ≤ rho α β p := by
      have e1 : 1 / M ≤ 1 / (p - α) :=
        one_div_le_one_div_of_le (sub_pos.2 hpC.1) (by linarith)
      have e2 : 0 < 1 / (β - p) := one_div_pos.2 (sub_pos.2 hpC.2)
      unfold rho
      linarith
    exact (h4.trans h1).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * M) by positivity) hs
  have h5 := hbound m
  have h6 : |deriv (f^[n]) p| ^ m * (2 / ε) < ε / (2 * M) * (2 / ε) :=
    mul_lt_mul_of_pos_right hm (by positivity)
  have h7 : ε / (2 * M) * (2 / ε) = 1 / M := by field_simp
  linarith

private theorem deriv_iter (H : UMap f f' N D M) (n : ℕ) (x : ℝ) :
    deriv (f^[n]) x = ∏ i ∈ Finset.range n, f' (f^[i] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Function.iterate_succ']
    rw [((H.der (f^[n] x)).comp x ((H.diff_iter n) x).hasDerivAt).deriv, mul_comm]

private theorem continuous_deriv_iter (H : UMap f f' N D M) (n : ℕ) :
    Continuous (deriv (f^[n])) := by
  have : deriv (f^[n]) = fun x => ∏ i ∈ Finset.range n, f' (f^[i] x) :=
    funext (H.deriv_iter n)
  rw [this]
  exact continuous_finsetProd _ fun i _ => H.cont.comp (H.continuous.iterate i)

private theorem deriv_cycle (H : UMap f f' N D M) {n : ℕ} {p : ℝ} (hper : f^[n] p = p) (i : ℕ) :
    deriv (f^[n]) (f^[i] p) = deriv (f^[n]) p := by
  have step : ∀ x, f^[n] x = x → deriv (f^[n]) (f x) = deriv (f^[n]) x := by
    intro x hx
    rw [H.deriv_iter, H.deriv_iter]
    have h1 := Finset.prod_range_succ' (fun i => f' (f^[i] x)) n
    rw [Finset.prod_range_succ, hx] at h1
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at h1
    rcases eq_or_ne (f' x) 0 with h0 | h0
    · rcases n with _ | n
      · simp
      · rw [Finset.prod_eq_zero (Finset.self_mem_range_succ n)
          (by rw [← Function.iterate_succ_apply, hx, h0]),
          Finset.prod_eq_zero (Finset.mem_range.2 n.succ_pos) (by simpa using h0)]
    · exact (mul_right_cancel₀ h0 h1).symm
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', step, ih]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]

private theorem lip_near (H : UMap f f' N D M) (n : ℕ) {c κ : ℝ} (h : |deriv (f^[n]) c| < κ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y, |x - c| ≤ δ → |y - c| ≤ δ →
      |f^[n] x - f^[n] y| ≤ κ * |x - y| := by
  have h1 : ∀ᶠ u in 𝓝 c, |deriv (f^[n]) u| < κ :=
    ((H.continuous_deriv_iter n).abs.tendsto c).eventually_lt_const h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ x y hx hy
  have hx' : x ∈ Metric.ball c r := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hx.trans_lt hδ.2
  have hy' : y ∈ Metric.ball c r := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hy.trans_lt hδ.2
  exact (convex_ball c r).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (H.diff_iter n) u) (fun u hu => (hball u hu).le) hy' hx'

end UMap

/-- A finite forward-invariant set of attracting `n`-periodic points that contains `0`. -/
private structure Att (f : ℝ → ℝ) (M : ℝ) (n : ℕ) (Cy : Finset ℝ) : Prop where
  npos : 1 ≤ n
  zero_mem : (0 : ℝ) ∈ Cy
  mem : ∀ c ∈ Cy, c ∈ Icc 0 M
  fix : ∀ c ∈ Cy, f^[n] c = c
  map : ∀ c ∈ Cy, f c ∈ Cy
  stab : ∀ c ∈ Cy, |deriv (f^[n]) c| < 1

/-- An approximate orbit of `f` in `[0, M]` with one-step error at most `η`. -/
private def Pseudo (f : ℝ → ℝ) (M η : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ t, u t ∈ Icc 0 M ∧ |u (t + 1) - f (u t)| ≤ η

private theorem Pseudo.mono {f : ℝ → ℝ} {M η η' : ℝ} {u : ℕ → ℝ} (h : Pseudo f M η u)
    (hη : η ≤ η') : Pseudo f M η' u := fun t => ⟨(h t).1, (h t).2.trans hη⟩

private theorem unif_cont {f : ℝ → ℝ} (hf : Continuous f) (M : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ r > 0, ∀ x ∈ Icc 0 M, ∀ y ∈ Icc 0 M, |x - y| < r → |f x - f y| < ζ :=
  Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) ζ hζ

private theorem pseudo_close {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M) (j : ℕ) :
    ∀ ζ > 0, ∃ η > 0, ∀ u, Pseudo f M η u → ∀ t, |u (t + j) - f^[j] (u t)| < ζ := by
  induction j with
  | zero =>
    intro ζ hζ
    exact ⟨1, one_pos, fun u _ t => by simpa using hζ⟩
  | succ j ih =>
    intro ζ hζ
    obtain ⟨r, hr, hrf⟩ := unif_cont H.continuous M (half_pos hζ)
    obtain ⟨η, hη, hu⟩ := ih r hr
    refine ⟨min η (ζ / 2), lt_min hη (half_pos hζ), fun u hP t => ?_⟩
    have h1 := hu u (hP.mono (min_le_left _ _)) t
    have h2 := hrf _ (hP (t + j)).1 _ (H.iter_mem (hP t).1 j) h1
    have h3 := (hP (t + j)).2.trans (min_le_right _ _)
    rw [Function.iterate_succ_apply', ← add_assoc]
    calc |u (t + j + 1) - f (f^[j] (u t))|
        ≤ |u (t + j + 1) - f (u (t + j))| + |f (u (t + j)) - f (f^[j] (u t))| :=
          abs_sub_le _ _ _
      _ < ζ := by linarith

private theorem trap_margin {f : ℝ → ℝ} (hf : Continuous f) (M : ℝ) {W₀ W₁ : Set ℝ}
    (h0 : IsOpen W₀) (h1 : IsClosed W₁) (hW : ∀ x ∈ W₁, f x ∈ W₀) :
    ∃ r > 0, ∀ x ∈ Icc 0 M, x ∈ W₁ → ∀ y, |y - f x| < r → y ∈ W₀ := by
  have hK : IsCompact (f '' (Icc 0 M ∩ W₁)) := (isCompact_Icc.inter_right h1).image hf
  obtain ⟨r, hr, hsub⟩ := hK.exists_thickening_subset_open h0
    (by rintro _ ⟨x, hx, rfl⟩; exact hW x hx.2)
  refine ⟨r, hr, fun x hx hxW y hy => hsub ?_⟩
  exact Metric.mem_thickening_iff.2 ⟨f x, ⟨x, ⟨hx, hxW⟩, rfl⟩, by rwa [Real.dist_eq]⟩

/-- A trapping neighbourhood `W₁` of the attractor that contains the critical point: approximate
orbits meeting it are captured near the attractor, the others are controlled by `Zs`. -/
private theorem exists_trap {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M) {n : ℕ}
    {Cy : Finset ℝ} (A : Att f M n Cy)
    (hcrit : ∃ c ∈ Cy, c ∈ closure (range fun j => f^[j + 1] D)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ κ ε : ℝ, ∃ W₁ : Set ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 < κ ∧ κ < 1 ∧
      (∀ c ∈ Cy, ∀ x y, |x - c| ≤ δ → |y - c| ≤ δ → |f^[n] x - f^[n] y| ≤ κ * |x - y|) ∧
      IsClosed W₁ ∧ Gap f M (Ioo 0 M \ W₁) ε ∧
      (∃ η > 0, ∀ u, Pseudo f M η u → (∃ t, u t ∈ W₁) →
        ∃ t₀, ∀ t ≥ t₀, ∃ c ∈ Cy, |u t - c| ≤ δ) ∧
      ∀ T, ∃ η > 0, ∀ u, Pseudo f M η u → (∀ t, u t ∉ W₁) →
        u 0 ∈ Zs f M (Ioo 0 M \ W₁) (T + 1) := by
  have hn := A.npos
  -- a uniform contraction factor and radius
  obtain ⟨κ, hκ0, hκ1, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ c ∈ Cy, |deriv (f^[n]) c| < κ := by
    have h1 : ∀ᶠ κ in 𝓝[<] (1 : ℝ), ∀ c ∈ Cy, |deriv (f^[n]) c| < κ :=
      (Filter.eventually_all_finset Cy).2 fun c hc =>
        eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (A.stab c hc))
    have h2 : ∀ᶠ κ in 𝓝[<] (1 : ℝ), 0 < κ :=
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
    obtain ⟨κ, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨κ, h4, h5, h3⟩
  obtain ⟨δ, hδ, hδ0, hδδ₀⟩ : ∃ δ : ℝ, (∀ c ∈ Cy, ∀ x y, |x - c| ≤ δ → |y - c| ≤ δ →
      |f^[n] x - f^[n] y| ≤ κ * |x - y|) ∧ 0 < δ ∧ δ ≤ δ₀ := by
    have h1 := (Filter.eventually_all_finset Cy).2 fun c hc => H.lip_near n (hκ c hc)
    obtain ⟨δ, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT hδ₀)).exists
    exact ⟨δ, h2, h3.1, h3.2⟩
  obtain ⟨s, hs0, hs1, hsκ⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ κ < s ^ (n - 1) := by
    have h1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), κ < s ^ (n - 1) := by
      have : Tendsto (fun s : ℝ => s ^ (n - 1)) (𝓝 1) (𝓝 (1 ^ (n - 1))) :=
        (continuous_pow (n - 1)).tendsto 1
      rw [one_pow] at this
      exact eventually_nhdsWithin_of_eventually_nhds (this.eventually_const_lt hκ1)
    have h2 : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s :=
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
    obtain ⟨s, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨s, h4, h5, h3⟩
  -- the trapping region around the attractor
  let V₀ : Set ℝ := ⋃ c ∈ Cy, ⋂ l ∈ Finset.range n, {x | |f^[l] x - f^[l] c| < δ * s ^ l}
  let V₁ : Set ℝ := ⋃ c ∈ Cy, ⋂ l ∈ Finset.range n, {x | |f^[l] x - f^[l] c| ≤ δ * s ^ l}
  have hcit : ∀ l, Continuous (f^[l]) := fun l => H.continuous.iterate l
  have hV₀ : IsOpen V₀ := isOpen_biUnion fun c _ => isOpen_biInter_finset fun l _ =>
    isOpen_lt (((hcit l).sub continuous_const).abs) continuous_const
  have hV₁ : IsClosed V₁ := Set.Finite.isClosed_biUnion Cy.finite_toSet fun c _ =>
    isClosed_biInter fun l _ => isClosed_le (((hcit l).sub continuous_const).abs) continuous_const
  have hmem₀ : ∀ x, x ∈ V₀ ↔ ∃ c ∈ Cy, ∀ l < n, |f^[l] x - f^[l] c| < δ * s ^ l := by
    intro x
    simp [V₀]
  have hmem₁ : ∀ x, x ∈ V₁ ↔ ∃ c ∈ Cy, ∀ l < n, |f^[l] x - f^[l] c| ≤ δ * s ^ l := by
    intro x
    simp [V₁]
  have hV01 : V₀ ⊆ V₁ := by
    intro x hx
    obtain ⟨c, hc, h⟩ := (hmem₀ x).1 hx
    exact (hmem₁ x).2 ⟨c, hc, fun l hl => (h l hl).le⟩
  have hfV : ∀ x ∈ V₁, f x ∈ V₀ := by
    intro x hx
    obtain ⟨c, hc, h⟩ := (hmem₁ x).1 hx
    refine (hmem₀ _).2 ⟨f c, A.map c hc, fun l hl => ?_⟩
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
    rcases Nat.lt_or_ge (l + 1) n with h' | h'
    · refine (h (l + 1) h').trans_lt ?_
      rw [pow_succ]
      have : 0 < δ * s ^ l := by positivity
      nlinarith
    · obtain rfl : n = l + 1 := by omega
      have h0 : |x - c| ≤ δ := by simpa using h 0 (by omega)
      have h1 := hδ c hc x c h0 (by simpa using hδ0.le)
      refine h1.trans_lt ?_
      rw [Nat.add_sub_cancel] at hsκ
      calc κ * |x - c| ≤ κ * δ := mul_le_mul_of_nonneg_left h0 hκ0.le
        _ < δ * s ^ l := by nlinarith
  have hCV : ∀ c ∈ Cy, c ∈ V₀ := by
    intro c hc
    refine (hmem₀ c).2 ⟨c, hc, fun l _ => ?_⟩
    rw [sub_self, abs_zero]
    positivity
  have hVδ : ∀ x ∈ V₀, ∃ c ∈ Cy, |x - c| ≤ δ := by
    intro x hx
    obtain ⟨c, hc, h⟩ := (hmem₀ x).1 hx
    exact ⟨c, hc, by simpa using (h 0 (by omega)).le⟩
  -- pull it back until it contains the critical point
  obtain ⟨L, hL⟩ : ∃ L, f^[L] D ∈ V₀ := by
    obtain ⟨c, hc, hcl⟩ := hcrit
    obtain ⟨_, hy, j, rfl⟩ := mem_closure_iff.1 hcl V₀ hV₀ (hCV c hc)
    exact ⟨j + 1, hy⟩
  have hW₀ : IsOpen (f^[L] ⁻¹' V₀) := hV₀.preimage (hcit L)
  have hW₁ : IsClosed (f^[L] ⁻¹' V₁) := hV₁.preimage (hcit L)
  have hW01 : f^[L] ⁻¹' V₀ ⊆ f^[L] ⁻¹' V₁ := preimage_mono hV01
  have hfW : ∀ x ∈ f^[L] ⁻¹' V₁, f x ∈ f^[L] ⁻¹' V₀ := by
    intro x hx
    rw [mem_preimage, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hfV _ hx
  have h0W : (0 : ℝ) ∈ f^[L] ⁻¹' V₁ := by
    rw [mem_preimage, Function.iterate_fixed H.zero]
    exact hV01 (hCV 0 A.zero_mem)
  have hMW : M ∈ f^[L] ⁻¹' V₁ := by
    rw [← H.max]
    exact hW01 (hfW D (hW01 hL))
  obtain ⟨rV, hrV, hrV'⟩ := trap_margin H.continuous M hV₀ hV₁ hfV
  obtain ⟨rW, hrW, hrW'⟩ := trap_margin H.continuous M hW₀ hW₁ hfW
  have hOW : ∀ y ∈ Icc 0 M, y ∉ Ioo 0 M \ f^[L] ⁻¹' V₁ → y ∈ f^[L] ⁻¹' V₁ := by
    intro y hy hyO
    by_contra h
    refine hyO ⟨⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, h⟩
    · rintro rfl
      exact h h0W
    · rintro rfl
      exact h hMW
  obtain ⟨ε, hε, hεf⟩ := unif_cont H.continuous M hrW
  have hG : Gap f M (Ioo 0 M \ f^[L] ⁻¹' V₁) ε := by
    refine ⟨isOpen_Ioo.sdiff hW₁, sdiff_subset, hε, ?_⟩
    intro w hw hfw y hy hyO
    by_contra h
    push Not at h
    exact hfw.2 (hW01 (hrW' y hy (hOW y hy hyO) _ (hεf w hw y hy h)))
  refine ⟨δ, κ, ε, f^[L] ⁻¹' V₁, hδ0, hδδ₀, hκ0, hκ1, hδ, hW₁, hG, ?_, ?_⟩
  · obtain ⟨η, hη, hηc⟩ := pseudo_close H (L + 1) rV hrV
    refine ⟨min η (rV / 2), lt_min hη (half_pos hrV), fun u hP ⟨t, ht⟩ => ⟨t + (L + 1), ?_⟩⟩
    have hbase : u (t + (L + 1)) ∈ V₀ := by
      have h1 := hηc u (hP.mono (min_le_left _ _)) t
      rw [Function.iterate_succ_apply'] at h1
      exact hrV' _ (H.iter_mem (hP t).1 L) ht _ h1
    intro t' ht'
    apply hVδ
    induction t', ht' using Nat.le_induction with
    | base => exact hbase
    | succ t' _ ih =>
      refine hrV' _ (hP t').1 (hV01 ih) _ ?_
      have := (hP t').2.trans (min_le_right _ _)
      linarith
  · intro T
    obtain ⟨η, hη, hηc⟩ := pseudo_close H (T + 2) rW hrW
    refine ⟨η, hη, fun u hP hu => ?_⟩
    refine H.mem_Zs hG.sub hG.back (T + 1) _ (hP 0).1 ?_
    by_contra h
    have h1 := hOW _ (H.iter_mem (hP 0).1 (T + 1)) h
    have h2 := hηc u hP 0
    rw [Function.iterate_succ_apply'] at h2
    exact hu _ (hW01 (hrW' _ (H.iter_mem (hP 0).1 (T + 1)) h1 _ h2))

/-! ### A horseshoe from an odd period -/

/-- `G` stretches `[a, b]` over `[c, d]`. -/
private def Covers (G : ℝ → ℝ) (a b c d : ℝ) : Prop := Icc c d ⊆ G '' Icc a b

/-- A covering relation is realized by a subinterval whose endpoints map to the endpoints. -/
private theorem exists_tight {G : ℝ → ℝ} (hG : Continuous G) {a b c d : ℝ} (hcd : c ≤ d)
    (h : Covers G a b c d) :
    ∃ s t, s ∈ Icc a b ∧ t ∈ Icc a b ∧ G s = c ∧ G t = d ∧ ∀ u ∈ uIcc s t, G u ∈ Icc c d := by
  obtain ⟨s₀, hs₀, hsc⟩ := h (left_mem_Icc.2 hcd)
  obtain ⟨t₀, ht₀, htd⟩ := h (right_mem_Icc.2 hcd)
  -- minimize the distance between a preimage of `c` and a preimage of `d`
  have hK : IsCompact ((Icc a b ∩ G ⁻¹' {c}) ×ˢ (Icc a b ∩ G ⁻¹' {d})) :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage hG)).prod
      (isCompact_Icc.inter_right (isClosed_singleton.preimage hG))
  obtain ⟨⟨s, t⟩, hst, hmin⟩ := hK.exists_isMinOn ⟨(s₀, t₀), ⟨hs₀, hsc⟩, ht₀, htd⟩
    (f := fun q : ℝ × ℝ => |q.1 - q.2|) (by fun_prop)
  obtain ⟨⟨hs, hsc'⟩, ht, htd'⟩ := hst
  simp only [mem_preimage, mem_singleton_iff] at hsc' htd'
  have hsub : uIcc s t ⊆ Icc a b := ordConnected_Icc.uIcc_subset hs ht
  refine ⟨s, t, hs, ht, hsc', htd', fun u hu => ?_⟩
  have huI := hsub hu
  constructor <;> by_contra hlt <;> push Not at hlt
  · -- a preimage of `c` strictly closer to `t`
    have h1 : c ∈ uIcc (G u) (G t) := mem_uIcc.2 (Or.inl ⟨hlt.le, by rw [htd']; exact hcd⟩)
    obtain ⟨v, hv, hvc⟩ := intermediate_value_uIcc (hG.continuousOn (s := uIcc u t)) h1
    have h2 := hmin (show (v, t) ∈ _ from
      ⟨⟨hsub (uIcc_subset_uIcc hu right_mem_uIcc hv), hvc⟩, ht, htd'⟩)
    simp only [mem_ofPred_eq] at h2
    have h3 : u ≠ s := by
      rintro rfl
      rw [hsc'] at hlt
      exact lt_irrefl _ hlt
    have h4 : v ≠ u := by
      rintro rfl
      rw [hvc] at hlt
      exact lt_irrefl _ hlt
    rcases le_total s t with hle | hle
    · rw [uIcc_of_le hle] at hu
      rw [uIcc_of_le hu.2] at hv
      have : s < u := lt_of_le_of_ne hu.1 h3.symm
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hv.2])] at h2
      linarith [hv.1]
    · rw [uIcc_of_ge hle] at hu
      rw [uIcc_of_ge hu.1] at hv
      have : u < s := lt_of_le_of_ne hu.2 h3
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hv.1])] at h2
      linarith [hv.2]
  · have h1 : d ∈ uIcc (G s) (G u) := mem_uIcc.2 (Or.inl ⟨by rw [hsc']; exact hcd, hlt.le⟩)
    obtain ⟨v, hv, hvc⟩ := intermediate_value_uIcc (hG.continuousOn (s := uIcc s u)) h1
    have h2 := hmin (show (s, v) ∈ _ from
      ⟨⟨hs, hsc'⟩, hsub (uIcc_subset_uIcc left_mem_uIcc hu hv), hvc⟩)
    simp only [mem_ofPred_eq] at h2
    have h3 : u ≠ t := by
      rintro rfl
      rw [htd'] at hlt
      exact lt_irrefl _ hlt
    rcases le_total s t with hle | hle
    · rw [uIcc_of_le hle] at hu
      rw [uIcc_of_le hu.1] at hv
      have : u < t := lt_of_le_of_ne hu.2 h3
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hv.1])] at h2
      linarith [hv.2]
    · rw [uIcc_of_ge hle] at hu
      rw [uIcc_of_ge hu.2] at hv
      have : t < u := lt_of_le_of_ne hu.1 h3.symm
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hv.2])] at h2
      linarith [hv.1]

/-- A chain of coverings is realized by a subinterval following it. -/
private theorem exists_chain {G : ℝ → ℝ} (hG : Continuous G) (L : ℕ) :
    ∀ (a b : ℕ → ℝ), (∀ i, a i ≤ b i) →
      (∀ i < L, Covers G (a i) (b i) (a (i + 1)) (b (i + 1))) →
      ∃ s t, s ∈ Icc (a 0) (b 0) ∧ t ∈ Icc (a 0) (b 0) ∧ G^[L] s = a L ∧ G^[L] t = b L ∧
        ∀ u ∈ uIcc s t, ∀ i ≤ L, G^[i] u ∈ Icc (a i) (b i) := by
  induction L with
  | zero =>
    intro a b hab _
    refine ⟨a 0, b 0, left_mem_Icc.2 (hab 0), right_mem_Icc.2 (hab 0), rfl, rfl, ?_⟩
    intro u hu i hi
    obtain rfl : i = 0 := by omega
    rw [uIcc_of_le (hab 0)] at hu
    exact hu
  | succ L ih =>
    intro a b hab hcov
    obtain ⟨s', t', hs', ht', hsL, htL, hmem⟩ := ih (fun i => a (i + 1)) (fun i => b (i + 1))
      (fun i => hab (i + 1)) (fun i hi => hcov (i + 1) (by omega))
    -- realize the first covering onto the subinterval with endpoints `s'` and `t'`
    have h1 : Covers G (a 0) (b 0) (min s' t') (max s' t') :=
      (Icc_subset_Icc (le_min hs'.1 ht'.1) (max_le hs'.2 ht'.2)).trans (hcov 0 (by omega))
    obtain ⟨s, t, hs, ht, hsc, htd, hst⟩ := exists_tight hG min_le_max h1
    have hfin : ∀ u ∈ uIcc s t, ∀ i ≤ L + 1, G^[i] u ∈ Icc (a i) (b i) := by
      intro u hu i hi
      rcases i with _ | i
      · exact ordConnected_Icc.uIcc_subset hs ht hu
      · rw [Function.iterate_succ_apply]
        exact hmem (G u) (hst u hu) i (by omega)
    rcases le_total s' t' with hle | hle
    · rw [min_eq_left hle] at hsc
      rw [max_eq_right hle] at htd
      exact ⟨s, t, hs, ht, by rw [Function.iterate_succ_apply, hsc, hsL],
        by rw [Function.iterate_succ_apply, htd, htL], hfin⟩
    · rw [min_eq_right hle] at hsc
      rw [max_eq_left hle] at htd
      exact ⟨t, s, ht, hs, by rw [Function.iterate_succ_apply, htd, hsL],
        by rw [Function.iterate_succ_apply, hsc, htL], by rwa [uIcc_comm]⟩

/-- A closed chain of coverings contains a periodic point following it. -/
private theorem exists_periodic_chain {G : ℝ → ℝ} (hG : Continuous G) (L : ℕ) (a b : ℕ → ℝ)
    (hab : ∀ i, a i ≤ b i) (hcov : ∀ i < L, Covers G (a i) (b i) (a (i + 1)) (b (i + 1)))
    (h0a : a L = a 0) (h0b : b L = b 0) :
    ∃ x, G^[L] x = x ∧ ∀ i ≤ L, G^[i] x ∈ Icc (a i) (b i) := by
  obtain ⟨s, t, hs, ht, hsL, htL, hmem⟩ := exists_chain hG L a b hab hcov
  have h1 : (0 : ℝ) ∈ uIcc (G^[L] s - s) (G^[L] t - t) := by
    rw [hsL, htL, h0a, h0b]
    exact mem_uIcc.2 (Or.inl ⟨by linarith [hs.1], by linarith [ht.2]⟩)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc
    (((hG.iterate L).sub continuous_id).continuousOn (s := uIcc s t)) h1
  exact ⟨x, sub_eq_zero.1 hx0, hmem x hx⟩

/-- A cycle of odd period at least three forces infinitely many periodic points. -/
private theorem infinite_periodic_of_odd {g : ℝ → ℝ} (hg : Continuous g) {p : ℝ}
    (hodd : Odd (Function.minimalPeriod g p)) (h3 : 3 ≤ Function.minimalPeriod g p) {l u : ℝ}
    (hb : ∀ i, g^[i] p ∈ Icc l u) :
    Set.Infinite {x | x ∈ Icc l u ∧ x ∈ Function.periodicPts g} := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = Function.minimalPeriod g p := ⟨_, rfl⟩
  rw [← hm] at hodd h3
  have hper : g^[m] p = p := by rw [hm]; exact Function.iterate_minimalPeriod
  -- the orbit
  let S : Finset ℝ := (Finset.range m).image fun i => g^[i] p
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, mem_Iio, hm] at hi hj
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj hij
  have hmemS : ∀ i, g^[i] p ∈ S := by
    intro i
    refine Finset.mem_image.2 ⟨i % m, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
    exact Function.IsPeriodicPt.iterate_mod_apply (show Function.IsPeriodicPt g m p from hper) i
  have hSorb : ∀ x ∈ S, ∃ i, i < m ∧ g^[i] p = x := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hx
    exact ⟨i, Finset.mem_range.1 hi, hix⟩
  have hgS : ∀ x ∈ S, g x ∈ S := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := hSorb x hx
    rw [← Function.iterate_succ_apply' g i p]
    exact hmemS _
  have hfixS : ∀ x ∈ S, g^[m] x = x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := hSorb x hx
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hreach : ∀ x ∈ S, ∀ y ∈ S, ∃ i, i ≤ m ∧ g^[i] x = y := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := hSorb x hx
    obtain ⟨j, hj, rfl⟩ := hSorb y hy
    rcases le_total i j with h | h
    · refine ⟨j - i, by omega, ?_⟩
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    · refine ⟨j + m - i, by omega, ?_⟩
      rw [← Function.iterate_add_apply, show j + m - i + i = j + m by omega,
        Function.iterate_add_apply, hper]
  have hinj : ∀ x ∈ S, ∀ y ∈ S, g x = g y → x = y := by
    intro x hx y hy hxy
    have h1 := hfixS x hx
    have h2 := hfixS y hy
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply] at h1 h2
    rw [← h1, ← h2, hxy]
  have hnofix : ∀ x ∈ S, g x ≠ x := by
    intro x hx hfx
    have : S ⊆ {x} := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := hreach x hx y hy
      rw [Function.iterate_fixed hfx]
      exact Finset.mem_singleton_self x
    have := Finset.card_le_card this
    rw [hcard, Finset.card_singleton] at this
    omega
  have hSne : S.Nonempty := ⟨p, hmemS 0⟩
  have hSI : ∀ x ∈ S, x ∈ Icc l u := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := hSorb x hx
    exact hb i
  -- the last point moving right, and its successor
  have hne1 : (S.filter fun x => x < g x).Nonempty := by
    refine ⟨S.min' hSne, Finset.mem_filter.2 ⟨S.min'_mem hSne, ?_⟩⟩
    exact lt_of_le_of_ne (S.min'_le _ (hgS _ (S.min'_mem hSne)))
      (hnofix _ (S.min'_mem hSne)).symm
  obtain ⟨x₀, hx₀, hx₀max⟩ : ∃ x₀ ∈ S.filter (fun x => x < g x),
      ∀ y ∈ S.filter (fun x => x < g x), y ≤ x₀ :=
    ⟨_, Finset.max'_mem _ hne1, fun y hy => Finset.le_max' _ y hy⟩
  obtain ⟨hx₀S, hx₀g⟩ := Finset.mem_filter.1 hx₀
  have hne2 : (S.filter fun x => x₀ < x).Nonempty :=
    ⟨g x₀, Finset.mem_filter.2 ⟨hgS _ hx₀S, hx₀g⟩⟩
  obtain ⟨x₁, hx₁, hx₁min⟩ : ∃ x₁ ∈ S.filter (fun x => x₀ < x),
      ∀ y ∈ S.filter (fun x => x₀ < x), x₁ ≤ y :=
    ⟨_, Finset.min'_mem _ hne2, fun y hy => Finset.min'_le _ y hy⟩
  obtain ⟨hx₁S, hx₀₁⟩ := Finset.mem_filter.1 hx₁
  have hsplit : ∀ y ∈ S, y ≤ x₀ ∨ x₁ ≤ y := by
    intro y hy
    rcases le_or_gt y x₀ with h | h
    · exact Or.inl h
    · exact Or.inr (hx₁min y (Finset.mem_filter.2 ⟨hy, h⟩))
  have hgx₀ : x₁ ≤ g x₀ := (hsplit _ (hgS _ hx₀S)).resolve_left (not_le.2 hx₀g)
  have hgx₁ : g x₁ ≤ x₀ := by
    refine (hsplit _ (hgS _ hx₁S)).resolve_right fun h => ?_
    have h' : x₁ < g x₁ := lt_of_le_of_ne h (hnofix _ hx₁S).symm
    exact absurd (hx₀max x₁ (Finset.mem_filter.2 ⟨hx₁S, h'⟩)) (not_le.2 hx₀₁)
  -- images of `[x₀, x₁]` grow and eventually contain the whole orbit
  have hgrow1 : Icc x₀ x₁ ⊆ g '' Icc x₀ x₁ :=
    (Icc_subset_Icc hgx₁ hgx₀).trans (intermediate_value_Icc' hx₀₁.le hg.continuousOn)
  have hgrow : ∀ i j, i ≤ j → g^[i] '' Icc x₀ x₁ ⊆ g^[j] '' Icc x₀ x₁ := by
    intro i j hij
    induction hij with
    | refl => exact subset_rfl
    | step _ ih =>
      refine ih.trans ?_
      rw [Function.iterate_succ, image_comp]
      exact image_mono hgrow1
  have hfull : ∀ a ∈ S, ∀ b ∈ S, Icc a b ⊆ g^[m] '' Icc x₀ x₁ := by
    have hS' : ∀ a ∈ S, a ∈ g^[m] '' Icc x₀ x₁ := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := hreach x₀ hx₀S a ha
      exact hgrow i m hi ⟨x₀, left_mem_Icc.2 hx₀₁.le, rfl⟩
    have hoc : OrdConnected (g^[m] '' Icc x₀ x₁) :=
      (isPreconnected_Icc.image _ (hg.iterate m).continuousOn).ordConnected
    exact fun a ha b hb => hoc.out (hS' a ha) (hS' b hb)
  -- some orbit point stays on its side
  have hside : ∃ y ∈ S, (y ≤ x₀ ∧ g y ≤ x₀) ∨ (x₁ ≤ y ∧ x₁ ≤ g y) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ y, y ≤ x₀ → ¬ x₁ ≤ y := fun y h h' => absurd (h'.trans h) (not_le.2 hx₀₁)
    have c1 : (S.filter (· ≤ x₀)).card = (S.filter (x₁ ≤ ·)).card := by
      apply le_antisymm
      · refine Finset.card_le_card_of_injOn g ?_ ?_
        · intro y hy
          obtain ⟨hy, hy'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
          exact Finset.mem_coe.2 (Finset.mem_filter.2
            ⟨hgS y hy, (hsplit _ (hgS y hy)).resolve_left (not_le.2 ((hcon y hy).1 hy'))⟩)
        · intro y hy z hz h
          exact hinj y (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1 z
            (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1 h
      · refine Finset.card_le_card_of_injOn g ?_ ?_
        · intro y hy
          obtain ⟨hy, hy'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
          exact Finset.mem_coe.2 (Finset.mem_filter.2
            ⟨hgS y hy, (hsplit _ (hgS y hy)).resolve_right (not_le.2 ((hcon y hy).2 hy'))⟩)
        · intro y hy z hz h
          exact hinj y (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1 z
            (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1 h
    have c2 : (S.filter (· ≤ x₀)).card + (S.filter (x₁ ≤ ·)).card = S.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := S) (· ≤ x₀)]
      congr 2
      refine Finset.filter_congr fun y hy => ⟨fun h h' => hlt y h' h, fun h => ?_⟩
      exact (hsplit y hy).resolve_left h
    rw [hcard, c1] at c2
    exact (Nat.not_even_iff_odd.2 hodd) ⟨_, c2.symm⟩
  -- a second interval covering `[x₀, x₁]`
  obtain ⟨v, w, hvS, hwS, hvw, hcov, hadj, hmeet⟩ : ∃ v w, v ∈ S ∧ w ∈ S ∧ v < w ∧
      Icc x₀ x₁ ⊆ g '' Icc v w ∧ (∀ y ∈ S, y ∈ Icc v w → y = v ∨ y = w) ∧
      (∀ y ∈ Icc x₀ x₁, y ∈ Icc v w → y ∈ S) := by
    obtain ⟨y, hyS, hy | hy⟩ := hside
    · have hne : (S.filter fun y => y ≤ x₀ ∧ g y ≤ x₀).Nonempty :=
        ⟨y, Finset.mem_filter.2 ⟨hyS, hy⟩⟩
      obtain ⟨v, hv, hvmax⟩ : ∃ v ∈ S.filter (fun y => y ≤ x₀ ∧ g y ≤ x₀),
          ∀ z ∈ S.filter (fun y => y ≤ x₀ ∧ g y ≤ x₀), z ≤ v :=
        ⟨_, Finset.max'_mem _ hne, fun z hz => Finset.le_max' _ z hz⟩
      obtain ⟨hvS, hvx, hgv⟩ := Finset.mem_filter.1 hv
      have hvlt : v < x₀ := lt_of_le_of_ne hvx fun h => by
        rw [h] at hgv
        exact absurd hx₀g (not_lt.2 hgv)
      have hne' : (S.filter fun y => v < y).Nonempty :=
        ⟨x₀, Finset.mem_filter.2 ⟨hx₀S, hvlt⟩⟩
      obtain ⟨w, hw, hwmin⟩ : ∃ w ∈ S.filter (fun y => v < y),
          ∀ z ∈ S.filter (fun y => v < y), w ≤ z :=
        ⟨_, Finset.min'_mem _ hne', fun z hz => Finset.min'_le _ z hz⟩
      obtain ⟨hwS, hvw⟩ := Finset.mem_filter.1 hw
      have hwx : w ≤ x₀ := hwmin x₀ (Finset.mem_filter.2 ⟨hx₀S, hvlt⟩)
      have hgw : x₁ ≤ g w := (hsplit _ (hgS w hwS)).resolve_left fun h =>
        absurd (hvmax w (Finset.mem_filter.2 ⟨hwS, hwx, h⟩)) (not_le.2 hvw)
      refine ⟨v, w, hvS, hwS, hvw, ?_, ?_, ?_⟩
      · exact (Icc_subset_Icc hgv hgw).trans (intermediate_value_Icc hvw.le hg.continuousOn)
      · intro z hz hzI
        rcases eq_or_lt_of_le hzI.1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr (le_antisymm hzI.2 (hwmin z (Finset.mem_filter.2 ⟨hz, h⟩)))
      · intro z hz hz'
        rwa [le_antisymm (hz'.2.trans hwx) hz.1]
    · have hne : (S.filter fun y => x₁ ≤ y ∧ x₁ ≤ g y).Nonempty :=
        ⟨y, Finset.mem_filter.2 ⟨hyS, hy⟩⟩
      obtain ⟨w, hw, hwmin⟩ : ∃ w ∈ S.filter (fun y => x₁ ≤ y ∧ x₁ ≤ g y),
          ∀ z ∈ S.filter (fun y => x₁ ≤ y ∧ x₁ ≤ g y), w ≤ z :=
        ⟨_, Finset.min'_mem _ hne, fun z hz => Finset.min'_le _ z hz⟩
      obtain ⟨hwS, hwx, hgw⟩ := Finset.mem_filter.1 hw
      have hwlt : x₁ < w := lt_of_le_of_ne hwx fun h => by
        rw [← h] at hgw
        exact absurd (hgw.trans hgx₁) (not_le.2 hx₀₁)
      have hne' : (S.filter fun y => y < w).Nonempty :=
        ⟨x₁, Finset.mem_filter.2 ⟨hx₁S, hwlt⟩⟩
      obtain ⟨v, hv, hvmax⟩ : ∃ v ∈ S.filter (fun y => y < w),
          ∀ z ∈ S.filter (fun y => y < w), z ≤ v :=
        ⟨_, Finset.max'_mem _ hne', fun z hz => Finset.le_max' _ z hz⟩
      obtain ⟨hvS, hvw⟩ := Finset.mem_filter.1 hv
      have hvx : x₁ ≤ v := hvmax x₁ (Finset.mem_filter.2 ⟨hx₁S, hwlt⟩)
      have hgv : g v ≤ x₀ := (hsplit _ (hgS v hvS)).resolve_right fun h =>
        absurd (hwmin v (Finset.mem_filter.2 ⟨hvS, hvx, h⟩)) (not_le.2 hvw)
      refine ⟨v, w, hvS, hwS, hvw, ?_, ?_, ?_⟩
      · exact (Icc_subset_Icc hgv hgw).trans (intermediate_value_Icc hvw.le hg.continuousOn)
      · intro z hz hzI
        rcases eq_or_lt_of_le hzI.2 with h | h
        · exact Or.inr h
        · exact Or.inl (le_antisymm (hvmax z (Finset.mem_filter.2 ⟨hz, h⟩)) hzI.1)
      · intro z hz hz'
        rwa [le_antisymm hz.2 (hvx.trans hz'.1)]
  -- the horseshoe of `g^[m + 1]`
  have hG : Continuous (g^[m + 1]) := hg.iterate _
  have hcovA : ∀ a ∈ S, ∀ b ∈ S, Covers (g^[m + 1]) x₀ x₁ a b := fun a ha b hb =>
    (hfull a ha b hb).trans (hgrow m (m + 1) (Nat.le_succ m))
  have hcovB : ∀ a ∈ S, ∀ b ∈ S, Covers (g^[m + 1]) v w a b := by
    intro a ha b hb
    refine (hfull a ha b hb).trans ?_
    rw [Function.iterate_succ, image_comp]
    exact image_mono hcov
  have hGS : ∀ x ∈ S, ∀ i, (g^[m + 1])^[i] x = g^[i] x := by
    intro x hx i
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi : g^[i] x ∈ S := by
        clear ih
        induction i with
        | zero => exact hx
        | succ i ih' =>
          rw [Function.iterate_succ_apply']
          exact hgS _ ih'
      rw [Function.iterate_succ_apply' (g^[m + 1]) i x, ih,
        Function.iterate_succ_apply' g m (g^[i] x), hfixS _ hi,
        ← Function.iterate_succ_apply' g i x]
  have hword : ∀ L : ℕ, ∃ x ∈ Icc x₀ x₁, (g^[m + 1])^[L + 1] x = x ∧
      ∀ i, 1 ≤ i → i ≤ L → (g^[m + 1])^[i] x ∈ Icc v w := by
    intro L
    obtain ⟨x, hx, hxi⟩ := exists_periodic_chain hG (L + 1)
      (fun i => if i = 0 ∨ i = L + 1 then x₀ else v)
      (fun i => if i = 0 ∨ i = L + 1 then x₁ else w)
      (fun i => by split_ifs; exacts [hx₀₁.le, hvw.le])
      (fun i _ => by
        split_ifs
        exacts [hcovA _ hx₀S _ hx₁S, hcovA _ hvS _ hwS, hcovB _ hx₀S _ hx₁S, hcovB _ hvS _ hwS])
      (by simp) (by simp)
    refine ⟨x, by simpa using hxi 0 (by omega), hx, fun i h1 h2 => ?_⟩
    have := hxi i (by omega)
    simpa [show i ≠ 0 by omega, show i ≠ L + 1 by omega] using this
  choose x hxA hxper hxB using hword
  intro hfin
  have hxmem : ∀ L, x L ∈ {x | x ∈ Icc l u ∧ x ∈ Function.periodicPts g} := by
    intro L
    refine ⟨⟨(hSI _ hx₀S).1.trans (hxA L).1, (hxA L).2.trans (hSI _ hx₁S).2⟩, ?_⟩
    refine Function.mk_mem_periodicPts (n := (m + 1) * (L + 1)) (by positivity) ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_mul]
    exact hxper L
  have instLocalAuto1 : Finite {x | x ∈ Icc l u ∧ x ∈ Function.periodicPts g} := hfin
  obtain ⟨⟨y, hy⟩, hyinf⟩ := Finite.exists_infinite_fiber fun L =>
    (⟨x L, hxmem L⟩ : {x | x ∈ Icc l u ∧ x ∈ Function.periodicPts g})
  have hyL : ∀ i, ∃ L, i ≤ L ∧ x L = y := by
    intro i
    obtain ⟨L, hL, hiL⟩ := (Set.infinite_coe_iff.1 hyinf).exists_gt i
    exact ⟨L, hiL.le, congrArg Subtype.val hL⟩
  have hyB : ∀ i, 1 ≤ i → (g^[m + 1])^[i] y ∈ Icc v w := by
    intro i hi
    obtain ⟨L, hL, rfl⟩ := hyL i
    exact hxB L i hi hL
  obtain ⟨L, -, hL⟩ := hyL 0
  have hyA : y ∈ Icc x₀ x₁ := hL ▸ hxA L
  have hyB0 : y ∈ Icc v w := by
    have := hyB (L + 1) (by omega)
    rwa [← hL, hxper L, hL] at this
  have hyS : y ∈ S := hmeet y hyA hyB0
  have hsub : S ⊆ {v, w} := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := hreach y hyS z hz
    have hi : g^[i] y ∈ Icc v w := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact hyB0
      · rw [← hGS y hyS]
        exact hyB i h
    rcases hadj _ hz hi with h | h <;> simp [h]
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

/-- A cycle whose period is not a power of two forces infinitely many periodic points. -/
private theorem infinite_periodic {f : ℝ → ℝ} (hf : Continuous f) {p : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hp : Function.minimalPeriod f p = n) (hpow : ∀ k : ℕ, n ≠ 2 ^ k) {l u : ℝ}
    (hb : ∀ i, f^[i] p ∈ Icc l u) :
    Set.Infinite {x | x ∈ Icc l u ∧ x ∈ Function.periodicPts f} := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have hmin : Function.minimalPeriod (f^[2 ^ k]) p = m := by
    rw [Function.minimalPeriod_iterate_eq_div_gcd (by positivity), hp, Nat.gcd_mul_right_left,
      Nat.mul_div_cancel_left _ (by positivity)]
  have hm1 : m ≠ 1 := fun h => hpow k (by rw [h, mul_one])
  have hm3 : 3 ≤ m := by
    obtain ⟨j, rfl⟩ := hm
    omega
  refine (infinite_periodic_of_odd (hf.iterate (2 ^ k)) (p := p) (by rwa [hmin]) (by rwa [hmin])
    (l := l) (u := u) fun i => ?_).mono ?_
  · rw [← Function.iterate_mul]
    exact hb _
  · rintro x ⟨hx, j, hj, hxj⟩
    refine ⟨hx, Function.mk_mem_periodicPts (n := 2 ^ k * j) (by positivity) ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_mul]
    exact hxj

/-! ### The local map -/

private theorem exists_root {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ D, 0 < D ∧ a * D ^ 2 = b * D + 1 := by
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = b ^ 2 + 4 * a :=
    ⟨√(b ^ 2 + 4 * a), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  refine ⟨(b + s) / (2 * a), by positivity, ?_⟩
  field_simp
  linear_combination hs

/-- The Allee map has the unimodal shape and the concavity property used above. -/
private theorem exists_umap {r A K : ℝ} (hr : 0 < r) (hA : 0 < A) (hK : 0 < K) :
    ∃ f' N : ℝ → ℝ, ∃ D M : ℝ, UMap (alleeMap r A K) f' N D M ∧ f' 0 = Real.exp (-r) := by
  obtain ⟨a, haE⟩ : ∃ a, a = 2 * r / (A * K) := ⟨_, rfl⟩
  obtain ⟨b, hbE⟩ : ∃ b, b = r * (1 / A + 1 / K) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [haE]; positivity
  have hb : 0 < b := by rw [hbE]; positivity
  obtain ⟨D, hD, hDr⟩ := exists_root ha hb
  obtain ⟨E, hEE⟩ : ∃ E, E = 1 / (a * D) := ⟨_, rfl⟩
  have hE : 0 < E := by rw [hEE]; positivity
  have hDE : a * D * E = 1 := by rw [hEE]; field_simp
  have hb' : b = a * D - a * E := by
    have h1 : D * (b - (a * D - a * E)) = 0 := by linear_combination hDE - hDr
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hD.ne'
    · linarith
  have hP : ∀ x, 1 + b * x - a * x ^ 2 = a * (D - x) * (x + E) := by
    intro x
    linear_combination x * hb' - hDE
  let q : ℝ → ℝ := fun x => r * (1 - x / K) * (x / A - 1)
  have hq : ∀ x, HasDerivAt q (b - a * x) x := by
    intro x
    have h1 := ((((hasDerivAt_id x).div_const K).const_sub 1).const_mul r).mul
      (((hasDerivAt_id x).div_const A).sub_const 1)
    refine h1.congr_deriv ?_
    rw [haE, hbE]
    simp only [id]
    field_simp
    ring
  refine ⟨fun x => Real.exp (q x) * (1 + b * x - a * x ^ 2),
    fun x => (b - a * x) + 1 / (x - D) + 1 / (x + E), D, alleeMap r A K D, ?_, ?_⟩
  · refine ⟨hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · intro x
      refine ((hasDerivAt_id x).mul (hq x).exp).congr_deriv ?_
      simp only [id]
      ring
    · intro x hx hxD
      have h1 : HasDerivAt (fun x => 1 + b * x - a * x ^ 2) (b - 2 * a * x) x := by
        refine ((((hasDerivAt_id x).const_mul b).const_add 1).sub
          (((hasDerivAt_id x).pow 2).const_mul a)).congr_deriv ?_
        simp only [id]
        ring
      refine ((hq x).exp.mul h1).congr_deriv ?_
      have h2 : x - D ≠ 0 := sub_ne_zero.2 hxD
      have h3 : x + E ≠ 0 := by positivity
      have h4 : (1 + b * x - a * x ^ 2) * (1 / (x - D) + 1 / (x + E)) = b - 2 * a * x := by
        rw [hP, hb']
        field_simp
        ring
      linear_combination -Real.exp (q x) * h4
    · fun_prop
    · intro x hx hxD
      rw [hP]
      have := sub_pos.2 hxD
      positivity
    · intro x hx
      rw [hP]
      have h1 : 0 < x + E := by linarith
      have h2 : a * (D - x) < 0 := mul_neg_of_pos_of_neg ha (sub_neg.2 hx)
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_neg_of_pos h2 h1)
    · intro x y hx hxy hy
      have h1 : 1 / (y - D) ≤ 1 / (x - D) :=
        one_div_le_one_div_of_neg_of_le (sub_neg.2 hy) (by linarith)
      have h2 : 1 / (y + E) ≤ 1 / (x + E) := one_div_le_one_div_of_le (by linarith) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left hxy ha.le
      change (b - a * y) + 1 / (y - D) + 1 / (y + E) ≤ (b - a * x) + 1 / (x - D) + 1 / (x + E)
      linarith
    · intro x y hx hxy
      have h1 : 1 / (y - D) ≤ 1 / (x - D) :=
        one_div_le_one_div_of_le (sub_pos.2 hx) (by linarith)
      have h2 : 1 / (y + E) ≤ 1 / (x + E) := one_div_le_one_div_of_le (by linarith) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left hxy ha.le
      change (b - a * y) + 1 / (y - D) + 1 / (y + E) ≤ (b - a * x) + 1 / (x - D) + 1 / (x + E)
      linarith
    · simp [alleeMap]
    · intro x hx
      exact mul_nonneg hx (Real.exp_pos _).le
  · simp [q]

private theorem contDiff_alleeMap (r A K : ℝ) : ContDiff ℝ 1 (alleeMap r A K) := by
  unfold alleeMap
  fun_prop

/-! ### The coupled map -/

/-- Symmetric coupling of two copies of `f`. -/
private def cp (f : ℝ → ℝ) (d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - d) * f z.1 + d * f z.2, d * f z.1 + (1 - d) * f z.2)

private theorem cp_zero_iter (f : ℝ → ℝ) (m : ℕ) (z : ℝ × ℝ) :
    (cp f 0)^[m] z = (f^[m] z.1, f^[m] z.2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [cp, Function.iterate_succ_apply']

private theorem cp_diag (f : ℝ → ℝ) (d : ℝ) (m : ℕ) (x : ℝ) :
    (cp f d)^[m] (x, x) = (f^[m] x, f^[m] x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact Prod.ext (by simp only [cp]; ring) (by simp only [cp]; ring)

private theorem cp_swap (f : ℝ → ℝ) (d : ℝ) (m : ℕ) (z : ℝ × ℝ) :
    (cp f d)^[m] z.swap = ((cp f d)^[m] z).swap := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact Prod.ext (by simp only [cp, Prod.fst_swap, Prod.snd_swap]; ring)
      (by simp only [cp, Prod.fst_swap, Prod.snd_swap]; ring)

private theorem contDiff_cp {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (m : ℕ) :
    ContDiff ℝ 1 fun w : ℝ × (ℝ × ℝ) => (cp f w.1)^[m] w.2 := by
  induction m with
  | zero => exact contDiff_snd
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    have h1 : ContDiff ℝ 1 fun w : ℝ × (ℝ × ℝ) => f ((cp f w.1)^[m] w.2).1 :=
      hf.comp (contDiff_fst.comp ih)
    have h2 : ContDiff ℝ 1 fun w : ℝ × (ℝ × ℝ) => f ((cp f w.1)^[m] w.2).2 :=
      hf.comp (contDiff_snd.comp ih)
    have h3 : ContDiff ℝ 1 fun w : ℝ × (ℝ × ℝ) => w.1 := contDiff_fst
    exact (((contDiff_const.sub h3).mul h1).add (h3.mul h2)).prodMk
      ((h3.mul h1).add ((contDiff_const.sub h3).mul h2))

private theorem differentiable_cp {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (m : ℕ) (d : ℝ) :
    Differentiable ℝ ((cp f d)^[m]) := by
  have h1 : ContDiff ℝ 1 fun z : ℝ × ℝ => (cp f d)^[m] z :=
    (contDiff_cp hf m).comp (contDiff_prodMk_right d)
  exact h1.differentiable one_ne_zero

private theorem continuous_fderiv_cp {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (m : ℕ) :
    Continuous fun w : ℝ × (ℝ × ℝ) => fderiv ℝ ((cp f w.1)^[m]) w.2 := by
  have h : (fun w : ℝ × (ℝ × ℝ) => fderiv ℝ ((cp f w.1)^[m]) w.2) = fun w =>
      (fderiv ℝ (fun w : ℝ × (ℝ × ℝ) => (cp f w.1)^[m] w.2) w).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := by
    funext w
    have h1 : HasFDerivAt (fun w : ℝ × (ℝ × ℝ) => (cp f w.1)^[m] w.2)
        (fderiv ℝ (fun w : ℝ × (ℝ × ℝ) => (cp f w.1)^[m] w.2) w) (w.1, w.2) :=
      ((contDiff_cp hf m).differentiable one_ne_zero w).hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => (w.1, z)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) w.2 :=
      hasFDerivAt_prodMk_right w.1 w.2
    exact (h1.comp w.2 h2).fderiv
  rw [h]
  exact ((contDiff_cp hf m).continuous_fderiv one_ne_zero).clm_comp continuous_const

/-- On a compact set the iterates of the coupled map are uniformly close to the uncoupled ones. -/
private theorem cp_close {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (m : ℕ) {B : Set (ℝ × ℝ)}
    (hB : IsCompact B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d in 𝓝 (0 : ℝ), ∀ z ∈ B, ‖(cp f d)^[m] z - (cp f 0)^[m] z‖ < η := by
  refine hB.eventually_forall_of_forall_eventually fun z _ => ?_
  have hc := (contDiff_cp hf m).continuous
  have h1 : Continuous fun w : ℝ × (ℝ × ℝ) => ‖(cp f w.1)^[m] w.2 - (cp f 0)^[m] w.2‖ :=
    (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm
  exact (h1.tendsto (0, z)).eventually_lt_const (by simpa using hη)

/-- On a compact convex set the difference of the coupled and uncoupled iterates has a small
Lipschitz constant. -/
private theorem cp_lip {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (m : ℕ) {B : Set (ℝ × ℝ)}
    (hB : IsCompact B) (hBc : Convex ℝ B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d in 𝓝 (0 : ℝ), ∀ z ∈ B, ∀ w ∈ B,
      ‖((cp f d)^[m] z - (cp f 0)^[m] z) - ((cp f d)^[m] w - (cp f 0)^[m] w)‖ ≤ η * ‖z - w‖ := by
  have hc := continuous_fderiv_cp hf m
  have h0 : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ z ∈ B,
      ‖fderiv ℝ ((cp f d)^[m]) z - fderiv ℝ ((cp f 0)^[m]) z‖ < η := by
    refine hB.eventually_forall_of_forall_eventually fun z _ => ?_
    have h1 : Continuous fun w : ℝ × (ℝ × ℝ) =>
        ‖fderiv ℝ ((cp f w.1)^[m]) w.2 - fderiv ℝ ((cp f 0)^[m]) w.2‖ :=
      (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm
    exact (h1.tendsto (0, z)).eventually_lt_const (by simpa using hη)
  filter_upwards [h0] with d hd z hz w hw
  refine hBc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun z => (cp f d)^[m] z - (cp f 0)^[m] z) (fun u _ => ?_) (fun u hu => ?_) hw hz
  · exact ((differentiable_cp hf m d) u).sub ((differentiable_cp hf m 0) u)
  · have := fderiv_fun_sub ((differentiable_cp hf m d) u) ((differentiable_cp hf m 0) u)
    rw [this]
    exact (hd u hu).le

private theorem cp_mem_quadrant {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → 0 ≤ f x) {d : ℝ} (h0 : 0 ≤ d)
    (h1 : d ≤ 1) (m : ℕ) {z : ℝ × ℝ} (hz : z ∈ quadrant) : (cp f d)^[m] z ∈ quadrant := by
  induction m with
  | zero => exact hz
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h2 := hf _ ih.1
    have h3 := hf _ ih.2
    have h4 := sub_nonneg.2 h1
    exact ⟨add_nonneg (mul_nonneg h4 h2) (mul_nonneg h0 h3),
      add_nonneg (mul_nonneg h0 h2) (mul_nonneg h4 h3)⟩

/-- The part of the closed square of radius `δ` about `c` in the quadrant. -/
private def Bx (δ : ℝ) (c : ℝ × ℝ) : Set (ℝ × ℝ) := Metric.closedBall c δ ∩ quadrant

private theorem isClosed_quadrant : IsClosed quadrant := isClosed_Ici.prod isClosed_Ici

/-- The `n`-th iterate of `cp f d` maps each square `Bx δ c` (for `c.1, c.2 ∈ Cy`) into itself
and is `κ`-Lipschitz on it (a strict contraction when `κ < 1`). -/
private def Good (f : ℝ → ℝ) (n : ℕ) (Cy : Finset ℝ) (δ κ d : ℝ) : Prop :=
  ∀ c : ℝ × ℝ, c.1 ∈ Cy → c.2 ∈ Cy → (∀ z ∈ Bx δ c, (cp f d)^[n] z ∈ Bx δ c) ∧
    ∀ z ∈ Bx δ c, ∀ w ∈ Bx δ c, dist ((cp f d)^[n] z) ((cp f d)^[n] w) ≤ κ * dist z w

private theorem eventually_good {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x)
    {M κ δ : ℝ} {n : ℕ} {Cy : Finset ℝ} (hA : Att f M n Cy) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hδ : 0 < δ)
    (hcon : ∀ c ∈ Cy, ∀ x y, |x - c| ≤ δ → |y - c| ≤ δ → |f^[n] x - f^[n] y| ≤ κ * |x - y|) :
    ∀ᶠ d in 𝓝[≥] (0 : ℝ), Good f n Cy δ ((1 + κ) / 2) d := by
  have hB : IsCompact (Icc 0 (M + δ) ×ˢ Icc 0 (M + δ)) := isCompact_Icc.prod isCompact_Icc
  have hBc : Convex ℝ (Icc 0 (M + δ) ×ˢ Icc 0 (M + δ)) := (convex_Icc _ _).prod (convex_Icc _ _)
  have e1 := cp_close hf n hB (η := (1 - κ) * δ) (mul_pos (by linarith) hδ)
  have e2 := cp_lip hf n hB hBc (η := (1 - κ) / 2) (by linarith)
  have e3 : ∀ᶠ d in 𝓝 (0 : ℝ), d < 1 := gt_mem_nhds one_pos
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (e1.and (e2.and e3)),
    self_mem_nhdsWithin] with d hd hd0 c hc1 hc2
  obtain ⟨h1, h2, h3⟩ := hd
  have hsub : Bx δ c ⊆ Icc 0 (M + δ) ×ˢ Icc 0 (M + δ) := by
    intro z hz
    have h4 := max_le_iff.1 (Metric.mem_closedBall.1 hz.1)
    rw [Real.dist_eq, Real.dist_eq] at h4
    have h5 := (abs_le.1 h4.1).2
    have h6 := (abs_le.1 h4.2).2
    have h7 := (hA.mem _ hc1).2
    have h8 := (hA.mem _ hc2).2
    exact ⟨⟨hz.2.1, by linarith⟩, ⟨hz.2.2, by linarith⟩⟩
  have hcB : c ∈ Bx δ c := ⟨Metric.mem_closedBall_self hδ.le, (hA.mem _ hc1).1, (hA.mem _ hc2).1⟩
  have h0 : ∀ z ∈ Bx δ c, ∀ w ∈ Bx δ c,
      ‖(cp f 0)^[n] z - (cp f 0)^[n] w‖ ≤ κ * ‖z - w‖ := by
    intro z hz w hw
    have hz' := max_le_iff.1 (Metric.mem_closedBall.1 hz.1)
    have hw' := max_le_iff.1 (Metric.mem_closedBall.1 hw.1)
    rw [Real.dist_eq, Real.dist_eq] at hz' hw'
    rw [cp_zero_iter, cp_zero_iter]
    refine max_le ?_ ?_
    · exact (hcon _ hc1 _ _ hz'.1 hw'.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (z - w)) hκ0.le)
    · exact (hcon _ hc2 _ _ hz'.2 hw'.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le (z - w)) hκ0.le)
  have hfix : (cp f 0)^[n] c = c := by
    rw [cp_zero_iter, hA.fix _ hc1, hA.fix _ hc2]
  refine ⟨fun z hz => ⟨?_, cp_mem_quadrant hf0 hd0 h3.le n hz.2⟩, fun z hz w hw => ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have h4 := h0 z hz c hcB
    rw [hfix] at h4
    have h5 := h1 z (hsub hz)
    have h6 : ‖z - c‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hz.1
    have h7 := mul_le_mul_of_nonneg_left h6 hκ0.le
    calc ‖(cp f d)^[n] z - c‖ = ‖((cp f d)^[n] z - (cp f 0)^[n] z) + ((cp f 0)^[n] z - c)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ δ := by linarith
  · rw [dist_eq_norm, dist_eq_norm]
    have h4 := h0 z hz w hw
    have h5 := h2 z (hsub hz) w (hsub hw)
    calc ‖(cp f d)^[n] z - (cp f d)^[n] w‖
        = ‖(((cp f d)^[n] z - (cp f 0)^[n] z) - ((cp f d)^[n] w - (cp f 0)^[n] w)) +
            ((cp f 0)^[n] z - (cp f 0)^[n] w)‖ := by
          congr 1
          abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ (1 + κ) / 2 * ‖z - w‖ := by linarith

/-! ### Null sets -/

private theorem hausdorff_image_le {ι E F : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [MetricSpace F] [MeasurableSpace F] [BorelSpace F] {A : Set ι} {a : ι → E}
    {b : ι → F} {k : NNReal} (h : ∀ z ∈ A, ∀ w ∈ A, dist (a z) (a w) ≤ k * dist (b z) (b w))
    {s : ℝ} (hs : 0 ≤ s) :
    Measure.hausdorffMeasure s (a '' A) ≤
      (k : ENNReal) ^ s * Measure.hausdorffMeasure s (b '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · simp
  have instLocalAuto2 : Nonempty ι := ⟨z0⟩
  let g : F → E := fun y => a (Function.invFunOn b A y)
  have hg : ∀ z ∈ A, g (b z) = a z := by
    intro z hz
    have h1 : ∃ y ∈ A, b y = b z := ⟨z, hz, rfl⟩
    have h2 := Function.invFunOn_mem h1
    have h3 := Function.invFunOn_eq h1
    have h4 := h _ h2 z hz
    rw [h3, dist_self, mul_zero] at h4
    exact dist_le_zero.1 h4
  have h5 : a '' A = g '' (b '' A) := by
    rw [image_image]
    exact image_congr fun z hz => (hg z hz).symm
  have h6 : LipschitzOnWith k g (b '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hg z hz, hg w hw]
    exact h z hz w hw
  rw [h5]
  exact h6.hausdorffMeasure_image_le hs

private theorem eq_zero_of_le_half {V : ENNReal} (h0 : V ≠ ⊤) (h : V ≤ 1 / 2 * V) : V = 0 := by
  by_contra h1
  have h2 := ENNReal.half_lt_self h1 h0
  rw [one_div, mul_comm, ← div_eq_mul_inv] at h
  exact absurd h (not_le.2 h2)

private theorem isAddHaarMeasure_plane : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- A finite-volume set `S ⊆ X ×ˢ X` preserved by `G` (a `1/2`-Lipschitz perturbation of
`(x, y) ↦ (Φ x, Φ y)`, where `Φ` expands on pieces covering `X` with
`∑' i, ENNReal.ofReal (1 / Λ i) ≤ 1 / 2`)
is null. -/
private theorem volume_eq_zero_of_expanding {Φ : ℝ → ℝ} {X : Set ℝ} {ι : Type} [Countable ι]
    {C : ι → Set ℝ} {Λ : ι → ℝ} (hcov : ∀ x ∈ X, ∃ i, x ∈ C i) (h2 : ∀ i, 2 ≤ Λ i)
    (hexp : ∀ i, ∀ x ∈ C i ∩ X, ∀ y ∈ C i ∩ X, Λ i * |x - y| ≤ |Φ x - Φ y|)
    (hsum : ∑' i, ENNReal.ofReal (1 / Λ i) ≤ 1 / 2) {S : Set (ℝ × ℝ)} (hS : volume S ≠ ⊤)
    {G : ℝ × ℝ → ℝ × ℝ} (hG : MapsTo G S S) (hSX : ∀ z ∈ S, z.1 ∈ X ∧ z.2 ∈ X)
    (hcl : ∀ z ∈ S, ∀ w ∈ S,
      ‖(G z - (Φ z.1, Φ z.2)) - (G w - (Φ w.1, Φ w.2))‖ ≤ 1 / 2 * ‖z - w‖) :
    volume S = 0 := by
  have hpos : ∀ i, 0 < Λ i := fun i => two_pos.trans_le (h2 i)
  have := isAddHaarMeasure_plane
  let T : ι × ι → Set (ℝ × ℝ) := fun p => {z | z ∈ S ∧ z.1 ∈ C p.1 ∧ z.2 ∈ C p.2}
  have hpiece : ∀ p : ι × ι, volume (T p) ≤
      ENNReal.ofReal (1 / Λ p.1) * ENNReal.ofReal (1 / Λ p.2) * (2 * volume S) := by
    intro p
    let σ : ℝ × ℝ → ℝ × ℝ := fun z => (Λ p.1 * z.1, Λ p.2 * z.2)
    let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := LinearMap.prodMap
      ((1 / Λ p.1) • LinearMap.id) ((1 / Λ p.2) • LinearMap.id)
    have hL : T p = L '' (σ '' T p) := by
      rw [image_image]
      have : ∀ z, L (σ z) = z := by
        intro z
        have h3 := (hpos p.1).ne'
        have h4 := (hpos p.2).ne'
        refine Prod.ext ?_ ?_
        · change 1 / Λ p.1 * (Λ p.1 * z.1) = z.1
          field_simp
        · change 1 / Λ p.2 * (Λ p.2 * z.2) = z.2
          field_simp
      simp [this]
    have hdet : LinearMap.det L = 1 / Λ p.1 * (1 / Λ p.2) := by
      simp [L, LinearMap.det_prodMap]
    have hσ : volume (σ '' T p) ≤ 2 * volume S := by
      have h3 := hausdorff_image_le (A := T p) (a := σ) (b := G) (k := 4 / 3) (s := 2) ?_
        zero_le_two
      · rw [hausdorffMeasure_prod_real] at h3
        refine h3.trans (mul_le_mul' ?_ (measure_mono ?_))
        · rw [ENNReal.rpow_two]
          have : ((4 / 3 : NNReal)) ^ 2 ≤ 2 := by
            rw [← NNReal.coe_le_coe]
            push_cast
            norm_num
          exact_mod_cast ENNReal.coe_le_coe.2 this
        · rintro _ ⟨z, hz, rfl⟩
          exact hG hz.1
      · intro z hz w hw
        have e := hcl z hz.1 w hw.1
        have e1 := (norm_fst_le _).trans e
        have e2 := (norm_snd_le _).trans e
        have c1 := hexp p.1 _ ⟨hz.2.1, (hSX z hz.1).1⟩ _ ⟨hw.2.1, (hSX w hw.1).1⟩
        have c2 := hexp p.2 _ ⟨hz.2.2, (hSX z hz.1).2⟩ _ ⟨hw.2.2, (hSX w hw.1).2⟩
        simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at e1 e2
        have g1 : |Φ z.1 - Φ w.1| ≤ |(G z).1 - (G w).1| + 1 / 2 * ‖z - w‖ := by
          have := abs_sub_abs_le_abs_sub (Φ z.1 - Φ w.1) ((G z).1 - (G w).1)
          rw [abs_sub_comm (Φ z.1 - Φ w.1)] at this
          rw [show (G z).1 - (G w).1 - (Φ z.1 - Φ w.1)
            = (G z).1 - Φ z.1 - ((G w).1 - Φ w.1) by ring] at this
          linarith
        have g2 : |Φ z.2 - Φ w.2| ≤ |(G z).2 - (G w).2| + 1 / 2 * ‖z - w‖ := by
          have := abs_sub_abs_le_abs_sub (Φ z.2 - Φ w.2) ((G z).2 - (G w).2)
          rw [abs_sub_comm (Φ z.2 - Φ w.2)] at this
          rw [show (G z).2 - (G w).2 - (Φ z.2 - Φ w.2)
            = (G z).2 - Φ z.2 - ((G w).2 - Φ w.2) by ring] at this
          linarith
        have k1 : |(G z).1 - (G w).1| ≤ dist (G z) (G w) := by
          rw [dist_eq_norm]
          exact norm_fst_le (G z - G w)
        have k2 : |(G z).2 - (G w).2| ≤ dist (G z) (G w) := by
          rw [dist_eq_norm]
          exact norm_snd_le (G z - G w)
        have hzw : ‖z - w‖ = max |z.1 - w.1| |z.2 - w.2| := rfl
        have m1 := mul_le_mul_of_nonneg_right (h2 p.1) (abs_nonneg (z.1 - w.1))
        have m2 := mul_le_mul_of_nonneg_right (h2 p.2) (abs_nonneg (z.2 - w.2))
        have hd : dist (σ z) (σ w) = max (Λ p.1 * |z.1 - w.1|) (Λ p.2 * |z.2 - w.2|) := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [σ]
          rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (hpos p.1),
            abs_of_pos (hpos p.2)]
        have hm : 2 * ‖z - w‖ ≤ dist (σ z) (σ w) := by
          rw [hzw, hd, mul_max_of_nonneg _ _ zero_le_two]
          exact max_le_max m1 m2
        have hfin : dist (σ z) (σ w) ≤ dist (G z) (G w) + 1 / 2 * ‖z - w‖ := by
          rw [hd]
          exact max_le (by linarith) (by linarith)
        push_cast
        linarith
    calc volume (T p) = volume (L '' (σ '' T p)) := by rw [← hL]
      _ = ENNReal.ofReal |LinearMap.det L| * volume (σ '' T p) :=
        Measure.addHaar_image_linearMap _ _ _
      _ ≤ _ := by
        have h3 : 0 ≤ 1 / Λ p.1 := (one_div_pos.2 (hpos _)).le
        have h4 : 0 ≤ 1 / Λ p.2 := (one_div_pos.2 (hpos _)).le
        rw [hdet, abs_of_nonneg (mul_nonneg h3 h4), ENNReal.ofReal_mul h3]
        exact mul_le_mul_right hσ _
  have hcover : S ⊆ ⋃ p, T p := by
    intro z hz
    obtain ⟨i, hi⟩ := hcov _ (hSX z hz).1
    obtain ⟨j, hj⟩ := hcov _ (hSX z hz).2
    exact mem_iUnion.2 ⟨(i, j), hz, hi, hj⟩
  apply eq_zero_of_le_half hS
  calc volume S ≤ ∑' p, volume (T p) := (measure_mono hcover).trans (measure_iUnion_le _)
    _ ≤ ∑' p : ι × ι, ENNReal.ofReal (1 / Λ p.1) * ENNReal.ofReal (1 / Λ p.2) * (2 * volume S) :=
      tsum_le_tsum hpiece
    _ = (∑' i, ENNReal.ofReal (1 / Λ i)) * (∑' i, ENNReal.ofReal (1 / Λ i)) * (2 * volume S) := by
      rw [ENNReal.tsum_mul_right, tsum_prod
        (f := fun i j => ENNReal.ofReal (1 / Λ i) * ENNReal.ofReal (1 / Λ j))]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]
    _ ≤ 1 / 2 * (1 / 2) * (2 * volume S) := by gcongr
    _ = 1 / 2 * volume S := by
      rw [mul_assoc, ← mul_assoc (1 / 2 : ENNReal) 2, one_div,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- A measurable set `P ⊆ X ×ˢ (⋃ c ∈ J, V c)` with `z.1 ∈ [0, M]` preserved by `G` (a
`1/2`-Lipschitz perturbation of `(x, y) ↦ (Φ x, Φ y)`, where `Φ` expands on pieces covering `X`
with `(∑' i, ENNReal.ofReal (2 / Λ i)) * J.card ≤ 1 / 2` and is nonexpanding on each `V c`) is
null. -/
private theorem volume_eq_zero_of_horizontal {Φ : ℝ → ℝ} {X : Set ℝ} {ι : Type} [Countable ι]
    {C : ι → Set ℝ} {Λ : ι → ℝ} (hcov : ∀ x ∈ X, ∃ i, x ∈ C i) (h2 : ∀ i, 2 ≤ Λ i)
    (hexp : ∀ i, ∀ x ∈ C i ∩ X, ∀ y ∈ C i ∩ X, Λ i * |x - y| ≤ |Φ x - Φ y|)
    {J : Finset ℝ} {V : ℝ → Set ℝ}
    (hsum : (∑' i, ENNReal.ofReal (2 / Λ i)) * J.card ≤ 1 / 2)
    {P : Set (ℝ × ℝ)} (hPm : MeasurableSet P) {M : ℝ} (hPM : ∀ z ∈ P, z.1 ∈ Icc 0 M)
    {G : ℝ × ℝ → ℝ × ℝ} (hG : MapsTo G P P) (hPX : ∀ z ∈ P, z.1 ∈ X)
    (hJ : ∀ z ∈ P, ∃ c ∈ J, z.2 ∈ V c)
    (hne : ∀ c ∈ J, ∀ x ∈ V c, ∀ y ∈ V c, |Φ x - Φ y| ≤ |x - y|)
    (hcl : ∀ z ∈ P, ∀ w ∈ P,
      ‖(G z - (Φ z.1, Φ z.2)) - (G w - (Φ w.1, Φ w.2))‖ ≤ 1 / 2 * ‖z - w‖) :
    volume P = 0 := by
  have hpos : ∀ i, 0 < Λ i := fun i => two_pos.trans_le (h2 i)
  let Hz : Set (Set (ℝ × ℝ)) :=
    {A | A ⊆ P ∧ ∀ z ∈ A, ∀ w ∈ A, |z.2 - w.2| ≤ |z.1 - w.1|}
  obtain ⟨s, hs⟩ : ∃ s : ENNReal, s = ⨆ A ∈ Hz, volume (Prod.fst '' A) := ⟨_, rfl⟩
  have hle : ∀ A ∈ Hz, volume (Prod.fst '' A) ≤ s := by
    intro A hA
    rw [hs]
    exact le_iSup₂ (f := fun (A : Set (ℝ × ℝ)) (_ : A ∈ Hz) => volume (Prod.fst '' A)) A hA
  have hsfin : s ≠ ⊤ := by
    have : s ≤ volume (Icc 0 M) := by
      rw [hs]
      refine iSup₂_le fun A hA => measure_mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hPM z (hA.1 hz)
    exact ne_top_of_le_ne_top (by simp) this
  have hkey : ∀ A ∈ Hz, volume (Prod.fst '' A) ≤ 1 / 2 * s := by
    intro A hA
    let B : ι → ℝ → Set (ℝ × ℝ) := fun i c => {z | z ∈ A ∧ z.1 ∈ C i ∧ z.2 ∈ V c}
    have hB : ∀ i, ∀ c ∈ J, volume (Prod.fst '' B i c) ≤ ENNReal.ofReal (2 / Λ i) * s := by
      intro i c hc
      have hest : ∀ z ∈ B i c, ∀ w ∈ B i c,
          Λ i / 2 * |z.1 - w.1| ≤ |(G z).1 - (G w).1| ∧
            |(G z).2 - (G w).2| ≤ |(G z).1 - (G w).1| := by
        intro z hz w hw
        have hzP := hA.1 hz.1
        have hwP := hA.1 hw.1
        have e := hcl z hzP w hwP
        have e1 := (norm_fst_le _).trans e
        have e2 := (norm_snd_le _).trans e
        have c1 := hexp i _ ⟨hz.2.1, hPX z hzP⟩ _ ⟨hw.2.1, hPX w hwP⟩
        have c2 := hne c hc _ hz.2.2 _ hw.2.2
        have c3 := hA.2 z hz.1 w hw.1
        have hzw : ‖z - w‖ = |z.1 - w.1| := max_eq_left c3
        rw [hzw] at e1 e2
        simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at e1 e2
        have g1 : |Φ z.1 - Φ w.1| ≤ |(G z).1 - (G w).1| + 1 / 2 * |z.1 - w.1| := by
          have := abs_sub_abs_le_abs_sub (Φ z.1 - Φ w.1) ((G z).1 - (G w).1)
          rw [abs_sub_comm (Φ z.1 - Φ w.1)] at this
          rw [show (G z).1 - (G w).1 - (Φ z.1 - Φ w.1)
            = (G z).1 - Φ z.1 - ((G w).1 - Φ w.1) by ring] at this
          linarith
        have g2 : |(G z).2 - (G w).2| ≤ |Φ z.2 - Φ w.2| + 1 / 2 * |z.1 - w.1| := by
          have := abs_sub_abs_le_abs_sub ((G z).2 - (G w).2) (Φ z.2 - Φ w.2)
          rw [show (G z).2 - (G w).2 - (Φ z.2 - Φ w.2)
            = (G z).2 - Φ z.2 - ((G w).2 - Φ w.2) by ring] at this
          linarith
        have m1 := mul_le_mul_of_nonneg_right (h2 i) (abs_nonneg (z.1 - w.1))
        have m0 := abs_nonneg (z.1 - w.1)
        constructor <;> linarith
      have hGB : G '' B i c ∈ Hz := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨z, hz, rfl⟩
          exact hG (hA.1 hz.1)
        · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
          exact (hest z hz w hw).2
      have h3 := hausdorff_image_le (A := B i c) (a := Prod.fst) (b := fun z => (G z).1)
        (k := (2 / Λ i).toNNReal) (s := 1) ?_ zero_le_one
      · rw [hausdorffMeasure_real, ENNReal.rpow_one] at h3
        refine h3.trans (mul_le_mul_right ?_ _)
        have := hle _ hGB
        rwa [image_image] at this
      · intro z hz w hw
        have h4 := (hest z hz w hw).1
        rw [Real.coe_toNNReal _ (div_pos two_pos (hpos i)).le, Real.dist_eq, Real.dist_eq]
        have h5 := mul_le_mul_of_nonneg_left h4 (div_pos two_pos (hpos i)).le
        have h6 : 2 / Λ i * (Λ i / 2 * |z.1 - w.1|) = |z.1 - w.1| := by
          have := (hpos i).ne'
          field_simp
        rwa [h6] at h5
    have hcover : Prod.fst '' A ⊆ ⋃ i, ⋃ c ∈ J, Prod.fst '' B i c := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨i, hi⟩ := hcov _ (hPX z (hA.1 hz))
      obtain ⟨c, hc, hzc⟩ := hJ z (hA.1 hz)
      exact mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨c, hc, z, ⟨hz, hi, hzc⟩, rfl⟩⟩
    calc volume (Prod.fst '' A) ≤ ∑' i, volume (⋃ c ∈ J, Prod.fst '' B i c) :=
          (measure_mono hcover).trans (measure_iUnion_le _)
      _ ≤ ∑' i, ENNReal.ofReal (2 / Λ i) * (J.card * s) := by
        refine tsum_le_tsum fun i => (measure_biUnion_finset_le _ _).trans ?_
        refine (Finset.sum_le_sum (hB i)).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ = (∑' i, ENNReal.ofReal (2 / Λ i)) * J.card * s := by
        rw [ENNReal.tsum_mul_right, mul_assoc]
      _ ≤ 1 / 2 * s := mul_le_mul_left hsum s
  have hs0 : s = 0 := by
    apply eq_zero_of_le_half hsfin
    conv_lhs => rw [hs]
    exact iSup₂_le hkey
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hPm]
  refine (lintegral_congr fun y => ?_).trans lintegral_zero
  have hslice : {z | z ∈ P ∧ z.2 = y} ∈ Hz := by
    refine ⟨fun z hz => hz.1, fun z hz w hw => ?_⟩
    rw [hz.2, hw.2, sub_self, abs_zero]
    exact abs_nonneg _
  refine le_antisymm ((measure_mono ?_).trans ((hle _ hslice).trans hs0.le)) bot_le
  intro x hx
  exact ⟨(x, y), ⟨hx, rfl⟩, rfl⟩

/-! ### Preimages of null sets -/

private theorem null_preimage {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M) {Z : Set ℝ}
    (hZ : volume Z = 0) : volume (Ici 0 ∩ f ⁻¹' Z) = 0 := by
  have hZ1 : MeasurableSet (toMeasurable volume Z) := measurableSet_toMeasurable _ _
  have hZ0 : volume (toMeasurable volume Z) = 0 := by rw [measure_toMeasurable, hZ]
  have key : ∀ t : Set ℝ, t ⊆ Ici 0 → MeasurableSet t → InjOn f t →
      volume (t ∩ f ⁻¹' toMeasurable volume Z) = 0 := by
    intro t ht0 ht hinj
    have hs : MeasurableSet (t ∩ f ⁻¹' toMeasurable volume Z) :=
      ht.inter (H.continuous.measurable hZ1)
    have h1 := lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun x _ => (H.der x).hasDerivWithinAt) (hinj.mono inter_subset_left) fun _ => 1
    have h2 : volume (f '' (t ∩ f ⁻¹' toMeasurable volume Z)) = 0 := by
      refine measure_mono_null ?_ hZ0
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    rw [setLIntegral_measure_zero _ _ h2] at h1
    have hm : Measurable fun x => ENNReal.ofReal |f' x| * 1 :=
      (H.cont.abs.measurable.ennreal_ofReal).mul_const 1
    have h3 := (ae_restrict_iff' hs).1 ((lintegral_eq_zero_iff hm).1 h1.symm)
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h3, compl_mem_ae_iff.2 (measure_singleton D)] with x hx hxD hxs
    have h4 := hx hxs
    simp only [Pi.zero_apply, mul_one, ENNReal.ofReal_eq_zero] at h4
    have h5 : f' x = 0 := abs_eq_zero.1 (le_antisymm h4 (abs_nonneg _))
    rcases lt_trichotomy x D with h | h | h
    · exact (H.pos x (ht0 hxs.1) h).ne' h5
    · exact hxD h
    · exact (H.neg x h).ne h5
  have hsub : Ici 0 ∩ f ⁻¹' Z ⊆ (Icc 0 D ∩ f ⁻¹' toMeasurable volume Z) ∪
      (Ici D ∩ f ⁻¹' toMeasurable volume Z) := by
    intro x hx
    have h1 := subset_toMeasurable volume Z hx.2
    rcases le_total x D with h | h
    · exact Or.inl ⟨⟨hx.1, h⟩, h1⟩
    · exact Or.inr ⟨h, h1⟩
  exact measure_mono_null hsub (measure_union_null
    (key _ (fun x hx => hx.1) measurableSet_Icc H.mono.injOn)
    (key _ (Ici_subset_Ici.2 H.posD.le) measurableSet_Ici H.anti.injOn))

private theorem null_preimage_cp {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M) {d : ℝ}
    (hd : d < 1 / 2) {Z : Set (ℝ × ℝ)} (hZ : volume Z = 0) :
    volume (quadrant ∩ cp f d ⁻¹' Z) = 0 := by
  let R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z => ((1 - d) * z.1 + d * z.2, d * z.1 + (1 - d) * z.2)
      map_add' := fun x y => Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (by simp only [Prod.fst_add, Prod.snd_add]; ring)
      map_smul' := fun c x => Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
        (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) }
  have hR : LinearMap.det R ≠ 0 := by
    refine (LinearMap.isUnit_det R ((LinearMap.isUnit_iff_ker_eq_bot R).2 ?_)).ne_zero
    refine LinearMap.ker_eq_bot'.2 fun z hz => ?_
    have h1 : (1 - d) * z.1 + d * z.2 = 0 := congrArg Prod.fst hz
    have h2 : d * z.1 + (1 - d) * z.2 = 0 := congrArg Prod.snd hz
    have h3 : (1 - 2 * d) ≠ 0 := by linarith
    have h4 : (1 - 2 * d) * z.1 = 0 := by linear_combination (1 - d) * h1 - d * h2
    have h5 : (1 - 2 * d) * z.2 = 0 := by linear_combination (1 - d) * h2 - d * h1
    exact Prod.ext ((mul_eq_zero.1 h4).resolve_left h3) ((mul_eq_zero.1 h5).resolve_left h3)
  have := isAddHaarMeasure_plane
  have hZR : volume (R ⁻¹' Z) = 0 := by
    rw [Measure.addHaar_preimage_linearMap _ hR, hZ, mul_zero]
  have hq : QuasiMeasurePreserving f (volume.restrict (Ici 0)) volume := by
    refine ⟨H.continuous.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.map_apply H.continuous.measurable hs,
      Measure.restrict_apply (H.continuous.measurable hs), inter_comm]
    exact null_preimage H h0
  have h1 := (hq.prodMap hq).preimage_null hZR
  rw [Measure.prod_restrict] at h1
  have hQ : MeasurableSet quadrant := measurableSet_Ici.prod measurableSet_Ici
  rw [inter_comm, ← Measure.restrict_apply' hQ]
  exact h1

private theorem null_preimage_iter {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M) {d : ℝ}
    (hd0 : 0 ≤ d) (hd : d < 1 / 2) {Z : Set (ℝ × ℝ)} (hZ : volume Z = 0) (m : ℕ) :
    volume (quadrant ∩ (cp f d)^[m] ⁻¹' Z) = 0 := by
  induction m with
  | zero => exact measure_mono_null inter_subset_right hZ
  | succ m ih =>
    refine measure_mono_null ?_ (null_preimage_cp H hd ih)
    intro z hz
    exact ⟨hz.1, cp_mem_quadrant H.nonneg hd0 (by linarith) 1 hz.1, hz.2⟩

/-! ### Linear stability from the return matrix -/

private theorem mem_spectrum_iff (B : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ B ↔ (μ - B 0 0) * (μ - B 1 1) = B 0 1 * B 1 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two, sub_eq_zero]
  simp [Matrix.algebraMap_matrix_apply]

private theorem norm_lt_one_of_mem_spectrum {a b c e : ℝ} (h1 : |a| + |b| < 1)
    (h2 : |c| + |e| < 1) {μ : ℂ}
    (h : μ ∈ spectrum ℂ ((!![a, b; c, e] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal)) :
    ‖μ‖ < 1 := by
  rw [mem_spectrum_iff] at h
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  by_contra h3
  push Not at h3
  have h4 := congrArg norm h
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at h4
  have h5 : ‖μ‖ - |a| ≤ ‖μ - a‖ := by
    have := norm_sub_norm_le μ (a : ℂ)
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have h6 : ‖μ‖ - |e| ≤ ‖μ - e‖ := by
    have := norm_sub_norm_le μ (e : ℂ)
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have h7 : |b| * |c| < ‖μ - a‖ * ‖μ - e‖ :=
    mul_lt_mul'' (by linarith) (by linarith) (abs_nonneg _) (abs_nonneg _)
  exact absurd h4 h7.ne'

private theorem mem_spectrum_of_row_sum {a b c e l : ℝ} (h1 : a + b = l) (h2 : c + e = l) :
    (l : ℂ) ∈ spectrum ℂ ((!![a, b; c, e] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) := by
  rw [mem_spectrum_iff]
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h3 : (l - a) * (l - e) = b * c := by
    rw [show l - a = b by linarith, show l - e = c by linarith]
  exact_mod_cast h3

/-- A repelling periodic point of `f` gives a linearly unstable cycle on the diagonal. -/
private theorem unstable_diag {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (d : ℝ) {x : ℝ}
    (hx : x ∈ Function.periodicPts f)
    (h1 : 1 < |deriv (f^[Function.minimalPeriod f x]) x|) :
    IsLinearlyUnstableCycle (cp f d) (x, x) := by
  have hiff : ∀ m, Function.IsPeriodicPt (cp f d) m (x, x) ↔ Function.IsPeriodicPt f m x := by
    intro m
    rw [Function.IsPeriodicPt, Function.IsPeriodicPt, Function.IsFixedPt, Function.IsFixedPt,
      cp_diag, Prod.mk.injEq, and_self]
  have hper : Function.minimalPeriod (cp f d) (x, x) = Function.minimalPeriod f x :=
    Function.minimalPeriod_eq_minimalPeriod_iff.2 hiff
  obtain ⟨m, hm⟩ : ∃ m, m = Function.minimalPeriod f x := ⟨_, rfl⟩
  have hdF := differentiable_cp hf m d
  have hdf : Differentiable ℝ (f^[m]) := (hf.differentiable one_ne_zero).iterate m
  refine ⟨?_, by rw [hper, ← hm]; exact hdF _, ?_⟩
  · obtain ⟨m, hm0, hm⟩ := hx
    exact ⟨m, hm0, (hiff m).2 hm⟩
  rw [← hm] at h1
  refine ⟨((deriv (f^[m]) x : ℝ) : ℂ), ?_, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩
  have hL : fderiv ℝ ((cp f d)^[m]) (x, x) (1, 1) = (deriv (f^[m]) x, deriv (f^[m]) x) := by
    have e1 : HasDerivAt (fun t : ℝ => (t, t)) ((1 : ℝ), (1 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_id x)
    have e0 : HasFDerivAt ((cp f d)^[m]) (fderiv ℝ ((cp f d)^[m]) (x, x))
        ((fun t : ℝ => (t, t)) x) := (hdF (x, x)).hasFDerivAt
    have e2 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, t)) x e0 e1
    have e3 : HasDerivAt (fun t : ℝ => (f^[m] t, f^[m] t))
        (deriv (f^[m]) x, deriv (f^[m]) x) x :=
      (hdf x).hasDerivAt.prodMk (hdf x).hasDerivAt
    have e4 : ((cp f d)^[m] ∘ fun t : ℝ => (t, t)) = fun t => (f^[m] t, f^[m] t) :=
      funext fun t => cp_diag f d m t
    rw [e4] at e2
    exact e2.unique e3
  have hsplit : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by simp
  rw [hsplit, map_add] at hL
  unfold returnMatrix
  rw [hper, ← hm]
  exact mem_spectrum_of_row_sum (congrArg Prod.fst hL) (congrArg Prod.snd hL)

/-! ### Almost every initial state is captured -/

private theorem cp_mem_box {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {z : ℝ × ℝ} (hz : z ∈ quadrant) :
    cp f d z ∈ Icc 0 M ×ˢ Icc 0 M := by
  have h1 := H.mem_Icc hz.1
  have h2 := H.mem_Icc hz.2
  have h3 := sub_nonneg.2 hd1
  have h4 := mul_nonneg h3 h1.1
  have h5 := mul_nonneg hd0 h2.1
  have h6 := mul_nonneg hd0 h1.1
  have h7 := mul_nonneg h3 h2.1
  have h8 := mul_le_mul_of_nonneg_left h1.2 h3
  have h9 := mul_le_mul_of_nonneg_left h2.2 hd0
  have h10 := mul_le_mul_of_nonneg_left h1.2 hd0
  have h11 := mul_le_mul_of_nonneg_left h2.2 h3
  exact ⟨⟨add_nonneg h4 h5, by simp only [cp]; linarith⟩,
    ⟨add_nonneg h6 h7, by simp only [cp]; linarith⟩⟩

private theorem box_subset {M : ℝ} : Icc 0 M ×ˢ Icc 0 M ⊆ quadrant :=
  fun _ hz => ⟨hz.1.1, hz.2.1⟩

private theorem cp_iter_box {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {z : ℝ × ℝ} (hz : z ∈ Icc 0 M ×ˢ Icc 0 M) (t : ℕ) :
    (cp f d)^[t] z ∈ Icc 0 M ×ˢ Icc 0 M := by
  induction t with
  | zero => exact hz
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact cp_mem_box H hd0 hd1 (box_subset ih)

private theorem cp_pseudo {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M) {d η : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hη : d * M ≤ η) {z : ℝ × ℝ} (hz : z ∈ Icc 0 M ×ˢ Icc 0 M) :
    Pseudo f M η (fun t => ((cp f d)^[t] z).1) ∧ Pseudo f M η (fun t => ((cp f d)^[t] z).2) := by
  have key : ∀ t, |f ((cp f d)^[t] z).2 - f ((cp f d)^[t] z).1| ≤ M := by
    intro t
    have h := cp_iter_box H hd0 hd1 hz t
    have h1 := H.mem_Icc h.1.1
    have h2 := H.mem_Icc h.2.1
    exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  have hdM : ∀ t, d * |f ((cp f d)^[t] z).2 - f ((cp f d)^[t] z).1| ≤ η := fun t =>
    (mul_le_mul_of_nonneg_left (key t) hd0).trans hη
  constructor
  · intro t
    refine ⟨(cp_iter_box H hd0 hd1 hz t).1, ?_⟩
    simp only [Function.iterate_succ_apply']
    rw [show (cp f d ((cp f d)^[t] z)).1 - f ((cp f d)^[t] z).1
      = d * (f ((cp f d)^[t] z).2 - f ((cp f d)^[t] z).1) by simp only [cp]; ring,
      abs_mul, abs_of_nonneg hd0]
    exact hdM t
  · intro t
    refine ⟨(cp_iter_box H hd0 hd1 hz t).2, ?_⟩
    simp only [Function.iterate_succ_apply']
    rw [show (cp f d ((cp f d)^[t] z)).2 - f ((cp f d)^[t] z).2
      = -(d * (f ((cp f d)^[t] z).2 - f ((cp f d)^[t] z).1)) by simp only [cp]; ring,
      abs_neg, abs_mul, abs_of_nonneg hd0]
    exact hdM t

private theorem iterate_nonexpanding {f : ℝ → ℝ} {n : ℕ} {c δ κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hδ : 0 < δ) (hfix : f^[n] c = c)
    (hcon : ∀ x y, |x - c| ≤ δ → |y - c| ≤ δ → |f^[n] x - f^[n] y| ≤ κ * |x - y|) (k : ℕ) :
    ∀ x y, |x - c| ≤ δ → |y - c| ≤ δ → |f^[n * k] x - f^[n * k] y| ≤ κ ^ k * |x - y| := by
  have hc : |c - c| ≤ δ := by simpa using hδ.le
  induction k with
  | zero => simp
  | succ k ih =>
    intro x y hx hy
    have hs : ∀ x, |x - c| ≤ δ → |f^[n] x - c| ≤ δ := by
      intro x hx
      have h1 := hcon x c hx hc
      rw [hfix] at h1
      have h2 := mul_le_mul_of_nonneg_right hκ1.le (abs_nonneg (x - c))
      linarith
    rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_add_apply]
    refine (ih _ _ (hs x hx) (hs y hy)).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcon x y hx hy) (pow_pos hκ0 k).le

/-- For weak coupling, almost no state has a first coordinate that avoids the trapping region. -/
private theorem null_never {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M)
    (hf : ContDiff ℝ 1 f) {n : ℕ} {Cy : Finset ℝ} (A : Att f M n Cy) {δ κ ε : ℝ} {W₁ : Set ℝ}
    (hδ : 0 < δ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hcon : ∀ c ∈ Cy, ∀ x y, |x - c| ≤ δ → |y - c| ≤ δ → |f^[n] x - f^[n] y| ≤ κ * |x - y|)
    (hW : IsClosed W₁) (hG : Gap f M (Ioo 0 M \ W₁) ε)
    (hcap : ∃ η > 0, ∀ u, Pseudo f M η u → (∃ t, u t ∈ W₁) →
        ∃ t₀, ∀ t ≥ t₀, ∃ c ∈ Cy, |u t - c| ≤ δ)
    (hZ : ∀ T, ∃ η > 0, ∀ u, Pseudo f M η u → (∀ t, u t ∉ W₁) →
        u 0 ∈ Zs f M (Ioo 0 M \ W₁) (T + 1)) :
    ∀ᶠ d in 𝓝[≥] (0 : ℝ),
      volume {z | z ∈ Icc 0 M ×ˢ Icc 0 M ∧ ∀ t, ((cp f d)^[t] z).1 ∉ W₁} = 0 := by
  have hn := A.npos
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = Cy.card := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hθ : (0 : ENNReal) < ENNReal.ofReal (1 / (4 * (k + 1))) :=
    ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1 (hG.expansion H hθ)
  obtain ⟨ι, _, C, Λ, hΛ, hcov, hexp, -, hsum⟩ := hT0 (n * T0) (Nat.le_mul_of_pos_left _ hn)
  have hhalf : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos]
    simp
  have hk4 : 1 / (4 * (k + 1)) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have h2 : ∀ i, 2 ≤ Λ i := by
    intro i
    have h3 : ENNReal.ofReal (1 / Λ i) ≤ ENNReal.ofReal (1 / 2) :=
      ((le_tsum _ i).trans hsum).trans (ENNReal.ofReal_le_ofReal hk4)
    exact (one_div_le_one_div (hΛ i) two_pos).1 ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h3)
  have hsum1 : ∑' i, ENNReal.ofReal (1 / Λ i) ≤ 1 / 2 :=
    hsum.trans ((ENNReal.ofReal_le_ofReal hk4).trans hhalf.le)
  have hsum2 : (∑' i, ENNReal.ofReal (2 / Λ i)) * Cy.card ≤ 1 / 2 := by
    have h3 : ∀ i, ENNReal.ofReal (2 / Λ i) = ENNReal.ofReal 2 * ENNReal.ofReal (1 / Λ i) := by
      intro i
      rw [← ENNReal.ofReal_mul zero_le_two, mul_one_div]
    simp_rw [h3]
    rw [ENNReal.tsum_mul_left, ← hhalf, ← ENNReal.ofReal_natCast, ← hk]
    calc ENNReal.ofReal 2 * (∑' i, ENNReal.ofReal (1 / Λ i)) * ENNReal.ofReal k
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (1 / (4 * (k + 1))) * ENNReal.ofReal k := by gcongr
      _ = ENNReal.ofReal (2 * (1 / (4 * (k + 1))) * k) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show 2 * (1 / (4 * (k + 1))) * k = k / (2 * (k + 1)) by field_simp; ring,
          div_le_div_iff₀ (by positivity) two_pos]
        linarith
  obtain ⟨η1, hη1, hcap⟩ := hcap
  obtain ⟨η2, hη2, hZ⟩ := hZ (n * T0)
  have hbox : IsCompact (Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) M) := isCompact_Icc.prod isCompact_Icc
  have hboxc : Convex ℝ (Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) M) := (convex_Icc _ _).prod (convex_Icc _ _)
  have e1 := cp_lip hf (n * T0) hbox hboxc (η := 1 / 2) (by norm_num)
  have e2 : ∀ᶠ d in 𝓝 (0 : ℝ), d * M < min η1 η2 := by
    have : Tendsto (fun d : ℝ => d * M) (𝓝 0) (𝓝 (0 * M)) :=
      (continuous_id.mul continuous_const).tendsto 0
    exact this.eventually_lt_const (by rw [zero_mul]; exact lt_min hη1 hη2)
  have e3 : ∀ᶠ d in 𝓝 (0 : ℝ), d < 1 / 2 := gt_mem_nhds (by norm_num)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (e1.and (e2.and e3)),
    self_mem_nhdsWithin] with d hd hd0
  obtain ⟨hlip, hdM, hd2⟩ := hd
  have hd0' : 0 ≤ d := hd0
  have hd1 : d ≤ 1 := by linarith
  have hps := fun z hz => cp_pseudo H hd0' hd1 le_rfl (z := z) hz
  have hcont : ∀ t, Continuous ((cp f d)^[t]) := fun t => (differentiable_cp hf t d).continuous
  have hcl : ∀ z ∈ Icc 0 M ×ˢ Icc 0 M, ∀ w ∈ Icc 0 M ×ˢ Icc 0 M,
      ‖((cp f d)^[n * T0] z - (f^[n * T0] z.1, f^[n * T0] z.2)) -
        ((cp f d)^[n * T0] w - (f^[n * T0] w.1, f^[n * T0] w.2))‖ ≤ 1 / 2 * ‖z - w‖ := by
    intro z hz w hw
    have := hlip z hz w hw
    rwa [cp_zero_iter, cp_zero_iter] at this
  -- neither coordinate is ever captured
  have hS : volume {z | z ∈ Icc 0 M ×ˢ Icc 0 M ∧
      ∀ t, ((cp f d)^[t] z).1 ∉ W₁ ∧ ((cp f d)^[t] z).2 ∉ W₁} = 0 := by
    refine volume_eq_zero_of_expanding (Φ := f^[n * T0]) (G := (cp f d)^[n * T0]) hcov h2 hexp
      hsum1 ?_ ?_ ?_ (fun z hz w hw => hcl z hz.1 w hw.1)
    · have h3 : {z | z ∈ Icc 0 M ×ˢ Icc 0 M ∧ ∀ t, ((cp f d)^[t] z).1 ∉ W₁ ∧
          ((cp f d)^[t] z).2 ∉ W₁} ⊆ Icc 0 M ×ˢ Icc 0 M := fun z hz => hz.1
      exact ((measure_mono h3).trans_lt hbox.measure_lt_top).ne
    · intro z hz
      refine ⟨cp_iter_box H hd0' hd1 hz.1 _, fun t => ?_⟩
      rw [← Function.iterate_add_apply]
      exact hz.2 _
    · intro z hz
      exact ⟨hZ _ ((hps z hz.1).1.mono (hdM.le.trans (min_le_right _ _))) fun t => (hz.2 t).1,
        hZ _ ((hps z hz.1).2.mono (hdM.le.trans (min_le_right _ _))) fun t => (hz.2 t).2⟩
  -- the first coordinate is never captured and the second one stays near the attractor
  let P : Set (ℝ × ℝ) := {z | z ∈ Icc 0 M ×ˢ Icc 0 M ∧
      ∀ t, ((cp f d)^[t] z).1 ∉ W₁ ∧ ∃ c ∈ Cy, |((cp f d)^[t] z).2 - c| ≤ δ}
  have hPm : MeasurableSet P := by
    have h3 : P = Icc 0 M ×ˢ Icc 0 M ∩ ⋂ t, ((fun z => ((cp f d)^[t] z).1) ⁻¹' W₁ᶜ ∩
        (fun z => ((cp f d)^[t] z).2) ⁻¹' ⋃ c ∈ Cy, Metric.closedBall c δ) := by
      ext z
      simp [P, Real.dist_eq]
    rw [h3]
    refine hbox.measurableSet.inter (MeasurableSet.iInter fun t => MeasurableSet.inter ?_ ?_)
    · exact (continuous_fst.comp (hcont t)).measurable hW.measurableSet.compl
    · exact (continuous_snd.comp (hcont t)).measurable
        (Finset.measurableSet_biUnion _ fun c _ => Metric.isClosed_closedBall.measurableSet)
  have hP : volume P = 0 := by
    refine volume_eq_zero_of_horizontal (Φ := f^[n * T0]) (G := (cp f d)^[n * T0])
      (V := fun c => {x | |x - c| ≤ δ}) hcov h2 hexp hsum2 hPm (fun z hz => hz.1.1) ?_ ?_
      (fun z hz => (hz.2 0).2) ?_ (fun z hz w hw => hcl z hz.1 w hw.1)
    · intro z hz
      refine ⟨cp_iter_box H hd0' hd1 hz.1 _, fun t => ?_⟩
      rw [← Function.iterate_add_apply]
      exact hz.2 _
    · intro z hz
      exact hZ _ ((hps z hz.1).1.mono (hdM.le.trans (min_le_right _ _))) fun t => (hz.2 t).1
    · intro c hc x hx y hy
      refine (iterate_nonexpanding hκ0 hκ1 hδ (A.fix c hc) (hcon c hc) T0 x y hx hy).trans ?_
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hκ0.le hκ1.le)
  refine measure_mono_null (t := {z | z ∈ Icc 0 M ×ˢ Icc 0 M ∧
      ∀ t, ((cp f d)^[t] z).1 ∉ W₁ ∧ ((cp f d)^[t] z).2 ∉ W₁} ∪
      ⋃ t : ℕ, quadrant ∩ (cp f d)^[t] ⁻¹' P) ?_ (measure_union_null hS
        (measure_iUnion_null fun t => null_preimage_iter H hd0' hd2 hP t))
  intro z hz
  by_cases h : ∀ t, ((cp f d)^[t] z).2 ∉ W₁
  · exact Or.inl ⟨hz.1, fun t => ⟨hz.2 t, h t⟩⟩
  · push Not at h
    obtain ⟨t0, ht0⟩ := hcap _ ((hps z hz.1).2.mono (hdM.le.trans (min_le_left _ _))) h
    refine Or.inr (mem_iUnion.2 ⟨t0, box_subset hz.1, cp_iter_box H hd0' hd1 hz.1 _, fun t => ?_⟩)
    rw [← Function.iterate_add_apply]
    exact ⟨hz.2 _, ht0 _ (by omega)⟩

/-- For weak coupling, both coordinates of almost every state end up near the attractor. -/
private theorem ae_capture {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M)
    (hf : ContDiff ℝ 1 f) {n : ℕ} {Cy : Finset ℝ} (A : Att f M n Cy) {δ κ ε : ℝ} {W₁ : Set ℝ}
    (hδ : 0 < δ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hcon : ∀ c ∈ Cy, ∀ x y, |x - c| ≤ δ → |y - c| ≤ δ → |f^[n] x - f^[n] y| ≤ κ * |x - y|)
    (hW : IsClosed W₁) (hG : Gap f M (Ioo 0 M \ W₁) ε)
    (hcap : ∃ η > 0, ∀ u, Pseudo f M η u → (∃ t, u t ∈ W₁) →
        ∃ t₀, ∀ t ≥ t₀, ∃ c ∈ Cy, |u t - c| ≤ δ)
    (hZ : ∀ T, ∃ η > 0, ∀ u, Pseudo f M η u → (∀ t, u t ∉ W₁) →
        u 0 ∈ Zs f M (Ioo 0 M \ W₁) (T + 1)) :
    ∀ᶠ d in 𝓝[≥] (0 : ℝ), ∀ᵐ z ∂(volume.restrict quadrant), z ∈ quadrant ∧
      ∃ t₀, (∃ c ∈ Cy, |((cp f d)^[t₀] z).1 - c| ≤ δ) ∧
        ∃ c ∈ Cy, |((cp f d)^[t₀] z).2 - c| ≤ δ := by
  have e1 := null_never H hf A hδ hκ0 hκ1 hcon hW hG hcap hZ
  obtain ⟨η1, hη1, hcap⟩ := hcap
  have e2 : ∀ᶠ d in 𝓝 (0 : ℝ), d * M < η1 := by
    have : Tendsto (fun d : ℝ => d * M) (𝓝 0) (𝓝 (0 * M)) :=
      (continuous_id.mul continuous_const).tendsto 0
    exact this.eventually_lt_const (by rwa [zero_mul])
  have e3 : ∀ᶠ d in 𝓝 (0 : ℝ), d < 1 / 2 := gt_mem_nhds (by norm_num)
  filter_upwards [e1, eventually_nhdsWithin_of_eventually_nhds (e2.and e3),
    self_mem_nhdsWithin] with d hnull hd hd0
  have hd0' : 0 ≤ d := hd0
  have hd1 : d ≤ 1 := by linarith [hd.2]
  let Z : Set (ℝ × ℝ) := {z | z ∈ Icc 0 M ×ˢ Icc 0 M ∧ ∀ t, ((cp f d)^[t] z).1 ∉ W₁}
  have hZs : volume (Prod.swap ⁻¹' Z) = 0 := by
    have h1 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
      Measure.measurePreserving_swap
    exact h1.quasiMeasurePreserving.preimage_null hnull
  have h1 := null_preimage_cp H hd.2 (measure_union_null hnull hZs)
  have hQ : MeasurableSet quadrant := measurableSet_Ici.prod measurableSet_Ici
  rw [ae_restrict_iff' hQ]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with z hz hzQ
  refine ⟨hzQ, ?_⟩
  have hbx := cp_mem_box H hd0' hd1 hzQ
  have hps := cp_pseudo H hd0' hd1 hd.1.le hbx
  have h2 : ∃ t, ((cp f d)^[t] (cp f d z)).1 ∈ W₁ := by
    by_contra h
    push Not at h
    exact hz ⟨hzQ, Or.inl ⟨hbx, h⟩⟩
  have h3 : ∃ t, ((cp f d)^[t] (cp f d z)).2 ∈ W₁ := by
    by_contra h
    push Not at h
    refine hz ⟨hzQ, Or.inr ⟨⟨hbx.2, hbx.1⟩, fun t => ?_⟩⟩
    rw [cp_swap]
    exact h t
  obtain ⟨t1, ht1⟩ := hcap _ hps.1 h2
  obtain ⟨t2, ht2⟩ := hcap _ hps.2 h3
  exact ⟨max t1 t2 + 1, ht1 _ (le_max_left _ _), ht2 _ (le_max_right _ _)⟩

/-- All periodic points of `f` in `[0, M]` outside the attractor are repelling. -/
private theorem repelling {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M) {n : ℕ}
    {Cy : Finset ℝ} (A : Att f M n Cy) {δ κ ε : ℝ} {W₁ : Set ℝ}
    (hδ : 0 < δ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hcon : ∀ c ∈ Cy, ∀ x y, |x - c| ≤ δ → |y - c| ≤ δ → |f^[n] x - f^[n] y| ≤ κ * |x - y|)
    (hG : Gap f M (Ioo 0 M \ W₁) ε)
    (hcap : ∃ η > 0, ∀ u, Pseudo f M η u → (∃ t, u t ∈ W₁) →
        ∃ t₀, ∀ t ≥ t₀, ∃ c ∈ Cy, |u t - c| ≤ δ)
    (hZ : ∀ T, ∃ η > 0, ∀ u, Pseudo f M η u → (∀ t, u t ∉ W₁) →
        u 0 ∈ Zs f M (Ioo 0 M \ W₁) (T + 1))
    {x : ℝ} (hxM : x ∈ Icc 0 M) (hx : x ∈ Function.periodicPts f) (hxC : x ∉ Cy) :
    1 < |deriv (f^[Function.minimalPeriod f x]) x| := by
  have hk0 := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hkp : f^[Function.minimalPeriod f x] x = x := Function.isPeriodicPt_minimalPeriod f x
  obtain ⟨k, hk⟩ : ∃ k, k = Function.minimalPeriod f x := ⟨_, rfl⟩
  rw [← hk] at hk0 hkp ⊢
  have hkm : ∀ m, f^[k * m] x = x := by
    intro m
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hkp m
  have hps : ∀ η > 0, ∀ s, Pseudo f M η fun t => f^[t + s] x := by
    intro η hη s t
    refine ⟨H.iter_mem hxM _, ?_⟩
    simp only
    rw [show t + 1 + s = (t + s) + 1 by ring, Function.iterate_succ_apply', sub_self, abs_zero]
    exact hη.le
  have hW : ∀ t, f^[t] x ∉ W₁ := by
    intro t ht
    obtain ⟨η, hη, hcap⟩ := hcap
    obtain ⟨t0, ht0⟩ := hcap _ (hps η hη 0) ⟨t, ht⟩
    obtain ⟨c, hc, hxc⟩ := ht0 (k * t0) (Nat.le_mul_of_pos_left _ hk0)
    simp only [Nat.add_zero] at hxc
    rw [hkm] at hxc
    have h1 := iterate_nonexpanding hκ0 hκ1 hδ (A.fix c hc) (hcon c hc) k x c hxc
      (by simpa using hδ.le)
    rw [mul_comm n k, hkm, mul_comm k n, Function.iterate_mul,
      Function.iterate_fixed (A.fix c hc)] at h1
    have h2 : κ ^ k < 1 := pow_lt_one₀ hκ0.le hκ1 hk0.ne'
    have h3 : |x - c| = 0 := by nlinarith [abs_nonneg (x - c)]
    exact hxC (by rwa [sub_eq_zero.1 (abs_eq_zero.1 h3)])
  obtain ⟨T, ι, _, C, Λ, hΛ, hcov, -, hexp, hsum⟩ :=
    (hG.expansion H (θ := ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.2 (by norm_num))).exists
  have h2 : ∀ t, 2 ≤ |deriv (f^[T]) (f^[t] x)| := by
    intro t
    obtain ⟨η, hη, hZ⟩ := hZ T
    have h3 := hZ _ (hps η hη t) fun s => hW _
    simp only [Nat.zero_add] at h3
    obtain ⟨i, hi⟩ := hcov _ h3
    have h4 : ENNReal.ofReal (1 / Λ i) ≤ ENNReal.ofReal (1 / 2) := (le_tsum _ i).trans hsum
    exact ((one_div_le_one_div (hΛ i) two_pos).1
      ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h4)).trans (hexp i _ ⟨hi, h3⟩)
  have h3 : ∀ j, 2 ^ j ≤ |deriv (f^[T * j]) x| := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h4 : deriv (f^[T * (j + 1)]) x = deriv (f^[T]) (f^[T * j] x) * deriv (f^[T * j]) x := by
        rw [Nat.mul_succ, add_comm, Function.iterate_add]
        exact (((H.diff_iter T) _).hasDerivAt.comp x ((H.diff_iter (T * j)) x).hasDerivAt).deriv
      rw [h4, abs_mul, pow_succ, mul_comm]
      exact mul_le_mul (h2 _) ih (by positivity) (abs_nonneg _)
  have h4 : deriv (f^[T * k]) x = deriv (f^[k]) x ^ T := by
    rw [mul_comm, Function.iterate_mul]
    exact (HasDerivAt.iterate x ((H.diff_iter k) x).hasDerivAt hkp T).deriv
  by_contra h5
  push Not at h5
  have h6 := h3 k
  rw [h4, abs_pow] at h6
  have h7 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ one_lt_two hk0.ne'
  exact absurd (h7.trans_le h6) (not_lt.2 (pow_le_one₀ (abs_nonneg _) h5))

/-! ### Continuation of the attracting cycles -/

open scoped Classical in
/-- The fixed point of the return map in the square about `c`, when there is one. -/
private def Qf (f : ℝ → ℝ) (n : ℕ) (δ d : ℝ) (c : ℝ × ℝ) : ℝ × ℝ :=
  if h : ∃ q ∈ Bx δ c, (cp f d)^[n] q = q then h.choose else c

private theorem good_unique {f : ℝ → ℝ} {n : ℕ} {Cy : Finset ℝ} {δ κ d : ℝ}
    (h : Good f n Cy δ κ d) (hκ1 : κ < 1) {c : ℝ × ℝ} (hc1 : c.1 ∈ Cy) (hc2 : c.2 ∈ Cy)
    {z w : ℝ × ℝ} (hz : z ∈ Bx δ c) (hw : w ∈ Bx δ c) (hfz : (cp f d)^[n] z = z)
    (hfw : (cp f d)^[n] w = w) : z = w := by
  have h1 := (h c hc1 hc2).2 z hz w hw
  rw [hfz, hfw] at h1
  have h2 : dist z w = 0 := by nlinarith [dist_nonneg (x := z) (y := w)]
  exact dist_eq_zero.1 h2

private theorem qf_spec {f : ℝ → ℝ} {n : ℕ} {Cy : Finset ℝ} {δ κ d : ℝ}
    (h : Good f n Cy δ κ d) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hδ : 0 < δ) (hC : ∀ c ∈ Cy, 0 ≤ c)
    {c : ℝ × ℝ} (hc1 : c.1 ∈ Cy) (hc2 : c.2 ∈ Cy) :
    Qf f n δ d c ∈ Bx δ c ∧ (cp f d)^[n] (Qf f n δ d c) = Qf f n δ d c := by
  have hex : ∃ q ∈ Bx δ c, (cp f d)^[n] q = q := by
    have hcomp : IsComplete (Bx δ c) :=
      (Metric.isClosed_closedBall.inter isClosed_quadrant).isComplete
    have hmaps : MapsTo ((cp f d)^[n]) (Bx δ c) (Bx δ c) := (h c hc1 hc2).1
    have hcontr : ContractingWith ⟨κ, hκ0⟩ (hmaps.restrict _ _ _) :=
      ⟨by exact_mod_cast hκ1, LipschitzWith.of_dist_le_mul fun x y =>
        (h c hc1 hc2).2 x x.2 y y.2⟩
    have hcB : c ∈ Bx δ c := ⟨Metric.mem_closedBall_self hδ.le, hC _ hc1, hC _ hc2⟩
    obtain ⟨y, hy, hfy, -⟩ := hcontr.exists_fixedPoint' hcomp hmaps hcB (edist_ne_top _ _)
    exact ⟨y, hy, hfy⟩
  unfold Qf
  rw [dite_eq_left hex]
  exact hex.choose_spec

private theorem qf_continuousOn {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {n : ℕ} {Cy : Finset ℝ}
    {δ κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hδ : 0 < δ) (hC : ∀ c ∈ Cy, 0 ≤ c) {I : Set ℝ}
    (hI : ∀ d ∈ I, Good f n Cy δ κ d) {c : ℝ × ℝ} (hc1 : c.1 ∈ Cy) (hc2 : c.2 ∈ Cy) :
    ContinuousOn (fun d => Qf f n δ d c) I := by
  intro d0 hd0
  have h0 := qf_spec (hI d0 hd0) hκ0 hκ1 hδ hC hc1 hc2
  have hle : ∀ d ∈ I, dist (Qf f n δ d c) (Qf f n δ d0 c) ≤
      (1 - κ)⁻¹ * dist ((cp f d)^[n] (Qf f n δ d0 c)) (Qf f n δ d0 c) := by
    intro d hd
    have h1 := qf_spec (hI d hd) hκ0 hκ1 hδ hC hc1 hc2
    have h2 := (hI d hd c hc1 hc2).2 _ h1.1 _ h0.1
    rw [h1.2] at h2
    have h3 := dist_triangle (Qf f n δ d c) ((cp f d)^[n] (Qf f n δ d0 c)) (Qf f n δ d0 c)
    rw [← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    linarith
  have hct : Continuous fun d => (1 - κ)⁻¹ *
      dist ((cp f d)^[n] (Qf f n δ d0 c)) (Qf f n δ d0 c) :=
    continuous_const.mul (((contDiff_cp hf n).continuous.comp
      (continuous_id.prodMk continuous_const)).dist continuous_const)
  have ht : Tendsto (fun d => (1 - κ)⁻¹ * dist ((cp f d)^[n] (Qf f n δ d0 c)) (Qf f n δ d0 c))
      (𝓝[I] d0) (𝓝 0) := by
    have := (hct.tendsto d0).mono_left (nhdsWithin_le_nhds (s := I))
    rwa [h0.2, dist_self, mul_zero] at this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (eventually_nhdsWithin_of_forall hle) ht)

/-- Orbits starting in the same square approach each other when one of them is periodic. -/
private theorem good_tendsto {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {n : ℕ} (hn : 1 ≤ n)
    {Cy : Finset ℝ} {δ κ d : ℝ} (h : Good f n Cy δ κ d) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    {c : ℝ × ℝ} (hc1 : c.1 ∈ Cy) (hc2 : c.2 ∈ Cy) {w q : ℝ × ℝ} (hw : w ∈ Bx δ c)
    (hq : q ∈ Bx δ c) (hfq : (cp f d)^[n] q = q) :
    Tendsto (fun s => dist ((cp f d)^[s] w) ((cp f d)^[s] q)) atTop (𝓝 0) := by
  have h1 : ∀ k, (cp f d)^[n * k] w ∈ Bx δ c ∧
      dist ((cp f d)^[n * k] w) q ≤ κ ^ k * dist w q := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      refine ⟨(h c hc1 hc2).1 _ ih.1, ?_⟩
      have h2 := (h c hc1 hc2).2 _ ih.1 _ hq
      rw [hfq] at h2
      calc _ ≤ κ * dist ((cp f d)^[n * k] w) q := h2
        _ ≤ κ * (κ ^ k * dist w q) := mul_le_mul_of_nonneg_left ih.2 hκ0
        _ = κ ^ (k + 1) * dist w q := by ring
  have h2 : Tendsto (fun k => (cp f d)^[n * k] w) atTop (𝓝 q) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => (h1 k).2) ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const (dist w q)
  have h3 : ∀ i, Tendsto (fun k => dist ((cp f d)^[i] ((cp f d)^[n * k] w)) ((cp f d)^[i] q))
      atTop (𝓝 0) := fun i => tendsto_iff_dist_tendsto_zero.1
    (((differentiable_cp hf i d).continuous.tendsto q).comp h2)
  have hqk : ∀ k, (cp f d)^[n * k] q = q := fun k => by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hfq k
  rw [Metric.tendsto_nhds]
  intro e he
  have h4 : ∀ᶠ k in atTop, ∀ i ∈ Finset.range n,
      dist ((cp f d)^[i] ((cp f d)^[n * k] w)) ((cp f d)^[i] q) < e :=
    (Filter.eventually_all_finset _).2 fun i _ => (h3 i).eventually_lt_const he
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 h4
  refine Filter.eventually_atTop.2 ⟨n * K, fun s hs => ?_⟩
  have h5 := hK (s / n) ((Nat.le_div_iff_mul_le hn).2 (by rwa [mul_comm])) (s % n)
    (Finset.mem_range.2 (Nat.mod_lt _ hn))
  have h6 : (cp f d)^[s % n] q = (cp f d)^[s] q := by
    conv_rhs => rw [← Nat.mod_add_div s n, Function.iterate_add_apply, hqk]
  rw [← Function.iterate_add_apply, Nat.mod_add_div, h6] at h5
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]

private theorem fderiv_cp_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (m : ℕ) (z : ℝ × ℝ) :
    fderiv ℝ ((cp f 0)^[m]) z (1, 0) = (deriv (f^[m]) z.1, 0) ∧
      fderiv ℝ ((cp f 0)^[m]) z (0, 1) = (0, deriv (f^[m]) z.2) := by
  have hdf : Differentiable ℝ (f^[m]) := (hf.differentiable one_ne_zero).iterate m
  have hF : (cp f 0)^[m] = fun z => (f^[m] z.1, f^[m] z.2) := funext fun z => cp_zero_iter f m z
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => f^[m] z.1)
      (deriv (f^[m]) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hdf z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => f^[m] z.2)
      (deriv (f^[m]) z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (hdf z.2).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_snd
  rw [hF, (h1.prodMk h2).fderiv]
  simp

private theorem minimalPeriod_eq {α : Type*} {G : α → α} {z : α} {m : ℕ} (hm : 0 < m)
    (h1 : G^[m] z = z) (h2 : ∀ i, 0 < i → i < m → G^[i] z ≠ z) :
    Function.minimalPeriod G z = m := by
  have h3 : Function.IsPeriodicPt G m z := h1
  refine le_antisymm (h3.minimalPeriod_le hm) (not_lt.1 fun hlt => ?_)
  exact h2 _ (Function.minimalPeriod_pos_of_mem_periodicPts ⟨m, hm, h3⟩) hlt
    (Function.isPeriodicPt_minimalPeriod G z)

private theorem eventually_ne_of_tendsto {l : Filter ℝ} {u v : ℝ → ℝ × ℝ} {x y : ℝ × ℝ}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) (h : x ≠ y) : ∀ᶠ d in l, u d ≠ v d := by
  have h1 : ∀ᶠ w : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (x, y), w.1 ≠ w.2 :=
    (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h
  exact (hu.prodMk_nhds hv).eventually h1

/-- The main result for a map with the properties collected in `UMap`. -/
private theorem main_aux {f f' N : ℝ → ℝ} {D M : ℝ} (H : UMap f f' N D M)
    (hf : ContDiff ℝ 1 f) (h0 : |deriv f 0| < 1) (hpos : ∀ x, 0 < x → 0 < f x) {p : ℝ} {n : ℕ}
    (hp : 0 < p) (hn : 1 ≤ n) (hper : Function.minimalPeriod f p = n)
    (hst : |deriv (f^[n]) p| < 1) {a : Fin (n + 3) → ℝ × ℝ}
    (ha : ∀ j, (j.val = 0 ∧ a j = (0, 0)) ∨ (j.val = 1 ∧ a j = (0, p)) ∨
      (j.val = 2 ∧ a j = (p, 0)) ∨ ∃ k < n, j.val = k + 3 ∧ a j = (p, f^[k] p))
    {U : Set (ℝ × ℝ)}
    (hUopen : IsOpen (Subtype.val ⁻¹' U : Set {z : ℝ × ℝ // z ∈ quadrant}))
    (hU : ∀ j : Fin (n + 3), ∀ z ∈ Function.periodicOrbit (cp f 0) (a j), z ∈ U) :
    (∀ j, Function.minimalPeriod (cp f 0) (a j) = (if j.val = 0 then 1 else n) ∧
      IsLinearlyStableCycle (cp f 0) (a j)) ∧
    Function.Injective (fun j => Function.periodicOrbit (cp f 0) (a j)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ q : ℝ → Fin (n + 3) → ℝ × ℝ,
        (∀ j, q 0 j = a j ∧ ContinuousOn (fun d => q d j) (Ico 0 ε)) ∧
        ∀ d : ℝ, 0 < d → d < ε →
          (∀ j, Function.minimalPeriod (cp f d) (q d j) = (if j.val = 0 then 1 else n) ∧
            IsLinearlyStableCycle (cp f d) (q d j) ∧
            ∀ z ∈ Function.periodicOrbit (cp f d) (q d j), z ∈ quadrant ∧ z ∈ U) ∧
          Function.Injective (fun j => Function.periodicOrbit (cp f d) (q d j)) ∧
          (∀ᵐ z ∂(volume.restrict quadrant), ∃ j : Fin (n + 3),
            Tendsto (fun t : ℕ => Metric.infDist ((cp f d)^[t] z)
              {w | w ∈ Function.periodicOrbit (cp f d) (q d j)}) atTop (𝓝 0)) ∧
          ((∀ k : ℕ, n ≠ 2 ^ k) →
            Set.Infinite {C : Cycle (ℝ × ℝ) | ∃ z ∈ quadrant,
              IsLinearlyUnstableCycle (cp f d) z ∧ C = Function.periodicOrbit (cp f d) z}) := by
  -- the orbit of `p`
  have hfix : f^[n] p = p := by
    have := Function.isPeriodicPt_minimalPeriod f p
    rwa [hper] at this
  have hz : ∀ i, f^[i] 0 = 0 := fun i => Function.iterate_fixed H.zero i
  have hposi : ∀ i x, 0 < x → 0 < f^[i] x := by
    intro i x hx
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hpos _ ih
  have hpM : p ∈ Icc 0 M := by
    refine ⟨hp.le, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← hfix, Function.iterate_succ_apply']
    exact H.le_max (hposi m p hp).le
  have hmod : ∀ i, f^[i % n] p = f^[i] p := by
    intro i
    have := Function.iterate_mod_minimalPeriod_eq (f := f) (x := p) (n := i)
    rwa [hper] at this
  have hinj : ∀ i < n, ∀ k < n, f^[i] p = f^[k] p → i = k := by
    intro i hi k hk h
    exact Function.iterate_injOn_Iio_minimalPeriod (by rwa [mem_Iio, hper])
      (by rwa [mem_Iio, hper]) h
  -- the attractor of the local map
  obtain ⟨Cy, hCyE⟩ : ∃ Cy : Finset ℝ,
      Cy = insert 0 ((Finset.range n).image fun i => f^[i] p) := ⟨_, rfl⟩
  have hC0 : (0 : ℝ) ∈ Cy := by
    rw [hCyE]
    exact Finset.mem_insert_self _ _
  have hCp : ∀ i, f^[i] p ∈ Cy := by
    intro i
    rw [hCyE, ← hmod]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_range.2 (Nat.mod_lt _ hn)))
  have hCcases : ∀ c ∈ Cy, c = 0 ∨ ∃ i < n, f^[i] p = c := by
    intro c hc
    rw [hCyE, Finset.mem_insert, Finset.mem_image] at hc
    rcases hc with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, Finset.mem_range.1 hi, h⟩
  have hdf : Differentiable ℝ f := hf.differentiable one_ne_zero
  have A : Att f M n Cy := by
    refine ⟨hn, hC0, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases hCcases c hc with rfl | ⟨i, -, rfl⟩
      · exact ⟨le_rfl, H.posM.le⟩
      · exact H.iter_mem hpM i
    · intro c hc
      rcases hCcases c hc with rfl | ⟨i, -, rfl⟩
      · exact hz n
      · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix]
    · intro c hc
      rcases hCcases c hc with rfl | ⟨i, -, rfl⟩
      · rwa [H.zero]
      · rw [← Function.iterate_succ_apply' f i p]
        exact hCp _
    · intro c hc
      rcases hCcases c hc with rfl | ⟨i, -, rfl⟩
      · rw [(HasDerivAt.iterate 0 (hdf 0).hasDerivAt H.zero n).deriv, abs_pow]
        exact pow_lt_one₀ (abs_nonneg _) h0 (by omega)
      · rwa [H.deriv_cycle hfix i]
  have hCnn : ∀ c ∈ Cy, 0 ≤ c := fun c hc => (A.mem c hc).1
  have hcrit : ∃ c ∈ Cy, c ∈ closure (range fun j => f^[j + 1] D) := by
    obtain ⟨i, hi⟩ := H.critical_orbit_near hpM.2 hfix (fun i => hposi i p hp) hst
    exact ⟨_, hCp i, hi⟩
  obtain ⟨δ, κ, ε, W₁, hδ, -, hκ0, hκ1, hcon, hW, hG, hcap, hZ⟩ := exists_trap H A hcrit one_pos
  have hκ0' : 0 ≤ (1 + κ) / 2 := by linarith
  have hκ1' : (1 + κ) / 2 < 1 := by linarith
  -- the representatives
  obtain ⟨per, hperE⟩ : ∃ per : Fin (n + 3) → ℕ,
      per = fun j : Fin (n + 3) => if j.val = 0 then 1 else n := ⟨_, rfl⟩
  have hper0 : ∀ j, 0 < per j := by
    intro j
    rw [hperE]
    dsimp only
    split_ifs <;> omega
  have hpern : ∀ j, per j ≤ n := by
    intro j
    rw [hperE]
    dsimp only
    split_ifs <;> omega
  have haC : ∀ j, (a j).1 ∈ Cy ∧ (a j).2 ∈ Cy := by
    intro j
    rcases ha j with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨k, -, -, h⟩ <;> rw [h]
    · exact ⟨hC0, hC0⟩
    · exact ⟨hC0, hCp 0⟩
    · exact ⟨hCp 0, hC0⟩
    · exact ⟨hCp 0, hCp k⟩
  have hane : ∀ j, ∀ i, 0 < i → i < per j → (cp f 0)^[i] (a j) ≠ a j := by
    intro j i hi0 hi h
    rw [cp_zero_iter] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hj : j.val ≠ 0 := by
      intro hj
      rw [hperE] at hi
      simp only [hj, ite_true] at hi
      omega
    have hi' : i < n := hi.trans_le (hpern j)
    have hno : f^[i] p ≠ p := fun h => absurd (hinj i hi' 0 (by omega) h) hi0.ne'
    rcases ha j with ⟨h3, -⟩ | ⟨-, h3⟩ | ⟨-, h3⟩ | ⟨k, -, -, h3⟩
    · exact hj h3
    all_goals rw [h3] at h1 h2
    · exact hno h2
    · exact hno h1
    · exact hno h1
  have hast : ∀ j, |deriv (f^[per j]) (a j).1| < 1 ∧ |deriv (f^[per j]) (a j).2| < 1 := by
    intro j
    by_cases hj : j.val = 0
    · have h1 : per j = 1 := by
        rw [hperE]
        simp [hj]
      have h2 : a j = (0, 0) := by
        rcases ha j with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨k, -, h, -⟩
        · exact h
        all_goals omega
      rw [h1, h2, Function.iterate_one]
      exact ⟨h0, h0⟩
    · have h1 : per j = n := by
        rw [hperE]
        simp [hj]
      rw [h1]
      exact ⟨A.stab _ (haC j).1, A.stab _ (haC j).2⟩
  have hphase : ∀ i, ∀ l < n, ∀ l' < n, f^[i] p = p → f^[i] (f^[l] p) = f^[l'] p → l = l' := by
    intro i l hl l' hl' h1 h2
    refine hinj l hl l' hl' (Eq.trans ?_ h2)
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h1]
  have hdis : ∀ j k, j ≠ k → ∀ i, (cp f 0)^[i] (a j) ≠ a k := by
    intro j k hjk i h
    rw [cp_zero_iter] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply hjk
    apply Fin.ext
    have p1 := hz i
    have p2 := hposi i p hp
    rcases ha j with ⟨e1, h3⟩ | ⟨e1, h3⟩ | ⟨e1, h3⟩ | ⟨l, hl, e1, h3⟩ <;>
    rcases ha k with ⟨e2, h4⟩ | ⟨e2, h4⟩ | ⟨e2, h4⟩ | ⟨l', hl', e2, h4⟩ <;>
    rw [h3, h4] at h1 h2 <;> dsimp only at h1 h2 <;>
    first
      | omega
      | (exfalso; linarith)
      | (exfalso; linarith [hposi i _ (hposi l p hp)])
      | (exfalso; linarith [hposi l' p hp])
      | (have h7 := hphase i l hl l' hl' h1 h2; omega)
  have hreach : ∀ c : ℝ × ℝ, c.1 ∈ Cy → c.2 ∈ Cy → ∃ j i, (cp f 0)^[i] (a j) = c := by
    rintro ⟨c1, c2⟩ hc1 hc2
    have mk : ∀ m (hm : m < n + 3), (⟨m, hm⟩ : Fin (n + 3)).val = m := fun _ _ => rfl
    rcases hCcases c1 hc1 with h1 | ⟨i, hi, h1⟩ <;> rcases hCcases c2 hc2 with h2 | ⟨l, hl, h2⟩
    · refine ⟨⟨0, by omega⟩, 0, ?_⟩
      rcases ha ⟨0, by omega⟩ with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨k, -, h, -⟩
      · rw [Function.iterate_zero_apply, h, h1, h2]
      all_goals (rw [mk] at h; omega)
    · refine ⟨⟨1, by omega⟩, l, ?_⟩
      rcases ha ⟨1, by omega⟩ with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨k, -, h, -⟩
      · rw [mk] at h; omega
      · rw [cp_zero_iter, h, h1, ← h2, hz]
      all_goals (rw [mk] at h; omega)
    · refine ⟨⟨2, by omega⟩, i, ?_⟩
      rcases ha ⟨2, by omega⟩ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨k, -, h, -⟩
      · rw [mk] at h; omega
      · rw [mk] at h; omega
      · rw [cp_zero_iter, h, h2, ← h1, hz]
      · rw [mk] at h; omega
    · have hex : ∃ k < n, f^[i] (f^[k] p) = f^[l] p := by
        rcases le_or_gt i l with h | h
        · refine ⟨l - i, by omega, ?_⟩
          rw [← Function.iterate_add_apply, show i + (l - i) = l by omega]
        · refine ⟨l + n - i, by omega, ?_⟩
          rw [← Function.iterate_add_apply, show i + (l + n - i) = l + n by omega,
            Function.iterate_add_apply, hfix]
      obtain ⟨k, hk, hk2⟩ := hex
      refine ⟨⟨k + 3, by omega⟩, i, ?_⟩
      rcases ha ⟨k + 3, by omega⟩ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨k', -, h, h3⟩
      · rw [mk] at h; omega
      · rw [mk] at h; omega
      · rw [mk] at h; omega
      · rw [mk] at h
        obtain rfl : k = k' := by omega
        rw [cp_zero_iter, h3, ← h1, ← h2]
        exact Prod.ext rfl hk2
  -- the continuations
  have hgood := eventually_good hf H.nonneg A hκ0 hκ1 hδ hcon
  obtain ⟨ε0, hε0, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hgood
  have hε0' : (0 : ℝ) < ε0 := hε0
  have hgood0 : Good f n Cy δ ((1 + κ) / 2) 0 := hsub ⟨le_rfl, hε0'⟩
  have hspec : ∀ d, Good f n Cy δ ((1 + κ) / 2) d → ∀ c : ℝ × ℝ, c.1 ∈ Cy → c.2 ∈ Cy →
      Qf f n δ d c ∈ Bx δ c ∧ (cp f d)^[n] (Qf f n δ d c) = Qf f n δ d c :=
    fun d hd c hc1 hc2 => qf_spec hd hκ0' hκ1' hδ hCnn hc1 hc2
  have hself : ∀ c : ℝ × ℝ, c.1 ∈ Cy → c.2 ∈ Cy → c ∈ Bx δ c := fun c hc1 hc2 =>
    ⟨Metric.mem_closedBall_self hδ.le, hCnn _ hc1, hCnn _ hc2⟩
  have hq0 : ∀ c : ℝ × ℝ, c.1 ∈ Cy → c.2 ∈ Cy → Qf f n δ 0 c = c := by
    intro c hc1 hc2
    have h1 := hspec 0 hgood0 c hc1 hc2
    refine good_unique hgood0 hκ1' hc1 hc2 h1.1 (hself c hc1 hc2) h1.2 ?_
    rw [cp_zero_iter, A.fix _ hc1, A.fix _ hc2]
  have hcQ : ∀ c : ℝ × ℝ, c.1 ∈ Cy → c.2 ∈ Cy →
      ContinuousOn (fun d => Qf f n δ d c) (Ico 0 ε0) := fun c hc1 hc2 =>
    qf_continuousOn hf hκ0' hκ1' hδ hCnn (fun d hd => hsub hd) hc1 hc2
  have hqt : ∀ j, Tendsto (fun d => Qf f n δ d (a j)) (𝓝[≥] 0) (𝓝 (a j)) := by
    intro j
    have h1 := hcQ (a j) (haC j).1 (haC j).2 0 ⟨le_rfl, hε0'⟩
    rw [ContinuousWithinAt, nhdsWithin_Ico_eq_nhdsGE hε0', hq0 _ (haC j).1 (haC j).2] at h1
    exact h1
  have hid : Tendsto (fun d : ℝ => d) (𝓝[≥] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hqi : ∀ j m, Tendsto (fun d => (cp f d)^[m] (Qf f n δ d (a j))) (𝓝[≥] 0)
      (𝓝 ((cp f 0)^[m] (a j))) := fun j m =>
    ((contDiff_cp hf m).continuous.tendsto (0, a j)).comp (hid.prodMk_nhds (hqt j))
  -- properties that hold for weak coupling
  have ev1 : ∀ᶠ d in 𝓝[≥] (0 : ℝ), ∀ j, ∀ i ∈ Finset.range n, 0 < i → i < per j →
      (cp f d)^[i] (Qf f n δ d (a j)) ≠ Qf f n δ d (a j) := by
    refine eventually_all.2 fun j => (Filter.eventually_all_finset _).2 fun i _ => ?_
    by_cases hi : 0 < i ∧ i < per j
    · filter_upwards [eventually_ne_of_tendsto (hqi j i) (hqt j) (hane j i hi.1 hi.2)] with d hd _ _
      exact hd
    · exact Eventually.of_forall fun d h1 h2 => absurd ⟨h1, h2⟩ hi
  have ev2 : ∀ᶠ d in 𝓝[≥] (0 : ℝ), ∀ j,
      |(fderiv ℝ ((cp f d)^[per j]) (Qf f n δ d (a j)) (1, 0)).1| +
          |(fderiv ℝ ((cp f d)^[per j]) (Qf f n δ d (a j)) (0, 1)).1| < 1 ∧
        |(fderiv ℝ ((cp f d)^[per j]) (Qf f n δ d (a j)) (1, 0)).2| +
          |(fderiv ℝ ((cp f d)^[per j]) (Qf f n δ d (a j)) (0, 1)).2| < 1 := by
    refine eventually_all.2 fun j => ?_
    have h1 : Tendsto (fun d => fderiv ℝ ((cp f d)^[per j]) (Qf f n δ d (a j))) (𝓝[≥] 0)
        (𝓝 (fderiv ℝ ((cp f 0)^[per j]) (a j))) :=
      ((continuous_fderiv_cp hf (per j)).tendsto (0, a j)).comp (hid.prodMk_nhds (hqt j))
    have h2 : ∀ v : ℝ × ℝ,
        Tendsto (fun d => fderiv ℝ ((cp f d)^[per j]) (Qf f n δ d (a j)) v) (𝓝[≥] 0)
          (𝓝 (fderiv ℝ ((cp f 0)^[per j]) (a j) v)) := fun v =>
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).continuous.tendsto _).comp h1
    obtain ⟨e1, e2⟩ := fderiv_cp_zero hf (per j) (a j)
    have h3 := h2 (1, 0)
    have h4 := h2 (0, 1)
    rw [e1] at h3
    rw [e2] at h4
    have g1 := (((continuous_fst.tendsto _).comp h3).abs).add
      (((continuous_fst.tendsto _).comp h4).abs)
    have g2 := (((continuous_snd.tendsto _).comp h3).abs).add
      (((continuous_snd.tendsto _).comp h4).abs)
    exact (g1.eventually_lt_const (by simpa using (hast j).1)).and
      (g2.eventually_lt_const (by simpa using (hast j).2))
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.1 hUopen
  have hVU : ∀ z ∈ quadrant, z ∈ V ↔ z ∈ U := fun z hz => Set.ext_iff.1 hV ⟨z, hz⟩
  have ev3 : ∀ᶠ d in 𝓝[≥] (0 : ℝ), ∀ j, ∀ i ∈ Finset.range n,
      (cp f d)^[i] (Qf f n δ d (a j)) ∈ V := by
    refine eventually_all.2 fun j => (Filter.eventually_all_finset _).2 fun i _ => ?_
    have haq : a j ∈ quadrant := ⟨hCnn _ (haC j).1, hCnn _ (haC j).2⟩
    have hap : a j ∈ Function.periodicPts (cp f 0) := by
      refine ⟨n, hn, ?_⟩
      rw [Function.IsPeriodicPt, Function.IsFixedPt, cp_zero_iter, A.fix _ (haC j).1,
        A.fix _ (haC j).2]
    have h1 : (cp f 0)^[i] (a j) ∈ V :=
      (hVU _ (cp_mem_quadrant H.nonneg le_rfl zero_le_one i haq)).2
        (hU j _ (Function.iterate_mem_periodicOrbit hap i))
    exact (hqi j i).eventually (hVo.mem_nhds h1)
  have ev4 : ∀ᶠ d in 𝓝[≥] (0 : ℝ), ∀ j k, j ≠ k → ∀ i ∈ Finset.range n,
      (cp f d)^[i] (Qf f n δ d (a j)) ≠ Qf f n δ d (a k) := by
    refine eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases hjk : j = k
    · exact Eventually.of_forall fun d h => absurd hjk h
    · have h1 := (Filter.eventually_all_finset (Finset.range n)).2 fun i _ =>
        eventually_ne_of_tendsto (hqi j i) (hqt k) (hdis j k hjk i)
      filter_upwards [h1] with d hd _
      exact hd
  have e01 : ∀ᶠ d in 𝓝[≥] (0 : ℝ), d < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)
  have ev5 : ∀ᶠ d in 𝓝[≥] (0 : ℝ), ∀ c ∈ Cy ×ˢ Cy, ∃ j i,
      (cp f d)^[i] (Qf f n δ d (a j)) = Qf f n δ d c := by
    refine (Filter.eventually_all_finset _).2 fun c hc => ?_
    obtain ⟨hc1, hc2⟩ := Finset.mem_product.1 hc
    obtain ⟨j, i, hji⟩ := hreach c hc1 hc2
    have h1 := hqi j i
    rw [hji] at h1
    filter_upwards [hgood, e01, self_mem_nhdsWithin,
      h1.eventually (Metric.closedBall_mem_nhds c hδ)] with d hd hd1 hd0 hball
    have h2 := hspec d hd (a j) (haC j).1 (haC j).2
    have h3 := hspec d hd c hc1 hc2
    refine ⟨j, i, good_unique hd hκ1' hc1 hc2
      ⟨hball, cp_mem_quadrant H.nonneg hd0 hd1.le i h2.1.2⟩ h3.1 ?_ h3.2⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h2.2]
  have ev6 := ae_capture H hf A hδ hκ0 hκ1 hcon hW hG hcap hZ
  obtain ⟨ε1, hε1, hsub1⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (hgood.and (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and ev6))))))
  have hε1' : (0 : ℝ) < ε1 := hε1
  have hcyc : ∀ d ∈ Ico 0 (min ε1 (1 / 2)),
      (∀ j, Function.minimalPeriod (cp f d) (Qf f n δ d (a j)) =
          (if j.val = 0 then 1 else n) ∧
        IsLinearlyStableCycle (cp f d) (Qf f n δ d (a j)) ∧
        ∀ z ∈ Function.periodicOrbit (cp f d) (Qf f n δ d (a j)), z ∈ quadrant ∧ z ∈ U) ∧
      Function.Injective (fun j => Function.periodicOrbit (cp f d) (Qf f n δ d (a j))) := by
    intro d hd
    obtain ⟨g, e1, e2, e3, e4, -, -⟩ := hsub1 ⟨hd.1, hd.2.trans_le (min_le_left _ _)⟩
    have hd1 : d ≤ 1 := by linarith [hd.2.trans_le (min_le_right _ _)]
    have hsp := fun j => hspec d g (a j) (haC j).1 (haC j).2
    have hQfix : ∀ j, (cp f d)^[per j] (Qf f n δ d (a j)) = Qf f n δ d (a j) := by
      intro j
      by_cases hj : j.val = 0
      · have h1 : per j = 1 := by
          rw [hperE]
          simp [hj]
        have h2 : a j = (0, 0) := by
          rcases ha j with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨k, -, h, -⟩
          · exact h
          all_goals omega
        have h3 : Qf f n δ d (a j) = (0, 0) := by
          refine good_unique g hκ1' (haC j).1 (haC j).2 (hsp j).1 ?_ (hsp j).2 ?_
          · rw [← h2]
            exact hself _ (haC j).1 (haC j).2
          · rw [cp_diag, hz]
        rw [h1, h3, cp_diag, hz]
      · have h1 : per j = n := by
          rw [hperE]
          simp [hj]
        rw [h1]
        exact (hsp j).2
    have hmin : ∀ j, Function.minimalPeriod (cp f d) (Qf f n δ d (a j)) = per j := fun j =>
      minimalPeriod_eq (hper0 j) (hQfix j) fun i h1 h2 =>
        e1 j i (Finset.mem_range.2 (h2.trans_le (hpern j))) h1 h2
    have hpp : ∀ j, Qf f n δ d (a j) ∈ Function.periodicPts (cp f d) := fun j =>
      ⟨per j, hper0 j, hQfix j⟩
    have hred : ∀ j i, (cp f d)^[i % n] (Qf f n δ d (a j)) =
        (cp f d)^[i] (Qf f n δ d (a j)) := fun j i =>
      Function.IsPeriodicPt.iterate_mod_apply (hsp j).2 i
    refine ⟨fun j => ⟨(hmin j).trans (by rw [hperE]), ⟨hpp j, ?_, fun μ hμ => ?_⟩, fun z hz => ?_⟩,
      fun j k hjk => ?_⟩
    · exact differentiable_cp hf _ d _
    · unfold returnMatrix at hμ
      rw [hmin] at hμ
      exact norm_lt_one_of_mem_spectrum (e2 j).1 (e2 j).2 hμ
    · obtain ⟨i, rfl⟩ := (Function.mem_periodicOrbit_iff (hpp j)).1 hz
      have hq := cp_mem_quadrant H.nonneg hd.1 hd1 i (hsp j).1.2
      refine ⟨hq, (hVU _ hq).1 ?_⟩
      rw [← hred]
      exact e3 j _ (Finset.mem_range.2 (Nat.mod_lt _ hn))
    · by_contra hne
      have h1 : Qf f n δ d (a k) ∈ Function.periodicOrbit (cp f d) (Qf f n δ d (a j)) := by
        have h2 : Function.periodicOrbit (cp f d) (Qf f n δ d (a j)) =
            Function.periodicOrbit (cp f d) (Qf f n δ d (a k)) := hjk
        rw [h2]
        exact Function.self_mem_periodicOrbit (hpp k)
      obtain ⟨i, hi⟩ := (Function.mem_periodicOrbit_iff (hpp j)).1 h1
      rw [← hred] at hi
      exact e4 j k hne _ (Finset.mem_range.2 (Nat.mod_lt _ hn)) hi
  have hεpos : 0 < min ε1 (1 / 2) := lt_min hε1' (by norm_num)
  have hq0' : (fun j => Qf f n δ 0 (a j)) = a := funext fun j => hq0 _ (haC j).1 (haC j).2
  have hzero := hcyc 0 ⟨le_rfl, hεpos⟩
  refine ⟨fun j => ?_, ?_, min ε1 (min ε0 (1 / 2)), lt_min hε1' (lt_min hε0' (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), fun d j => Qf f n δ d (a j), fun j => ⟨?_, ?_⟩,
    fun d hd0 hd => ?_⟩
  · have h1 := hzero.1 j
    rw [hq0 _ (haC j).1 (haC j).2] at h1
    exact ⟨h1.1, h1.2.1⟩
  · have h1 : ∀ j, Qf f n δ 0 (a j) = a j := fun j => hq0 _ (haC j).1 (haC j).2
    simpa only [h1] using hzero.2
  · exact hq0 _ (haC j).1 (haC j).2
  · exact (hcQ _ (haC j).1 (haC j).2).mono
      (Ico_subset_Ico_right ((min_le_right _ _).trans (min_le_left _ _)))
  have hdI : d ∈ Ico 0 (min ε1 (1 / 2)) := ⟨hd0.le, lt_min (hd.trans_le (min_le_left _ _))
    (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨g, -, -, -, -, e5, e6⟩ := hsub1 ⟨hdI.1, hdI.2.trans_le (min_le_left _ _)⟩
  have hd1 : d ≤ 1 := by linarith [hdI.2.trans_le (min_le_right _ _)]
  have hcycd := hcyc d hdI
  refine ⟨hcycd.1, hcycd.2, ?_, fun hpow hfin => ?_⟩
  · filter_upwards [e6] with z hz
    obtain ⟨hzQ, t0, ⟨c1, hc1, h1⟩, ⟨c2, hc2, h2⟩⟩ := hz
    obtain ⟨j, i, hji⟩ := e5 (c1, c2) (Finset.mem_product.2 ⟨hc1, hc2⟩)
    have h3 := hspec d g (c1, c2) hc1 hc2
    have hw : (cp f d)^[t0] z ∈ Bx δ (c1, c2) :=
      ⟨Metric.mem_closedBall.2 (max_le h1 h2), cp_mem_quadrant H.nonneg hd0.le hd1 t0 hzQ⟩
    refine ⟨j, (tendsto_add_atTop_iff_nat t0).1 ?_⟩
    refine squeeze_zero (fun _ => Metric.infDist_nonneg) (fun s => ?_)
      (good_tendsto hf hn g hκ0' hκ1' hc1 hc2 hw h3.1 h3.2)
    rw [Function.iterate_add_apply]
    refine Metric.infDist_le_dist_of_mem ?_
    rw [← hji, ← Function.iterate_add_apply]
    exact Function.iterate_mem_periodicOrbit (hcycd.1 j).2.1.1 _
  · have hinf := (infinite_periodic H.continuous hn hper hpow (l := 0) (u := M)
      fun i => H.iter_mem hpM i).sdiff Cy.finite_toSet
    have hcf : ∀ C : Cycle (ℝ × ℝ), {x : ℝ | (x, x) ∈ C}.Finite := by
      intro C
      have h1 : {z | z ∈ C}.Finite := by
        induction C using Quotient.inductionOn' with
        | h l => exact List.finite_toSet l
      exact h1.preimage (f := fun x : ℝ => (x, x)) fun x _ y _ h => congrArg Prod.fst h
    refine hinf ((hfin.biUnion fun C _ => hcf C).subset fun x hx => ?_)
    have h1 := unstable_diag hf d hx.1.2
      (repelling H A hδ hκ0 hκ1 hcon hG hcap hZ hx.1.1 hx.1.2 hx.2)
    exact mem_biUnion (x := Function.periodicOrbit (cp f d) (x, x))
      ⟨(x, x), ⟨hx.1.1.1, hx.1.1.1⟩, h1, rfl⟩ (Function.self_mem_periodicOrbit h1.1)

/-- **Attractors of two weakly coupled Allee patches.** Suppose `r > 0`, `0 < A < K`, and
the local map has a positive linearly stable orbit of exact period `n ≥ 1`. The uncoupled
representatives generate `n + 3` distinct stable cycles. In every open neighborhood `U` of
their union, sufficiently small positive dispersal has `n + 3` distinct linearly stable
periodic-orbit continuations, and Lebesgue-almost every nonnegative initial state approaches
one of these cycles. If `n` is not a power of two, there are infinitely many distinct
linearly unstable periodic orbits in the nonnegative quadrant.

Openness is relative to the nonnegative quadrant. Continuations are continuous branches of
periodic points with the same minimal periods, starting at the uncoupled representatives.
Convergence means that distance to the finite periodic orbit tends to zero; it does not
require a trajectory of period greater than one to tend to a single point. Linear stability
and instability refer to the complex eigenvalues of the minimal-period return derivative.

Source: I. Vortkamp, S. J. Schreiber, A. Hastings, and F. M. Hilker,
"Multiple Attractors and Long Transients in Spatially Structured Populations with an Allee
Effect", Bulletin of Mathematical Biology (2020),
https://doi.org/10.1007/s11538-020-00750-x. -/
public theorem weak_coupling_attractors
    (r A K p : ℝ) (n : ℕ) (hr : 0 < r) (hA : 0 < A) (hAK : A < K)
    (hp : 0 < p) (hn : 1 ≤ n)
    (hperiod : Function.minimalPeriod (alleeMap r A K) p = n)
    (hstable : |deriv ((alleeMap r A K)^[n]) p| < 1)
    (U : Set (ℝ × ℝ))
    (hUopen : IsOpen (Subtype.val ⁻¹' U : Set {z : ℝ × ℝ // z ∈ quadrant}))
    (hU : ∀ j : Fin (n + 3), ∀ z ∈ Function.periodicOrbit (coupledMap r A K 0)
      (uncoupledRepresentative r A K p n j), z ∈ U) :
    let F := coupledMap r A K
    let a := uncoupledRepresentative r A K p n
    (∀ j, Function.minimalPeriod (F 0) (a j) = (if j.val = 0 then 1 else n) ∧
      IsLinearlyStableCycle (F 0) (a j)) ∧
    Function.Injective (fun j => Function.periodicOrbit (F 0) (a j)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ q : ℝ → Fin (n + 3) → ℝ × ℝ,
        (∀ j, q 0 j = a j ∧ ContinuousOn (fun d => q d j) (Ico 0 ε)) ∧
        ∀ d : ℝ, 0 < d → d < ε →
          (∀ j, Function.minimalPeriod (F d) (q d j) = (if j.val = 0 then 1 else n) ∧
            IsLinearlyStableCycle (F d) (q d j) ∧
            ∀ z ∈ Function.periodicOrbit (F d) (q d j), z ∈ quadrant ∧ z ∈ U) ∧
          Function.Injective (fun j => Function.periodicOrbit (F d) (q d j)) ∧
          (∀ᵐ z ∂(volume.restrict quadrant), ∃ j : Fin (n + 3),
            Tendsto (fun t : ℕ => Metric.infDist ((F d)^[t] z)
              {w | w ∈ Function.periodicOrbit (F d) (q d j)}) atTop (𝓝 0)) ∧
          ((∀ k : ℕ, n ≠ 2 ^ k) →
            Set.Infinite {C : Cycle (ℝ × ℝ) | ∃ z ∈ quadrant,
              IsLinearlyUnstableCycle (F d) z ∧ C = Function.periodicOrbit (F d) z}) := by
  have hFE : coupledMap r A K = cp (alleeMap r A K) := rfl
  obtain ⟨f', N, D, M, H, h0⟩ := exists_umap hr hA (hA.trans hAK)
  rw [hFE] at hU
  intro F a
  refine main_aux H (contDiff_alleeMap r A K) ?_ (fun x hx => mul_pos hx (Real.exp_pos _)) hp hn
    hperiod hstable ?_ hUopen hU
  · rw [(H.der 0).deriv, h0, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (by linarith)
  · rintro ⟨j, hj⟩
    rcases j with _ | _ | _ | k
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl, rfl⟩))

end WantedExt.Biology.AlleeTwoPatchAttractorsWanted
