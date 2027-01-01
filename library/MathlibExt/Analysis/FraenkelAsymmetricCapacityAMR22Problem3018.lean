/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Capacity of asymmetric convex sets (Hayman–Lingham Problem 3.18)

W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Problem 3.18 (E. Fraenkel):
the set `E` of least capacity `C` and given volume is a ball. If `E` displays some measure of
asymmetry (for instance, if every ball with the same volume as `E` contains a minimum proportion `δ`
in the complement of `E`), can one obtain a lower bound for the capacity of `E` which exceeds `C` by
some positive function of `δ`?
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Measure
import MathlibExt.Analysis.AsymmetricCapacity.Energy
import MathlibExt.Analysis.AsymmetricCapacity.Radial

/-!
## Proof

For a smooth admissible function, compare its superlevels with equal-volume balls
by applying Brunn–Minkowski to pairs of halfspace cuts. The resulting bounds on
projected distributions yield an improved outer growth estimate for levels close in
volume to the obstacle. Summation over level strips gives the lower energy bound.
Smooth radial competitors give the corresponding upper bound for the ball.
-/

@[expose] public section

namespace MathlibExt.Analysis.FraenkelAsymmetricCapacityAMR22Problem3018Wanted

/-!
Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 3.18 (E. Fraenkel). UnsolvedMath record UM-02303018
(`AMR-022-3018`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Dimension `N ≥ 3` with the Newtonian capacity `cap(E) = inf ∫ ‖∇u‖²` over smooth compactly supported
`u ≥ 1` on `E` (De Philippis–Marini–Mukoseeva, arXiv:1901.11309, (1.1)); `C = cap(B_r)` for a ball
`B_r` with the volume of `E`. The target is the theorem that the list's Update 3.18 records in the
problem's own terms: for convex sets in dimension `n ≥ 3`, `cap E ≥ C(1 + kδ^{n+1})` with `k > 0`
depending only on `n`, where every ball with the volume of `E` has at least the proportion `δ ≥ 0`
of its volume outside `E` (the problem's example of asymmetry); `E` ranges over bounded convex sets.
Not formalized: the planar case (the update's bound for general sets in the plane, stated with the
logarithmic capacity, which Mathlib lacks) and non-convex sets in dimension `N ≥ 3`, for which the
list records no answer. Fusco–Maggi–Pratelli (Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 8 (2009))
bound `cap(Ω) - cap(B_r)` below by a power of the Fraenkel asymmetry of an open set `Ω`; the list's
update does not record that result, and passing from the Fraenkel asymmetry to the problem's `δ`
would be our own step, so it is not a target.
-/

open MeasureTheory Metric
open scoped ContDiff

/-- The Newtonian capacity of `E ⊆ ℝᴺ`: the infimum, taken in `ℝ`, of the Dirichlet energies
`∫ ‖∇u‖²` of smooth compactly supported functions `u` with `u ≥ 1` on `E`. When there is no such
`u`, as for every unbounded `E` and in particular `E = ℝᴺ` (`N ≥ 1`), the infimum of the empty set
is read as `0`, which is not the classical capacity. For bounded `E` in dimension `N ≥ 3`, the
setting of Fraenkel's question, it is the classical Newtonian capacity of the closure of `E` in this
normalization (each such `u` is continuous, so `u ≥ 1` on the closure). -/
noncomputable def capacity {N : ℕ} (E : Set (EuclideanSpace ℝ (Fin N))) : ℝ :=
  sInf {c | ∃ u : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
    (∀ x ∈ E, 1 ≤ u x) ∧ c = ∫ x, ‖fderiv ℝ u x‖ ^ 2}

/-- Hall–Hayman–Weitsman's answer to Fraenkel's question for convex sets (Hayman–Lingham
Update 3.18), in dimension `N ≥ 3`: there is `k > 0` such that every bounded convex set `E` for
which every ball with the same volume as `E` has at least the proportion `δ ≥ 0` of its volume
outside `E` has capacity at least `C (1 + k δ^{N+1})`, where `C` is the capacity of a ball with
the same volume as `E`. -/
def convexAsymmetricCapacityBound : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ k : ℝ, 0 < k ∧
    ∀ E : Set (EuclideanSpace ℝ (Fin N)), Convex ℝ E → Bornology.IsBounded E →
      ∀ r δ : ℝ, 0 ≤ δ → volume (ball (0 : EuclideanSpace ℝ (Fin N)) r) = volume E →
        (∀ x, ENNReal.ofReal δ * volume (ball x r) ≤ volume (ball x r \ E)) →
          capacity (ball (0 : EuclideanSpace ℝ (Fin N)) r) * (1 + k * δ ^ (N + 1)) ≤ capacity E

private lemma capacity_le_energy {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (he : ∀ x ∈ E, 1 ≤ u x) : capacity E ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  refine csInf_le ?_ ⟨u, hu, hs, he, rfl⟩
  exact ⟨0, by rintro _ ⟨v, _, _, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩

private lemma le_capacity {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded E) {B : ℝ}
    (h : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∀ x ∈ E, 1 ≤ u x) → B ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2) : B ≤ capacity E := by
  obtain ⟨s, hs, hE⟩ := hb.subset_ball_lt 0 0
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨s, s + 1, hs, lt_add_one _⟩
  refine le_csInf ⟨_, f, f.contDiff, f.hasCompactSupport, ?_, rfl⟩ ?_
  · exact fun x hx ↦ (f.one_of_mem_closedBall (ball_subset_closedBall (hE hx))).ge
  · rintro _ ⟨v, hv, hc, he, rfl⟩
    exact h v hv hc he

private lemma capacity_empty_le_zero (n : ℕ) :
    capacity (∅ : Set (EuclideanSpace ℝ (Fin n))) ≤ 0 := by
  have hs : HasCompactSupport (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)
  simpa using capacity_le_energy contDiff_const hs (E := ∅) (by simp)

/--
Resolved true for convex sets in dimension `N ≥ 3`: Hall, Hayman and Weitsman obtain `cap E ≥ C (1 +
k δ^{N+1})`, with `k > 0` depending only on the dimension, for every convex set `E` whose
same-volume balls all have at least the proportion `δ` of their volume outside `E` (the list's
Update 3.18). Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200, Problem 3.18 (E. Fraenkel); resolution: R. R. Hall, W.
K. Hayman and A. W. Weitsman, On asymmetry and capacity, J. Analyse Math. 56 (1991), 87–123, DOI
10.1007/BF02820461, as recorded in Hayman–Lingham, Update 3.18, https://arxiv.org/abs/1809.07200.
-/
public theorem convexAsymmetricCapacityBound_holds : convexAsymmetricCapacityBound := by
  intro n hn
  obtain ⟨k, hk, henergy⟩ := AsymmetricCapacity.exists_energy_factor hn
  refine ⟨k, hk, ?_⟩
  intro E hconv hb r δ hδ hvol hmiss
  have hfac : 0 ≤ 1 + k * δ ^ (n + 1) := by positivity
  apply le_capacity hb
  intro u hu hs hE
  by_cases hr : 0 < r
  · let : NeZero n := ⟨by omega⟩
    have hae : E =ᵐ[volume] closure E := by
      have hempty : E \ closure E = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hx.2 (subset_closure hx.1)
      refine ae_eq_set.mpr ⟨by rw [hempty, measure_empty], ?_⟩
      have hsub : closure E \ E ⊆ frontier E := fun _ hx ↦
        ⟨hx.1, fun hi ↦ hx.2 (interior_subset hi)⟩
      exact measure_mono_null hsub (hconv.addHaar_frontier volume)
    have hv : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) = volume.real (closure E) :=
      (congrArg ENNReal.toReal hvol).trans (measureReal_congr hae)
    have hpos : 0 < volume.real (closure E) := hv ▸
      ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
    have hm (x : EuclideanSpace ℝ (Fin n)) :
        δ * volume.real (closure E) ≤ volume.real (ball x r \ closure E) := by
      have hx := ENNReal.toReal_mono (measure_ne_top_of_subset Set.sdiff_subset
        measure_ball_lt_top.ne) (hmiss x)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ] at hx
      have hball : volume.real (ball x r) = volume.real (closure E) := by
        rw [← hv, measureReal_def, measureReal_def, Measure.addHaar_ball _ x hr.le,
          Measure.addHaar_ball _ 0 hr.le]
      have hdiff : ball x r \ E =ᵐ[volume] ball x r \ closure E := by
        filter_upwards [hae] with z hz
        exact and_congr Iff.rfl (not_congr hz)
      rw [← hball, ← measureReal_congr hdiff]
      exact hx
    have hδ' : δ ≤ 1 := by
      apply le_of_mul_le_mul_right _ hpos
      rw [one_mul]
      exact (hm 0).trans ((measureReal_mono Set.sdiff_subset measure_ball_lt_top.ne).trans_eq hv)
    have hclosure : ∀ x ∈ closure E, 1 ≤ u x :=
      fun _ hx ↦ closure_minimal (show E ⊆ {x | 1 ≤ u x} from fun x hx ↦ hE x hx)
        (isClosed_le continuous_const hu.continuous) hx
    have hball := AsymmetricCapacity.ball_energy_bound hn hr
      (B := capacity (ball (0 : EuclideanSpace ℝ (Fin n)) r))
      (fun _ hv' hs' he' ↦ capacity_le_energy hv' hs' he')
    rw [hv] at hball
    exact (mul_le_mul_of_nonneg_right hball hfac).trans
      (henergy (closure E) hb.isCompact_closure hconv.closure hpos r δ hr hδ hδ' hv hm
        u hu hs hclosure)
  · rw [ball_eq_empty.mpr (not_lt.mp hr)]
    exact (mul_nonpos_of_nonpos_of_nonneg (capacity_empty_le_zero n) hfac).trans
      (integral_nonneg fun _ ↦ sq_nonneg _)

end MathlibExt.Analysis.FraenkelAsymmetricCapacityAMR22Problem3018Wanted
