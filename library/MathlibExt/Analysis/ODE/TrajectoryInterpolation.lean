/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Simultaneous observations of scalar ODE trajectories

Two solutions of the same scalar differential equation have the same derivative whenever they
meet. Their lower and upper envelopes are again solutions, including at such contacts.
This gives an exact compatibility test for interval observations: test every ordered pair,
using just the lower bound at the first time and the upper bound at the second. For infinitely
many observations the same criterion holds if the admissible family is pointwise compact.
-/

public section

open Set Filter Finset
open scoped Topology

namespace MathlibExt.TrajectoryInterpolation

/-- **Scalar trajectories with time-dependent state restrictions.**
For a real time set $T$, a scalar drift $F(t,y)$, and allowed sets $B(t)\subseteq\mathbb R$,
this is the family of real paths $u$ on the line satisfying $u(t)\in B(t)$ everywhere and
$u'=F(t,u)$ within $T$ at each of its points. Outside $T$ only the state restriction applies.

Source: defined here. -/
@[expose] def trajectories (T : Set ℝ) (F : ℝ → ℝ → ℝ) (B : ℝ → Set ℝ) : Set (ℝ → ℝ) :=
  {u | (∀ t, u t ∈ B t) ∧ ∀ t ∈ T, HasDerivWithinAt u (F t (u t)) T t}

variable {T : Set ℝ} {F : ℝ → ℝ → ℝ} {B : ℝ → Set ℝ}

private lemma deriv_min {u v : ℝ → ℝ} {x : ℝ}
    (hu : HasDerivWithinAt u (F x (u x)) T x) (hv : HasDerivWithinAt v (F x (v x)) T x) :
    HasDerivWithinAt (u ⊓ v) (F x ((u ⊓ v) x)) T x := by
  rcases lt_trichotomy (u x) (v x) with h | h | h
  · have near := hu.continuousWithinAt.tendsto.eventually_lt hv.continuousWithinAt.tendsto h
    change HasDerivWithinAt _ (F x (min (u x) (v x))) _ _; rw [min_eq_left h.le]
    exact hu.congr_of_eventuallyEq (near.mono fun y hy ↦ min_eq_left hy.le) (min_eq_left h.le)
  · have eq : (u ⊓ v) x = u x := min_eq_left h.le
    rw [eq, hasDerivWithinAt_iff_tendsto_slope]; rw [← h] at hv
    have a := hasDerivWithinAt_iff_tendsto_slope.mp hu
    have b := hasDerivWithinAt_iff_tendsto_slope.mp hv
    have sel := (a.mono_left inf_le_left).if (p := fun y ↦ u y ≤ v y) (b.mono_left inf_le_left)
    apply sel.congr; intro y; simp only [slope_def_field, eq]; split <;> rename_i hy
    · rw [Pi.inf_apply, min_eq_left hy]
    · rw [Pi.inf_apply, min_eq_right (le_of_not_ge hy), h]
  · have near := hv.continuousWithinAt.tendsto.eventually_lt hu.continuousWithinAt.tendsto h
    change HasDerivWithinAt _ (F x (min (u x) (v x))) _ _; rw [min_eq_right h.le]
    exact hv.congr_of_eventuallyEq (near.mono fun y hy ↦ min_eq_right hy.le) (min_eq_right h.le)

/-- **Upper and lower envelopes of two constrained scalar trajectories remain trajectories.**
For real time, two solutions of the same scalar drift within the same time set, obeying the
same state restrictions everywhere, have pointwise minimum and maximum satisfying those same
conditions. No uniqueness, continuity of the drift, or convexity of the allowed states is needed.

Source: proved here. -/
theorem envelopes {u v : ℝ → ℝ} (hu : u ∈ trajectories T F B) (hv : v ∈ trajectories T F B) :
    u ⊓ v ∈ trajectories T F B ∧ u ⊔ v ∈ trajectories T F B := by
  constructor
  · refine ⟨fun t ↦ ?_, fun t ht ↦ deriv_min (hu.2 t ht) (hv.2 t ht)⟩
    rcases min_choice (u t) (v t) with h | h
    · simpa only [Pi.inf_apply, h] using hu.1 t
    · simpa only [Pi.inf_apply, h] using hv.1 t
  · refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
    · rcases max_choice (u t) (v t) with h | h
      · simpa only [Pi.sup_apply, h] using hu.1 t
      · simpa only [Pi.sup_apply, h] using hv.1 t
    · have h := ((hu.2 t ht).add (hv.2 t ht)).sub (deriv_min (hu.2 t ht) (hv.2 t ht))
      have path : u + v - (u ⊓ v) = u ⊔ v := by
        funext z; change u z + v z - min (u z) (v z) = max (u z) (v z)
        linarith [min_add_max (u z) (v z)]
      rw [path] at h; rcases le_total (u t) (v t) with q | q
      · simpa [Pi.inf_apply, Pi.sup_apply, min_eq_left q, max_eq_right q] using h
      · simpa [Pi.inf_apply, Pi.sup_apply, min_eq_right q, max_eq_left q] using h

private lemma finite_witness {ι : Type*} [Finite ι] [Nonempty ι] (t l r : ι → ℝ)
    (pair : ∀ i j, ∃ u ∈ trajectories T F B, l i ≤ u (t i) ∧ u (t j) ≤ r j) :
    ∃ u ∈ trajectories T F B, ∀ i, l i ≤ u (t i) ∧ u (t i) ≤ r i := by
  classical
  let _ := Fintype.ofFinite ι
  choose f hmem hlo hhi using pair
  let row i := univ.inf' univ_nonempty (f i)
  have hr i : row i ∈ trajectories T F B := inf'_mem _ (fun _ ha _ hb ↦ (envelopes ha hb).1)
    _ _ _ (fun j _ ↦ hmem i j)
  refine ⟨univ.sup' univ_nonempty row, sup'_mem _ (fun _ ha _ hb ↦ (envelopes ha hb).2)
    _ _ _ (fun i _ ↦ hr i), fun i ↦ ⟨?_, ?_⟩⟩
  · rw [Finset.sup'_apply]; apply le_trans _ (le_sup' (fun k ↦ row k (t i)) (mem_univ i))
    dsimp only [row]; rw [Finset.inf'_apply]; exact le_inf' _ _ fun j _ ↦ hlo i j
  · rw [Finset.sup'_apply]; apply sup'_le; intro j _; dsimp only [row]; rw [Finset.inf'_apply]
    exact (inf'_le (fun k ↦ f j k (t i)) (mem_univ i)).trans (hhi j i)

/-- **Ordered pairs decide the feasibility of finitely many scalar ODE observations.**
Take finitely many labeled times and lower and upper bounds for a nonempty family of all real
solutions of a scalar ODE within a time set with common pointwise state restrictions. One path
meets every observation exactly when each lower bound and each upper bound, including bounds
with the same label, can be met together by some admissible path. Labels may repeat a time.

Source: proved here. -/
theorem finite_observations_iff {ι : Type*} [Finite ι] (t l r : ι → ℝ)
    (hne : (trajectories T F B).Nonempty) :
    (∃ u ∈ trajectories T F B, ∀ i, l i ≤ u (t i) ∧ u (t i) ≤ r i) ↔
      ∀ i j, ∃ u ∈ trajectories T F B, l i ≤ u (t i) ∧ u (t j) ≤ r j := by
  constructor
  · rintro ⟨u, hu, H⟩ i j; exact ⟨u, hu, (H i).1, (H j).2⟩
  · intro H; cases isEmpty_or_nonempty ι with
    | inl _ => obtain ⟨u, hu⟩ := hne; exact ⟨u, hu, isEmptyElim⟩
    | inr _ => exact finite_witness t l r H

/-- **Pointwise compactness extends the scalar trajectory test to arbitrary observations.**
Suppose the nonempty family of all constrained real solutions of a scalar ODE within its time
set is compact for pointwise convergence. For arbitrarily many labeled observations of closed
value intervals, a simultaneous solution exists if and only if every ordered lower/upper pair
admits a solution. No continuity of the time labels or of the proposed bounds is required.

Source: proved here. -/
theorem compact_observations_iff {ι : Type*} (t l r : ι → ℝ)
    (hne : (trajectories T F B).Nonempty) (hc : IsCompact (trajectories T F B)) :
    (∃ u ∈ trajectories T F B, ∀ i, l i ≤ u (t i) ∧ u (t i) ≤ r i) ↔
      ∀ i j, ∃ u ∈ trajectories T F B, l i ≤ u (t i) ∧ u (t j) ≤ r j := by
  constructor
  · rintro ⟨u, hu, H⟩ i j; exact ⟨u, hu, (H i).1, (H j).2⟩
  · intro H; let E i := {u : ℝ → ℝ | l i ≤ u (t i)} ∩ {u | u (t i) ≤ r i}
    have closed i : IsClosed (E i) :=
      (isClosed_le continuous_const (continuous_apply _)).inter (isClosed_le (continuous_apply _)
        continuous_const)
    obtain ⟨u, hu, hall⟩ := hc.inter_iInter_nonempty E closed fun s ↦ by
      obtain ⟨v, hv, h⟩ := (finite_observations_iff (fun i : s ↦ t i)
        (fun i ↦ l i) (fun i ↦ r i) hne).mpr fun i j ↦ H i j
      exact ⟨v, hv, mem_iInter.mpr fun i ↦ mem_iInter.mpr fun hi ↦ h ⟨i, hi⟩⟩
    exact ⟨u, hu, mem_iInter.mp hall⟩

end MathlibExt.TrajectoryInterpolation
