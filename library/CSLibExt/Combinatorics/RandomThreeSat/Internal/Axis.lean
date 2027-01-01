/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Observables for a rectangular upper comparison
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Census Occupancy Rates

/-- One of the inequalities describing the tube. -/
inductive Axis where
  /-- Binary upper bound. -/
  | moreTwo
  /-- Binary lower bound in negative coordinates. -/
  | lessTwo
  /-- Ternary upper bound. -/
  | moreThree
  /-- Ternary lower bound in negative coordinates. -/
  | lessThree
  /-- Upper bound for one mixed degree pair. -/
  | pair (ij : ℕ × ℕ)
  deriving DecidableEq

namespace Axis

/-- Four clause inequalities and all the mixed cells of a finite square. -/
def axes (K : ℕ) : Finset Axis :=
  insert moreTwo (insert lessTwo (insert moreThree (insert lessThree ((square K).image pair))))

-- Membership of a cell constraint.
@[simp] theorem pair_mem {K : ℕ} {ij : ℕ × ℕ} : pair ij ∈ axes K ↔ ij ∈ square K := by
  simp [axes]

/-- The unnormalised linear statistic. -/
def obs : Axis → Toll
  | moreTwo => ⟨0,1,0,0,0,0,fun _ _ => 0⟩
  | lessTwo => ⟨0,-1,0,0,0,0,fun _ _ => 0⟩
  | moreThree => ⟨0,0,1,0,0,0,fun _ _ => 0⟩
  | lessThree => ⟨0,0,-1,0,0,0,fun _ _ => 0⟩
  | pair ij => ⟨0,0,0,0,0,0,cell ij.1 ij.2⟩

/-- Reference value of the observed density. -/
def target (s : Slab) : Axis → ℝ → ℝ
  | moreTwo => s.twos
  | lessTwo => fun u => -s.twos u
  | moreThree => s.threes
  | lessThree => fun u => -s.threes u
  | pair ij => fun u => s.bound u ij.1 ij.2

/-- Reference velocity bound for use on the unit interval of a good slab. -/
def speed (s : Slab) : Axis → ℝ → ℝ
  | moreTwo => s.v₂
  | lessTwo => fun u => -s.v₂ u
  | moreThree => s.v₃
  | lessThree => fun u => -s.v₃ u
  | pair ij => fun u => s.cellRate u ij.1 ij.2

variable {n K : ℕ} {x y : Census n} {s : Slab} {u : ℝ} {i : Axis}

/-- The observed density as a function of the unexposed census. -/
def value (i : Axis) (x : Census n) := i.obs.eval x / n

-- Binary upper coordinate.
@[simp] theorem value_moreTwo (x : Census n) : moreTwo.value x = x.binary := by
  simp [value,obs,Toll.eval,score,binary]

-- Binary lower coordinate.
@[simp] theorem value_lessTwo (x : Census n) : lessTwo.value x = -x.binary := by
  simp [value,obs,Toll.eval,score,binary,neg_div]

-- Ternary upper coordinate.
@[simp] theorem value_moreThree (x : Census n) : moreThree.value x = x.ternary := by
  simp [value,obs,Toll.eval,score,ternary]

-- Ternary lower coordinate.
@[simp] theorem value_lessThree (x : Census n) : lessThree.value x = -x.ternary := by
  simp [value,obs,Toll.eval,score,ternary,neg_div]

-- Cell coordinate for an arbitrary degree pair.
@[simp] theorem value_pair (ij : ℕ × ℕ) (x : Census n) :
    (pair ij).value x = x.freq ij.1 ij.2 := by
  simp [value,obs,Toll.eval,Census.freq,average]

-- For positive population, express the frame neighbourhood in coordinates.
theorem close_iff {R r : ℝ} (hn : 0 < (n : ℝ)) : Close x (point s u) R K r ↔
    x.score (expWeight 2) ≤ R*n ∧ ∀ i ∈ axes K, i.value x ≤ target s i u + r := by
  have he (a : ℕ) (c : ℝ) : |(a:ℝ)-n*c| ≤ r*n ↔ ((a:ℝ)/n ≤ c+r ∧ -((a:ℝ)/n) ≤ -c+r) := by
    rw [abs_le,div_le_iff₀ hn,← neg_div,div_le_iff₀ hn]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp only [Close,point,he,axes,forall_mem_insert,forall_mem_image,target,
    value_moreTwo,value_lessTwo,value_moreThree,value_lessThree,value_pair,Census.freq,average,
    binary,ternary,div_le_iff₀ hn]
  simp only [mul_comm (n:ℝ),and_assoc]

-- Uniform coefficient bounds for an individual observable.
theorem obs_bound (i : Axis) : InputBound i.obs 1 := by
  cases i <;> constructor <;> simp only [obs, cell] <;> norm_num
  intro a b
  split <;> norm_num

-- Under `Below`, each observable varies by at most twice the expenditure.
theorem diff (i : Axis) (h : y.Below x) : |i.obs.eval y - i.obs.eval x| ≤ 2*x.spent y := by
  have ha := h.spent_bounds.1
  have hb := h.spent_bounds.2.1
  have hp := h.spent_nonneg
  cases i with
  | pair ij =>
    have hd := h.test_diff zero_le_one (obs_bound (pair ij)).test
    simp only [obs,Toll.eval,zero_mul,zero_add] at hd ⊢
    linarith only [hd,h.spent_bounds.2.2.2]
  | moreTwo | lessTwo | moreThree | lessThree =>
    simp [obs, Toll.eval, score, abs_le]
    constructor <;> linarith [abs_le.mp ha, abs_le.mp hb]

-- Observables in `axes K` ignore pure variables.
theorem mixed (hi : i ∈ axes K) : Mixed i.obs.test := by
  cases i with
  | pair ij =>
    rw [pair_mem] at hi
    simp only [square,mem_product,mem_Ico] at hi
    simp [Mixed,obs,cell,show (0:ℕ) ≠ ij.1 by omega,show (0:ℕ) ≠ ij.2 by omega]
  | _ => simp [obs,Mixed]

-- On a good slab at `u ∈ [0,1]`, exceeding the target plus a nonnegative radius implies support.
theorem support (hs : Good s) (hu : u ∈ Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 ≤ a)
    (h : target s i u + a < i.value x) : Supported x i.obs.test := by
  intro j k hjk
  cases i with
  | pair ij =>
    by_cases he : j = ij.1 ∧ k = ij.2
    · obtain ⟨rfl,rfl⟩ := he
      have hz : x.score (cell ij.1 ij.2) = 0 := by
        refine sum_eq_zero fun v _ => ?_
        exact ite_eq_right (fun hv => hjk ⟨v,hv⟩)
      rw [value_pair,Census.freq,average,hz,zero_div,target] at h
      exact False.elim (h.not_ge (add_nonneg (hs.bound_nonneg hu _ _) ha))
    · exact ite_eq_right he
  | _ => rfl

-- On a good slab at `u ∈ [0,1]`, the reference derivative dominates the specified speed.
theorem deriv (hs : Good s) (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Axis) :
    ∃ d, HasDerivAt (target s i) d u ∧ speed s i u ≤ d := by
  cases i with
  | moreTwo => exact ⟨_,hs.deriv_twos u,le_rfl⟩
  | lessTwo => exact ⟨_,(hs.deriv_twos u).neg,le_rfl⟩
  | moreThree => exact ⟨_,hs.deriv_threes u,le_rfl⟩
  | lessThree => exact ⟨_,(hs.deriv_threes u).neg,le_rfl⟩
  | pair ij => exact hs.cell_rate hu _ _

-- On a good slab each reference value is continuous on `[0,1]`.
theorem target_cont (hs : Good s) (i : Axis) : ContinuousOn (target s i) (Set.Icc (0:ℝ) 1) := by
  intro u hu
  obtain ⟨_,hd,_⟩ := deriv hs hu i
  exact hd.continuousAt.continuousWithinAt

-- On a good slab each velocity bound is continuous on `[0,1]`.
theorem speed_cont (hs : Good s) (i : Axis) : ContinuousOn (speed s i) (Set.Icc (0:ℝ) 1) := by
  have ha : Continuous s.A :=
    continuous_iff_continuousAt.mpr fun u => (hs.hasDerivAt_A u).continuousAt
  have hy : Continuous s.Y :=
    continuous_iff_continuousAt.mpr fun u => (hs.hasDerivAt_Y u).continuousAt
  have ht : Continuous s.B :=
    continuous_iff_continuousAt.mpr fun u => (hs.hasDerivAt_B u).continuousAt
  cases i with
  | pair ij =>
    have hc (a b : ℕ) : ContinuousOn (fun v => s.bound v a b) (Set.Icc (0:ℝ) 1) :=
      target_cont hs (.pair (a,b))
    have hf : Continuous (fun v => s.free v ij.1 ij.2) := by
      unfold Slab.free Slab.R
      split
      · fun_prop
      · unfold Slab.rate; fun_prop
    have hx : ContinuousOn (fun v => 2*s.A v*s.dt/s.B v) (Set.Icc (0:ℝ) 1) :=
      (by fun_prop : Continuous (fun v => 2*s.A v*s.dt)).continuousOn.div ht.continuousOn
        (fun _ hu => (hs.B_pos hu).ne')
    have hz : ContinuousOn (fun v => 2*s.Y v*s.dy/s.B v) (Set.Icc (0:ℝ) 1) :=
      (by fun_prop : Continuous (fun v => 2*s.Y v*s.dy)).continuousOn.div ht.continuousOn
        (fun _ hu => (hs.B_pos hu).ne')
    have h₁ := hc (ij.1+1) ij.2
    have h₂ := hc ij.1 (ij.2+1)
    have h₃ := hc ij.1 ij.2
    have he : ContinuousOn (fun v => 2*s.A v*s.dt/s.B v *
        (incoming (s.bound v) ij.1 ij.2 - removal (s.bound v) ij.1 ij.2) -
        2*s.Y v*s.dy/s.B v * removal (s.bound v) ij.1 ij.2 - s.free v ij.1 ij.2)
        (Set.Icc (0:ℝ) 1) := by unfold incoming removal; fun_prop
    apply he.congr
    intro u hu
    simp only [speed,Slab.cellRate,(hs.speeds hu).2.2.1,(hs.speeds hu).2.2.2]
  | moreTwo | lessTwo => simp only [speed]; unfold Slab.v₂; fun_prop
  | moreThree | lessThree => simp only [speed]; unfold Slab.v₃; fun_prop

end Axis

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
