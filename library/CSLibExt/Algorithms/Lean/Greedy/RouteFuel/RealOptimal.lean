/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.RouteFuel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Exact rational purchases versus arbitrary real refuelling plans

The rational algorithm uses only comparisons and exact field operations. Passing to the
real numbers does not shift the first strictly cheaper station, alter a capped target, or
change the purchase at a station. Thus the rational answer is globally optimal even if
competing purchases need not be rational.
-/

public section
namespace Cslib.Algorithms.Lean.RouteFuel
open RunningMinimum

/-- **View rational prices and leg consumptions in the real field**, retaining the order
and number of all original stations.

Source: coordinate embedding of the input model here. -/
@[expose] def realRoute (r : List (ℚ × ℚ)) : List (ℝ × ℝ) := r.map fun (p,d) => (p,d)

private theorem cast_horizon (p : ℚ) (r : List (ℚ × ℚ)) :
    horizon (p : ℝ) (realRoute r) = ((horizon p r : ℚ) : ℝ) := by
  induction r with
  | nil => simp [realRoute,horizon]
  | cons s l ih =>
    obtain ⟨q,d⟩ := s
    change (if (q:ℝ) < p then 0 else (d:ℝ) + horizon (p:ℝ) (realRoute l)) = _
    by_cases cheap : q < p <;> simp [horizon,cheap,ih]

private theorem cast_target (C p d : ℚ) (l : List (ℚ × ℚ)) :
    target (C : ℝ) (p : ℝ) (d : ℝ) (realRoute l) = ((target C p d l : ℚ) : ℝ) := by
  simp [target,cast_horizon,Rat.cast_min]

/-- **The rational purchase vector is exactly the real greedy vector on the same data.**
This is equality of entries in input order, not merely equality of total cost.

Source: commutation of the strict price comparison, subtraction and clipping, proved here. -/
theorem cast_purchases (C f : ℚ) (r : List (ℚ × ℚ)) :
    purchases (C : ℝ) (f : ℝ) (realRoute r) = (purchases C f r).map (fun q : ℚ => (q : ℝ)) := by
  induction r generalizing f with
  | nil => rfl
  | cons s r ih =>
    obtain ⟨p,d⟩ := s; let y := max f (target C p d r)
    have step : max (f : ℝ) (target (C : ℝ) (p : ℝ) (d : ℝ) (realRoute r)) = (y : ℝ) := by
      rw [cast_target,Rat.cast_max]
    let z := max (f : ℝ) (target (C : ℝ) (p : ℝ) (d : ℝ) (realRoute r))
    change (z-f) :: purchases (C : ℝ) (z-d) (realRoute r) = ((y-f : ℚ) : ℝ) :: _
    change z = (y : ℝ) at step
    rw [step]; simpa only [Rat.cast_sub] using
      congrArg (List.cons ((y-f : ℚ) : ℝ)) (ih (y-d))

private theorem cast_bill (r : List (ℚ × ℚ)) (qs : List ℚ) :
    bill (realRoute r) (qs.map (fun q : ℚ => (q : ℝ))) = ((bill r qs : ℚ) : ℝ) := by
  induction r generalizing qs with
  | nil => cases qs <;> simp [realRoute,bill]
  | cons s r ih =>
    obtain ⟨p,d⟩ := s; cases qs with
    | nil => simp [realRoute,bill]
    | cons q qs => change (p:ℝ)*q + bill (realRoute r) _ = _; rw [ih]; simp [bill]

/-- **The computed rational minimum is attained and bounds the bills of all real
schedules satisfying `Trip` on the same route with the same capacity and initial stock.**
Even a competitor buying irrational quantities and finishing with a different fuel
remainder cannot lower the monetary bill.

Source: real instance of `solve_spec` and exact correspondence of the two greedy runs. -/
theorem real_optimal {C f v : ℚ} {r qs} (ret : solve C f r = some (v, qs)) :
    let rr := realRoute r; let plan := qs.map (fun q : ℚ => (q : ℝ))
    (∃ t, replay (C : ℝ) (f : ℝ) rr plan = some (t,(v : ℝ))) ∧
      IsLeast {c | ∃ as t, Trip (C : ℝ) (f : ℝ) rr as t ∧ bill rr as = c} (v : ℝ) := by
  obtain ⟨accept,_⟩ := solve_spec C f r
  have ok := accept.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩)
  have valid : Valid (C : ℝ) (f : ℝ) (realRoute r) := by
    refine ⟨by exact_mod_cast ok.1,by exact_mod_cast ok.2.1,?_⟩
    intro s m; obtain ⟨⟨p,d⟩,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨hp,hd,le⟩ := ok.2.2 _ mem
    change (0:ℝ) ≤ p ∧ (0:ℝ) ≤ d ∧ (d:ℝ) ≤ C
    exact ⟨by exact_mod_cast hp,by exact_mod_cast hd,by exact_mod_cast le⟩
  have eq := (solve_of_valid ok).symm.trans ret
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  have out := solve_of_valid valid; rw [cast_purchases,cast_bill] at out
  obtain ⟨done_,_,best⟩ := (solve_spec ..).2 _ _ out; exact ⟨done_,best⟩

end Cslib.Algorithms.Lean.RouteFuel
