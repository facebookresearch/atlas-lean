/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.RouteFuel
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Refuelling certificates and the value of the initial tank

An alternative schedule need not make the same purchases as the greedy one. It is
optimal exactly when it replays feasibly and its bill equals the independently computed
suffix value. In particular free fuel or equal prices can give different optimal plans.
-/

public section
namespace Cslib.Algorithms.Lean.RouteFuel
open RunningMinimum
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
private theorem bounds (l : List (K × K)) : ∀ s ∈ l, s.1 ≤ ceiling l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro s m; rcases List.mem_cons.mp m with rfl|m
    · exact le_max_left ..
    · exact (ih _ m).trans (le_max_right ..)

/-- **Fuel mass balance over the entire fixed route.** For a schedule satisfying `Trip`,
all fuel bought plus the initial
stock equals all leg consumptions plus the terminal stock. This includes zero-demand
legs, the empty itinerary and plans with a positive terminal remainder.

Source: summation of the replay equations proved here. -/
theorem conservation {C f t : K} {r qs} (h : Trip C f r qs t) :
    f + qs.sum = (r.map Prod.snd).sum + t := by
  induction r generalizing f qs with
  | nil => cases qs with
           | nil => obtain ⟨_,_,rfl⟩ := h; simp
           | cons => contradiction
  | cons s r ih =>
    obtain ⟨p,d⟩ := s; cases qs with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨_,_,_,_,_,_,_,tail⟩ := h; have bal := ih tail
      simp only [List.sum_cons,List.map_cons]; linarith

/-- **Check a competing plan's feasibility and optimality, without invoking `solve`.**
`optimalPlan C f r qs` is true when `replay C f r qs = some (t, v)` for some `t` and `v`
with `v = value (ceiling r) C r f`, and false otherwise. Replay establishes the terminal
inventory and bill; the value formula checks that no cost gap remains.

Source: verifier for the Bellman lower bound and attaining schedule proved here. -/
def optimalPlan (C f : K) (r : List (K × K)) (qs : List K) :=
  (replay C f r qs).any (fun (_,v) => decide (v = value (ceiling r) C r f))

/-- **The checker recognizes precisely all feasible minimum-bill schedules**, not just
the greedy purchase vector or a particular terminal inventory.

Source: completeness from `purchases_attain` and soundness from `value_le_bill`. -/
theorem optimalPlan_iff (C f : K) (r : List (K × K)) (qs : List K) : optimalPlan C f r qs ↔
    (∃ t, Trip C f r qs t) ∧ ∀ as z, Trip C f r as z → bill r qs ≤ bill r as := by
  unfold optimalPlan; cases ret : replay C f r qs with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨⟨t,h⟩,_⟩; have existsRun := replay_iff.mpr ⟨h,rfl⟩
      rw [ret] at existsRun; cases existsRun
  | some pair =>
    obtain ⟨t,v⟩ := pair; obtain ⟨ok,cost⟩ := replay_iff.mp ret
    simp only [Option.any_some,decide_eq_true_eq]; constructor
    · intro tight
      exact ⟨⟨_,ok⟩,fun as z h => (cost.trans tight).le.trans (value_le_bill h (bounds r))⟩
    · rintro ⟨_,least⟩; obtain ⟨z,other,e⟩ := purchases_attain (trip_spec ok).1 (bounds r)
      exact le_antisymm (cost ▸ (least _ z other).trans_eq e) (cost ▸ value_le_bill ok (bounds r))

/-- **Savings from starting with more fuel are given by the change in prefix area.** If
`solve C f r = some (v, a)` and `solve C g r = some (w, b)` on the same route and capacity,
then `v - w = area (ceiling r) r g - area (ceiling r) r f`, a difference of prefix areas
under the running minimum of the station prices, starting from the ceiling `ceiling r`.

Source: proved here. -/
theorem initial_credit {C f g v w : K} {r a b} (left : solve C f r = some (v, a))
    (right : solve C g r = some (w, b)) :
    v-w = area (ceiling r) r g - area (ceiling r) r f := by
  have eval {i cost : K} {qs} (h : solve C i r = some (cost, qs)) :
      cost = value (ceiling r) C r i := by
    have ok := (solve_spec C i r).1.mp (Option.isSome_iff_exists.mpr ⟨_,h⟩)
    have eq := (Prod.mk.inj (Option.some.inj ((solve_of_valid ok).symm.trans h))).1
    obtain ⟨_,_,e⟩ := purchases_attain ok (bounds r); exact eq.symm.trans e
  rw [eval left,eval right,value,value]; linarith

end Cslib.Algorithms.Lean.RouteFuel
