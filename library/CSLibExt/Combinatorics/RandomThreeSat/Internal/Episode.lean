/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Locality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single free choice followed by all its forced consequences
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Finset Occupancy Filter

variable {n : ℕ} {x y : Census n} {L : Toll} {A B C D S δ r : ℝ}

/-- Shared constants in the query comparison. -/
structure Scale where
  /-- Negative-queue weight. -/
  A : ℝ
  /-- Common bound for the coefficients of the continuation. -/
  B : ℝ
  /-- Premium, also bounding the inverse density of available tokens. -/
  C : ℝ
  /-- Common bound for second and fifth moments per available token. -/
  D : ℝ
  /-- Workload shift, independent of population and action. -/
  S : ℝ
  /-- Regularisation before the reserve is spent. -/
  r : ℝ
  /-- Radius on which the local drift estimates are required. -/
  δ : ℝ

namespace Scale

variable (s : Scale)

/-- Parameter restrictions for an affine comparison. -/
structure Valid : Prop where
  /-- The branching cost is high enough. -/
  neg : 20 ≤ s.A
  /-- Regularisation is positive. -/
  pos : 0 < s.r
  /-- A nontrivial domain radius is available. -/
  radius : 0 < s.δ
  /-- Moment bounds are nonnegative. -/
  moment : 0 ≤ s.D
  /-- The premium dominates ordinary regularisation. -/
  reg : s.r ≤ s.C
  /-- It also covers the affine terms. -/
  coeff : 4*s.B ≤ s.C
  /-- It bounds the workload factor after a reset. -/
  factor : s.A + 2 ≤ s.C
  /-- Minimum initial workload. -/
  start : 1 ≤ s.S
  /-- The initial shift accounts for the fourth moment of one query. -/
  shift : 7*(1+fourth s.A s.D) ≤ s.S

/-- A local test for subcriticality, size and bounded moments. -/
structure Pool (x : Census n) : Prop where
  /-- The mean branch count leaves a fixed margin. -/
  capacity : x.Capacity s.A s.D
  /-- Enough unmatched tokens remain. -/
  size : (n:ℝ) ≤ s.C * x.trigger.supply
  /-- A fifth moment controls the fourth moment after biasing by degree. -/
  fifth : x.score (fun i j => ((i:ℝ)+j)^5) ≤ s.D * x.trigger.supply

/-- States near the original decision that must be checked. -/
def Near (y x : Census n) : Prop :=
  x.Below y ∧ x.Regular ∧ (y.spent x + x.waiting + x.trash)^2 ≤ s.δ*n

/-- The affine charge and the actual workload in the local certificate. -/
private def certificate (y : Census n) (L : Toll) : Local n :=
  ⟨(·.Below y), L.eval, (y.load s.S s.A).eval, s.r, s.C, fourth s.A s.D⟩

variable {s}

private theorem near (hs : s.Valid) (hx : x.Below y) (hr : x.Regular)
    (hw : ((y.load s.S s.A).eval x) ^ 2 ≤ s.δ * n) : s.Near y x := by
  have h₀ := hx.spent_nonneg
  have h₁ := hs.start
  refine ⟨hx,hr,(pow_le_pow_left₀ (by positivity) ?_ 2).trans hw⟩
  linarith only [load_lower (S := s.S) x y hs.neg,h₁]

-- The local conditions imply every hypothesis for the stopped workload comparison.
private theorem estimates (hs : s.Valid) (hy : y.Quiet) (hL : L.Bounded s.B) (hl : 0 ≤ L.eval y)
    (hp : ∀ x, s.Near y x → 0 < x.q false → s.Pool x)
    (hc : ∀ x p, s.Near y x → x.Enabled p → x.drift p L.eval ≤ s.r) :
    (s.certificate y L).Estimates s.δ := by
  have hb : 0 ≤ s.B := zero_le_one.trans hL.pos
  have hw₁ (x) (hx : x.Below y) : 1 ≤ (y.load s.S s.A).eval x :=
    hs.start.trans (shift_le_load hx hs.neg s.S)
  refine ⟨hs.pos,hs.reg,?_,?_,?_,?_⟩
  · intro x hx
    change x.Below y at hx
    change -(s.C * (y.load s.S s.A).eval x) ≤ L.eval x
    have hu := load_lower (S := s.S) x y hs.neg
    have hu' : y.spent x + x.waiting + x.trash ≤ (y.load s.S s.A).eval x := by
      linarith only [hu,hs.start]
    have hle := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 4*s.B by positivity)
    have he := mul_le_mul_of_nonneg_right hs.coeff (zero_le_one.trans (hw₁ _ hx))
    linarith only [hle,he,hL.lower hy hx,hl]
  · intro x hx
    exact ⟨hw₁ _ hx,hs.shift.trans (shift_le_load hx hs.neg s.S)⟩
  · intro x p hx hr hw he
    have hn := near hs hx hr hw
    have hq (e : p = .neg) : s.Pool x := hp x hn (by subst p; exact he)
    exact ⟨fun i hi => (below_successor x p i hi).trans hx,
      load_drift y s.S hr he (fun e => (hq e).capacity),
      load_fourth y s.S hs.neg hs.moment hr he (fun e => (hq e).fifth),hc x p hn he⟩
  · intro x hx hr hw he _
    have hn := near hs hx hr hw
    have hq := hp x hn he
    have ht : 1 + (x.waiting:ℝ) ≤ (y.load s.S s.A).eval x := by
      linarith only [load_lower (S := s.S) x y hs.neg,hs.start,hn.1.spent_nonneg,
        Nat.cast_nonneg (α := ℝ) x.trash]
    refine ⟨(below_reset _).trans hx,by exact le_trans (le_add_of_nonneg_left zero_le_one) ht,
      hq.size,?_,?_⟩
    · have hi : 1 + 2*(x.waiting:ℝ) ≤ 4*(y.load s.S s.A).eval x := by
        linarith [Nat.cast_nonneg (α := ℝ) x.waiting]
      change L.eval x.trigger.restart - L.eval x ≤ s.C * (y.load s.S s.A).eval x
      linarith only [hL.reset x, mul_le_mul_of_nonneg_left hi hb,
        mul_le_mul_of_nonneg_right hs.coeff (zero_le_one.trans (hw₁ _ hx))]
    · exact (load_reset hn.1 hs.neg hs.start).trans
        (mul_le_mul_of_nonneg_right hs.factor (zero_le_one.trans (hw₁ _ hx)))

/-- The hypotheses needed at an individual non-idle decision. -/
structure Decision (s : Scale) (y : Census n) (f : ℝ) (g : Census n → ℝ) (L : Toll) : Prop where
  /-- Bounded coefficients. -/
  bounds : L.Bounded s.B
  /-- Nonnegative continuation value at the centre. -/
  centre : 0 ≤ L.eval y
  /-- A uniform subcriticality bound within the local domain. -/
  pool : ∀ x, s.Near y x → 0 < x.q false → s.Pool x
  /-- The deterministic affine drift fits inside the regularisation budget. -/
  drift : ∀ x p, s.Near y x → x.Enabled p → x.drift p L.eval ≤ s.r
  /-- The affine continuation covers all accessible quiet endpoints, up to a quadratic error. -/
  finish : ∀ x, x.Below y → x.Balanced → x.Quiet →
    n * g x ≤ L.eval x + s.r * (s.S + y.spent x)^4
  /-- There is a single action below the current bound. -/
  pick : ∃ z, Pick y z ∧ L.eval z + s.r * ((y.load s.S s.A).eval z)^4 ≤ n * f

-- For a valid scale and all sufficiently large populations, decisions at the balanced quiet
-- states with `f y < 1` and `f y < g y` suffice for propagation.
theorem propagate (hs : s.Valid) :
    ∀ᶠ n : ℕ in atTop, ∀ f g : Census n → ℝ,
      (∀ y, y.Balanced → y.Quiet → f y < 1 → f y < g y → ∃ L, s.Decision y (f y) g L) →
      Propagate f g := by
  have hc := hs.pos.trans_le hs.reg
  filter_upwards [Local.estimates_sound hs.pos hc hs.radius] with n he
  intro f g h y hb hq hf
  rcases le_or_gt (g y) (f y) with hn|hn
  · exact Or.inl hn
  obtain ⟨L,hL⟩ := h y hb hq hf hn
  let T := s.certificate y L
  have ht : T.Sound := he T rfl rfl (estimates hs hq hL.bounds hL.centre hL.pool hL.drift)
  refine Or.inr ⟨T.price g,ht.comparison g,?_,?_⟩
  · intro x hx hw a
    unfold Local.price
    split
    · rename_i hd
      change x.Below y at hd
      have h₀ := hL.finish x hd hx hw
      rw [Local.raw,le_div_iff₀ ht.pop,mul_comm]
      have hh : T.rate a x = s.r := by simp [Local.rate,hw.zero.1,T,certificate]
      rw [hh]
      change _ ≤ L.eval x + s.r*((y.load s.S s.A).eval x)^4
      rw [load_eq,hw.zero.1,hw.zero.2.1,hw.2]
      simpa only [Nat.cast_zero,mul_zero,add_zero] using h₀
    · exact le_max_right _ _
  · obtain ⟨z,hz,hc⟩ := hL.pick
    have hd : T.domain z := below_pick hz
    refine ⟨z,hz,?_⟩
    rw [Local.price,ite_eq_left hd,Local.raw,div_le_iff₀ ht.pop,mul_comm (f y)]
    have hh : T.rate true z = s.r := by simp [Local.rate,T,certificate]
    rw [hh]
    exact hc

end Scale

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
