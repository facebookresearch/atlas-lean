/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Episode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Pricing forced assignments and retired positions at a fixed census
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Finset Occupancy

variable {n : ℕ} {x y : Census n} {p : Phase} {L : Toll}

/-- Number of ordered pairs of distinct same-sign occurrences at a mixed variable. -/
def same (i j : ℕ) : ℝ :=
  if i = 0 ∨ j = 0 then 0 else (i:ℝ)*(i-1:ℕ) + (j:ℝ)*(j-1:ℕ)

/-- The count of opposite-sign ordered pairs at a variable. -/
def opp (i j : ℕ) : ℝ := 2*(i:ℝ)*j

/-- Degree-weighted cost of removing a whole variable. -/
def removal (f : TestFn) (i j : ℕ) : ℝ := ((i:ℝ)+j)*f i j

/-- Sum the changes of a test over all choices of one occurrence to delete. -/
def transfer (f : TestFn) (i j : ℕ) : ℝ :=
  i*(f (i-1) j - f i j) + j*(f i (j-1) - f i j)

/-- Tests that ignore pure variables. -/
def Mixed (f : TestFn) : Prop := (∀ i, f i 0 = 0) ∧ (∀ j, f 0 j = 0)

-- Sum the pending charges and degree costs of unit queries for a test vanishing on pure cells.
private theorem unit_eq (h : Mixed L.test) (x : Census n) :
    x.markedSum L.unit = x.score same * L.good + x.score opp * L.bad -
      x.score (removal L.test) := by
  rw [markedSum_eq,score,score,score,score,sum_mul,sum_mul,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  generalize x.d v true = i
  generalize x.d v false = j
  cases i <;> cases j <;>
    simp [same, opp, removal, Toll.unit, Toll.erase, Toll.assign, h.1, h.2]
  ring

-- Summing deletion increments gives the transfer score.
private theorem erase_eq (L : Toll) (x : Census n) :
    x.markedSum L.erase = x.score (transfer L.test) := by
  rw [markedSum_eq]
  rfl

/-- Sums of local changes for the three kinds of query. -/
def residual (L : Toll) (x : Census n) : Phase → ℝ
  | .neg => 3*x.b*x.trigger.supply*(L.two-L.three-L.bad) +
      2*x.a*(x.volume*(-L.two-L.bad) + x.score same*L.good + x.score opp*L.bad -
        x.score (removal L.test))
  | .pos => x.trash*(-L.good-L.dust) +
      3*x.b*(2*L.dust-L.three-L.good) + 2*x.a*(L.dust-L.two-L.good)
  | .dust => x.score (transfer L.test) - x.volume*L.dust

-- For a test vanishing on pure cells, calculate drift from the residual at an enabled phase.
theorem drift_eq_residual (h : Mixed L.test) (hp : x.Enabled p) :
    x.drift p L.eval = residual L x p / x.denom p := by
  cases p with
  | neg => rw [L.negative_eq hp,unit_eq h,residual]; ring
  | pos =>
    rw [L.drift_eq hp,mean,sum_pos,residual]
    simp only [Toll.change,Option.elim,↓reduceIte,Bool.false_eq_true]
    ring
  | dust =>
    rw [L.drift_eq hp,mean,sum_dust,residual]
    have he : x.weighted (fun v b => L.erase (x.d v true) (x.d v false) b - L.dust) =
        x.score (transfer L.test) - x.volume*L.dust := by
      rw [← erase_eq L x,weighted,markedSum,weighted,volume,score,sum_mul,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by rw [Fintype.sum_bool,Fintype.sum_bool]; ring
    exact congrArg (· / x.denom .dust) he

/-- The stationary linear equations for the three pending prices at the centre. -/
structure Equilibrium (x : Census n) (L : Toll) : Prop where
  /-- Price of an unused position. -/
  dust : (x.mass:ℝ)*L.dust = x.score (transfer L.test)
  /-- Exposure of a true token removes the clause and leaves its other positions unused. -/
  good : (x.mass:ℝ)*L.good = 2*x.a*(L.dust-L.two) + 3*x.b*(2*L.dust-L.three)
  /-- A false token either shortens a ternary or forces another assignment. -/
  bad : (x.mass:ℝ)^2*L.bad = 3*x.b*x.mass*(L.two-L.three) +
    2*x.a*(-(x.mass:ℝ)*L.two + x.score same*L.good + x.score opp*L.bad - x.score (removal L.test))

/-- Candidate frozen prices obtained by solving the three equilibrium equations. -/
def priced (x : Census n) (L : Toll) : Toll :=
  let m := (x.mass:ℝ)
  let d := x.score (transfer L.test) / m
  let g := (2*x.a*(d-L.two) + 3*x.b*(2*d-L.three)) / m
  let b := (3*x.b*m*(L.two-L.three) +
    2*x.a*(-m*L.two + x.score same*g - x.score (removal L.test))) / (m^2 - 2*x.a*x.score opp)
  { L with dust := d, good := g, bad := b }

-- The prices solve the equations at positive mass when `2*a*score opp < mass^2`.
theorem priced_equilibrium (L : Toll) (hm : 0 < (x.mass : ℝ))
    (h : 2 * (x.a : ℝ) * x.score opp < (x.mass : ℝ) ^ 2) : Equilibrium x (x.priced L) := by
  let P := x.priced L
  have hg : (x.mass:ℝ)*P.good = 2*x.a*(P.dust-L.two) + 3*x.b*(2*P.dust-L.three) :=
    mul_div_cancel₀ _ hm.ne'
  have hb : ((x.mass:ℝ)^2-2*x.a*x.score opp)*P.bad = 3*x.b*x.mass*(L.two-L.three) +
      2*x.a*(-(x.mass:ℝ)*L.two + x.score same*P.good - x.score (removal L.test)) :=
    mul_div_cancel₀ _ (sub_pos.mpr h).ne'
  refine ⟨mul_div_cancel₀ _ hm.ne',hg,?_⟩
  change (x.mass:ℝ)^2*P.bad = 3*x.b*x.mass*(L.two-L.three) +
    2*x.a*(-(x.mass:ℝ)*L.two + x.score same*P.good + x.score opp*P.bad - x.score (removal L.test))
  linarith only [hb]

/-- Total positive and negative token rates before subtracting forced assignments. -/
structure Quotas where
  /-- Total rate of positive tokens. -/
  yes : ℝ
  /-- Total rate of negative tokens. -/
  no : ℝ

namespace Quotas

variable (q : Quotas)

/-- Rate of resolving units in the reference frame. -/
def units (x : Census n) := q.no * (2*x.a) / x.mass

/-- Positions released by positive occurrences. -/
def extra (x : Census n) := q.yes * (2*x.a + 6*x.b) / x.mass

/-- Target binary count change. -/
def two (x : Census n) := (q.no * (3*x.b - 2*x.a) - q.yes * (2*x.a)) / x.mass

/-- Target ternary count change. -/
def three (x : Census n) := -(q.yes + q.no) * (3*x.b) / x.mass

/-- Residual positive rate after accounting for forced assignments. -/
def pos (x : Census n) := q.yes - q.units x * x.score same / x.mass

/-- Residual negative rate after accounting for forced assignments. -/
def neg (x : Census n) := q.no - q.units x * x.score opp / x.mass

/-- Degree drift due to retired positions and forced assignments, before free choices. -/
def degrees (x : Census n) (f : TestFn) : ℝ :=
  (q.extra x * x.score (transfer f) - q.units x * x.score (removal f)) / x.mass

-- At positive mass and equilibrium, residual token charges equal the clause and degree drift
-- charges.
theorem price_identity (he : x.Equilibrium L) (hm : 0 < (x.mass : ℝ)) :
    q.pos x * L.good + q.neg x * L.bad =
      q.two x * L.two + q.three x * L.three + q.degrees x L.test := by
  rw [pos,neg,two,three,degrees,extra,units,← he.dust]
  field_simp
  linear_combination q.yes * (x.mass:ℝ) * he.good + q.no * he.bad

end Quotas

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
