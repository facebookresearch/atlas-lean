/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Barrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exposure costs as finite weighted sums
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Finset

variable {n : ℕ}

/-- Valid stages of a pending query. -/
inductive Phase where
  /-- Resolve a negative token, including a possible unit. -/
  | neg
  /-- Resolve a positive token. -/
  | pos
  /-- Remove a retired slot. -/
  | dust

/-- The active queue is nonempty and all higher-priority queues are empty. -/
def Enabled (x : Census n) : Phase → Prop
  | .neg => 0 < x.q false
  | .pos => x.q false = 0 ∧ 0 < x.q true
  | .dust => x.waiting = 0 ∧ 0 < x.trash

/-- The elementary outcomes at each stage, excluding a collision. -/
def Cases (n : ℕ) : Phase → Type
  | .neg => Option (Fin n × Bool)
  | .pos => Option Bool
  | .dust => Fin n × Bool

/-- Finite enumeration of the ordinary outcomes of an exposure. -/
instance instCasesFintype (n : ℕ) (p : Phase) : Fintype (Cases n p) := by
  cases p <;> unfold Cases <;> infer_instance

/-- Counts following a collision-free query. -/
def successor (x : Census n) : (p : Phase) → Cases n p → Census n
  | .neg => fun o : Option (Fin n × Bool) => o.elim x.shorten (fun a => x.trigger.forced a.1 a.2)
  | .pos => fun o : Option Bool => x.pay (o.elim 0 (fun b => if b then 3 else 2))
  | .dust => fun a : Fin n × Bool => x.sweep a.1 a.2

/-- Weight of each collision-free outcome, before dividing by `denom`. -/
def coeff (x : Census n) : (p : Phase) → Cases n p → ℝ
  | .neg => fun o : Option (Fin n × Bool) =>
    o.elim (3 * (x.b : ℝ) * x.trigger.supply) (fun a => 2 * (x.a : ℝ) * x.d a.1 a.2)
  | .pos => fun o : Option Bool => o.elim x.trash (fun b => if b then 3 * (x.b : ℝ) else 2 * x.a)
  | .dust => fun a : Fin n × Bool => (x.d a.1 a.2 : ℝ)

/-- Normalising denominator for the indicated phase, including the collision branch. -/
def denom (x : Census n) : Phase → ℝ
  | .neg => (x.mass : ℝ) * x.trigger.supply
  | .pos => x.mass
  | .dust => x.supply

/-- Weight of drawing a previously marked partner. -/
def clash (x : Census n) : Phase → ℝ
  | .neg => 2 * (x.a : ℝ) * x.trigger.waiting
  | _ => 0

/-- The normalised sum over ordinary outcomes, omitting the exceptional branch. -/
def mean (x : Census n) (p : Phase) (f : Cases n p → ℝ) : ℝ :=
  (∑ a, x.coeff p a * f a) / x.denom p

/-- Collision weight divided by the normalising denominator. -/
def hazard (x : Census n) (p : Phase) := x.clash p / x.denom p

/-- Process an ordinary outcome with the same guard only when serving the negative queue. -/
def keep (g : Bool) : Phase → Bool
  | .neg => g
  | _ => false

/-- The value charged for a query, including any required collision repair. -/
def forecast (V : Price n) (g : Bool) (x : Census n) : Phase → ℝ
  | .neg => negativePrice V g x
  | .pos => positivePrice V x
  | .dust => dustPrice V x

/-- The value after a collision; a second collision pays full loss. -/
def exceptional (V : Price n) (g : Bool) (x : Census n) :=
  if g then V false x.trigger.restart else 1

-- Every ordinary outcome has nonnegative weight.
theorem coeff_nonneg (x : Census n) (p : Phase) (a : Cases n p) : 0 ≤ x.coeff p a := by
  cases p with
  | neg =>
    change Option (Fin n × Bool) at a
    cases a <;> simp only [coeff, Option.elim] <;> positivity
  | pos => change Option Bool at a; rcases a with _|(_|_) <;> simp [coeff]
  | dust => exact Nat.cast_nonneg _

-- Weights are normalised by a nonnegative number.
theorem denom_nonneg (x : Census n) (p : Phase) : 0 ≤ x.denom p := by
  cases p <;> simp only [denom] <;> positivity

-- The normalised collision weight is nonnegative.
theorem hazard_nonneg (x : Census n) (p : Phase) : 0 ≤ x.hazard p := by
  apply div_nonneg _ (denom_nonneg _ _)
  cases p <;> simp only [clash] <;> positivity

-- Number of tokens after a negative query, before matching a possible unit.
private theorem trigger_supply {x : Census n} (hne : 0 < x.q false) :
    x.trigger.supply + 1 = x.supply := by
  simp only [supply,waiting,trigger,Bool.false_eq_true,↓reduceIte,Nat.sub_zero]
  omega

-- An enabled stage on a regular state has a positive denominator.
theorem denom_pos {x : Census n} {p : Phase} (h : x.Regular) (hp : x.Enabled p) :
    0 < x.denom p := by
  have he := h.1
  unfold Balanced mass supply waiting at he
  cases p with
  | neg =>
    change 0 < x.q false at hp
    have ht := h.2 hp
    have hm : 2 ≤ x.mass := by unfold mass; omega
    have hu := trigger_supply hp
    have hb := h.1
    unfold Balanced at hb
    have hs : 0 < x.trigger.supply := by omega
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hs)
  | pos =>
    change x.q false = 0 ∧ 0 < x.q true at hp
    apply Nat.cast_pos.mpr
    unfold mass
    omega
  | dust =>
    change x.waiting = 0 ∧ 0 < x.trash at hp
    apply Nat.cast_pos.mpr
    unfold supply waiting
    omega

-- Unnormalised negative-query average, split at the size of the clause.
theorem sum_neg (x : Census n) (f : Cases n .neg → ℝ) :
    (∑ i, x.coeff .neg i * f i) = 3 * (x.b : ℝ) * x.trigger.supply * f none +
      2 * (x.a : ℝ) * x.weighted (fun v b => f (some (v,b))) := by
  simp only [Cases, Fintype.sum_option, Fintype.sum_prod_type, coeff,
    Option.elim,weighted,mul_sum,mul_assoc]

-- Unnormalised positive-query average over retired, ternary and binary clauses.
theorem sum_pos (x : Census n) (f : Cases n .pos → ℝ) :
    (∑ i, x.coeff .pos i * f i) = x.trash * f none +
      (3 * (x.b : ℝ) * f (some true) + 2 * (x.a : ℝ) * f (some false)) := by
  simp only [Cases,Fintype.sum_option,Fintype.sum_bool,coeff,Option.elim,
    ↓reduceIte,Bool.false_eq_true]

-- Unnormalised average for a discarded position.
theorem sum_dust (x : Census n) (f : Cases n .dust → ℝ) :
    (∑ i, x.coeff .dust i * f i) = x.weighted (fun v b => f (v,b)) := by
  simp only [Cases,Fintype.sum_prod_type,coeff,weighted]

private theorem sum_all {x : Census n} {p : Phase} (h : x.Regular) (hp : x.Enabled p) :
    (∑ i, x.coeff p i * (1:ℝ)) + x.clash p = x.denom p := by
  have he : (x.mass : ℝ) = (x.waiting : ℝ) + ∑ v, ∑ b, (x.d v b : ℝ) := by
    rw [h.1]; simp [supply]
  cases p with
  | neg =>
    rw [sum_neg]
    have ht := h.2 hp
    have hv : (x.trigger.supply : ℝ) = x.trigger.waiting + x.weighted (fun _ _ => 1) := by
      simp [supply,weighted,trigger]
    simp only [clash,denom,mass,ht,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_ofNat]
    rw [hv]
    ring
  | pos =>
    rw [sum_pos]
    simp only [clash,denom,mass,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  | dust =>
    change x.waiting = 0 ∧ _ at hp
    rw [sum_dust]
    simp [weighted,clash,denom,supply,hp.1]

-- For an enabled phase at a regular census, ordinary and exceptional weights add to one.
theorem mean_one {x : Census n} {p : Phase} (h : x.Regular) (hp : x.Enabled p) :
    x.mean p (fun _ => 1) + x.hazard p = 1 := by
  rw [mean,hazard,← add_div,sum_all h hp,div_self (denom_pos h hp).ne']

-- Split the forecast at a regular census in an enabled phase into ordinary and exceptional
-- terms.
theorem forecast_eq (V : Price n) (g : Bool) {x : Census n} {p : Phase}
    (h : x.Regular) (hp : x.Enabled p) :
    forecast V g x p = x.mean p (fun i => V (keep g p) (x.successor p i)) +
      x.hazard p * exceptional V g x := by
  have hpos := denom_pos h hp
  cases p with
  | neg =>
    rw [mean,sum_neg]
    change 0 < (x.mass : ℝ) * x.trigger.supply at hpos
    have hm := pos_of_mul_pos_left hpos (Nat.cast_nonneg _)
    have hu := pos_of_mul_pos_right hpos (Nat.cast_nonneg _)
    simp only [forecast,negativePrice,unitPrice,successor,keep,Option.elim,exceptional,
      hazard,clash,denom,weighted]
    change (2 * (x.a : ℝ) * ((x.weighted (fun v b => V g (x.trigger.forced v b)) +
      x.trigger.waiting * _) / x.trigger.supply) + _)/_ =
      (_ + 2 * x.a * x.weighted (fun v b => V g (x.trigger.forced v b))) / _ + _
    field_simp
    ring
  | pos =>
    rw [mean,sum_pos]
    simp only [forecast,positivePrice,successor,keep,Option.elim,Bool.false_eq_true,↓reduceIte,
      hazard,clash,denom,zero_div,zero_mul,add_zero]
    ring
  | dust =>
    rw [mean,sum_dust]
    simp only [forecast,dustPrice,successor,keep,hazard,clash,denom,zero_div,zero_mul,add_zero]

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
