/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding a stopped exploration by a fourth power

With a fourth-moment bound on ordinary jumps and sufficiently negative workload drift, a
fourth-power correction can pay for two kinds of exceptional transition: a repair with a
changed price and workload, or the loss of one when the reserve is exhausted.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Finset Filter

variable {n : ℕ} {x : Census n} {p : Phase}

-- Linear combination of two lists of outcomes.
private theorem mean_add (x : Census n) (p : Phase) (f g : Cases n p → ℝ) :
    x.mean p (fun i => f i + g i) = x.mean p f + x.mean p g := by
  simp only [mean,mul_add,sum_add_distrib,add_div]

-- Pull a scalar out of a query average.
theorem mean_mul (x : Census n) (p : Phase) (a : ℝ) (f : Cases n p → ℝ) :
    x.mean p (fun i => a * f i) = a * x.mean p f := by
  unfold mean
  rw [← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

-- Monotonicity needs to hold only on outcomes of positive weight.
theorem mean_le {f g : Cases n p → ℝ} (h : ∀ i, 0 < x.coeff p i → f i ≤ g i) :
    x.mean p f ≤ x.mean p g := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (denom_nonneg x p)
  rcases (coeff_nonneg x p i).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h i he) he.le

-- At a regular census in an enabled phase, ordinary weight is at most one.
theorem mean_one_le (h : x.Regular) (hp : x.Enabled p) : x.mean p (fun _ => 1) ≤ 1 := by
  exact (le_add_of_nonneg_right (hazard_nonneg x p)).trans_eq (mean_one h hp)

/-- Average of changes of a function, excluding the cost of a collision. -/
def drift (x : Census n) (p : Phase) (f : Census n → ℝ) :=
  x.mean p (fun i => f (x.successor p i) - f x)

private theorem fourth_estimate (w d : ℝ) (hw : 1 ≤ w) :
    (w + d)^4 - w^4 ≤ 4*w^3*d + 7*w^2*(1 + d^4) := by
  have hd : 4*w*d^3 ≤ 2*w^2*d^2 + 2*d^4 := by nlinarith [sq_nonneg (w*d-d^2)]
  have hs : 2*d^2 ≤ 1+d^4 := by nlinarith [sq_nonneg (1-d^2)]
  have ha := mul_le_mul_of_nonneg_left hs (sq_nonneg w)
  have hb := mul_le_mul_of_nonneg_right (show 1 ≤ w^2 by nlinarith) (show 0 ≤ d^4 by positivity)
  linarith only [hd,ha,hb,sq_nonneg w,show 0 ≤ w^2*d^4 by positivity]

-- For an enabled regular query with jump fourth moment at most `H` and drift at most `-1`, the
-- cubic saving applies when `W ≥ 1` and `W ≥ 7*(1+H)`.
private theorem drift_fourth (h : x.Regular) (hp : x.Enabled p) (W : Census n → ℝ)
    {H : ℝ} (hw : 1 ≤ W x) (hH : 7 * (1 + H) ≤ W x) (hd : x.drift p W ≤ -1)
    (hm : x.mean p (fun i => (W (x.successor p i) - W x) ^ 4) ≤ H) :
    x.drift p (fun y => W y ^ 4) ≤ -3 * W x ^ 3 := by
  let d := fun i => W (x.successor p i) - W x
  have hw₀ : 0 ≤ W x := by linarith
  have he (i) : W (x.successor p i)^4 - W x^4 ≤
      4 * W x^3 * d i + 7 * W x^2 * (1 + d i^4) := by
    simpa only [d,add_sub_cancel] using fourth_estimate (W x) (d i) hw
  refine (mean_le (x := x) (p := p) (fun i _ => he i)).trans ?_
  rw [mean_add,mean_mul,mean_mul,mean_add]
  have ht : x.mean p d ≤ -1 := hd
  have ht' : x.mean p (fun _ => 1) + x.mean p (fun i => d i^4) ≤ 1 + H :=
    add_le_add (mean_one_le h hp) hm
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ W x ^ 3 by positivity),
    mul_le_mul_of_nonneg_left ht' (sq_nonneg (W x)),mul_le_mul_of_nonneg_right hH (sq_nonneg (W x))]

-- The Bellman comparison in increment form.
private theorem forecast_le_iff (V : Price n) (g : Bool) (h : x.Regular) (hp : x.Enabled p) :
    forecast V g x p ≤ V g x ↔
      x.mean p (fun i => V (keep g p) (x.successor p i) - V g x) +
        x.hazard p * (exceptional V g x - V g x) ≤ 0 := by
  have he (f : Cases n p → ℝ) : x.mean p (fun i => f i - V g x) =
      x.mean p f + (-V g x) * x.mean p (fun _ => 1) := by
    rw [← mean_mul,← mean_add]
    simp only [sub_eq_add_neg,mul_one]
  rw [forecast_eq V g h hp,he (fun i => V (keep g p) (x.successor p i))]
  rw [show x.mean p (fun _ => 1) = 1 - x.hazard p by linarith [mean_one h hp]]
  constructor <;> intro hh <;> linarith

-- Use the drift and moment bounds to absorb the affine and repair costs within the cubic saving.
private theorem query_bound (V : Price n) (g : Bool) (h : x.Regular) (hp : x.Enabled p)
    (L W : Census n → ℝ) {H r : ℝ} (hn : 0 < (n : ℝ)) (hr : 0 ≤ r)
    (hw : 1 ≤ W x) (hH : 7 * (1 + H) ≤ W x) (hd : x.drift p W ≤ -1)
    (hm : x.mean p (fun i => (W (x.successor p i) - W x) ^ 4) ≤ H)
    (hL : x.drift p L ≤ r * W x ^ 3)
    (hE : x.hazard p * ((n : ℝ) * (exceptional V g x - V g x)) ≤ 2 * r * W x ^ 3)
    (hV : ∀ i, 0 < x.coeff p i → (n : ℝ) * (V (keep g p) (x.successor p i) - V g x) ≤
      (L (x.successor p i) - L x) + r * (W (x.successor p i) ^ 4 - W x ^ 4)) :
    forecast V g x p ≤ V g x := by
  have hh := mean_le (x := x) (p := p) hV
  rw [mean_mul,mean_add,mean_mul] at hh
  have h₄ := mul_le_mul_of_nonneg_left (drift_fourth h hp W hw hH hd hm) hr
  rw [forecast_le_iff V g h hp]
  apply nonpos_of_mul_nonpos_right _ hn
  unfold drift at h₄ hL
  linarith only [hL,h₄,hE,hh]

/-- Data frozen at the start of an episode, in units of one occurrence. -/
structure Local (n : ℕ) where
  /-- States reachable in this episode, or a forward-invariant overestimate. -/
  domain : Census n → Prop
  /-- Affine approximation to the continuation value multiplied by the population. -/
  linear : Census n → ℝ
  /-- A shifted workload controlling the total size of an episode. -/
  work : Census n → ℝ
  /-- Small regularisation coefficient before the reserve is spent. -/
  small : ℝ
  /-- Premium coefficient charged for remaining negative requests after a repair. -/
  large : ℝ
  /-- Fourth moment bound. -/
  moment : ℝ

namespace Local

variable (A : Local n)

/-- Use the large coefficient only for unguarded states with pending negative requests. -/
def rate (g : Bool) (x : Census n) := if g = true ∨ x.q false = 0 then A.small else A.large

/-- Scale the affine bound and the fourth-power correction back to a loss. -/
def raw (g : Bool) (x : Census n) : ℝ :=
  (A.linear x + A.rate g x * A.work x ^ 4) / n

open Classical in
/-- Outside the invariant domain pay a trivial upper bound on the continuation and on loss. -/
def price (f : Census n → ℝ) (g : Bool) (x : Census n) : ℝ :=
  if A.domain x then A.raw g x else max 1 (f x)

-- With ordered coefficients, an ordinary outcome of an enabled query cannot raise the rate.
private theorem rate_next (g : Bool) (h : A.small ≤ A.large) (hp : x.Enabled p) (i : Cases n p) :
    A.rate (keep g p) (x.successor p i) ≤ A.rate g x := by
  cases p with
  | neg =>
    change 0 < x.q false at hp
    cases g <;> simp [rate, keep, hp.ne']
    split <;> simp [h]
  | pos =>
    change Option Bool at i
    change x.q false = 0 ∧ _ at hp
    simp [rate,keep,successor,pay,hp.1]
  | dust =>
    change x.waiting = 0 ∧ _ at hp
    have hn : x.q false = 0 := Nat.eq_zero_of_add_eq_zero_right hp.1
    simp [rate,keep,successor,sweep,hn]

/-- Sufficient estimates for the ordinary part of a single query. -/
structure Ordinary (x : Census n) (p : Phase) : Prop where
  /-- The domain contains the outcomes of positive weight. -/
  next : ∀ i, 0 < x.coeff p i → A.domain (x.successor p i)
  /-- The workload has a strict negative trend. -/
  trend : x.drift p A.work ≤ -1
  /-- Fourth moments of its jumps are uniformly bounded. -/
  moment : x.mean p (fun i => (A.work (x.successor p i) - A.work x)^4) ≤ A.moment
  /-- The frozen affine drift is approximately nonpositive. -/
  cost : x.drift p A.linear ≤ A.small

/-- Conditions on an episode sufficient for every required Bellman inequality. -/
structure Sound : Prop where
  /-- The population is positive. -/
  pop : 0 < (n : ℝ)
  /-- The regularisation coefficient is positive. -/
  pos : 0 < A.small
  /-- The premium is no smaller than the regularisation coefficient. -/
  le : A.small ≤ A.large
  /-- All active states have sufficient workload to pay for the fourth moment. -/
  shift : ∀ x, A.domain x → 1 ≤ A.work x ∧ 7*(1+A.moment) ≤ A.work x
  /-- Ordinary moves provide the specified drift and moment bounds. -/
  basic : ∀ g x p, A.domain x → x.Regular → A.raw g x < 1 → x.Enabled p → A.Ordinary x p
  /-- A collision remains in the invariant domain. -/
  reset : ∀ g x, A.domain x → x.Regular → A.raw g x < 1 → 0 < x.q false →
    0 < x.hazard .neg → A.domain x.trigger.restart
  /-- A collision consumes at most the remaining cubic surplus. -/
  rare : ∀ g x, A.domain x → x.Regular → A.raw g x < 1 → 0 < x.q false →
    0 < x.hazard .neg → x.hazard .neg * ((n : ℝ) * (exceptional A.raw g x - A.raw g x)) ≤
      2 * A.rate g x * A.work x ^ 3

variable {A}

private theorem sound_query (ha : A.Sound) (f : Census n → ℝ) (g : Bool)
    (h : x.Regular) (hv : A.price f g x < 1) (hp : x.Enabled p) :
    forecast (A.price f) g x p ≤ A.price f g x := by
  classical
  have hx : A.domain x := by
    by_contra hh
    simp only [price,hh,↓reduceIte] at hv
    exact hv.not_ge (le_max_left _ _)
  have hv' : A.raw g x < 1 := by simpa only [price,hx,↓reduceIte] using hv
  have ho := ha.basic g x p hx h hv' hp
  obtain ⟨hw,hH⟩ := ha.shift x hx
  have hr : A.small ≤ A.rate g x := by
    unfold rate
    split
    · exact le_rfl
    · exact ha.le
  have hr' := ha.pos.le.trans hr
  have hn := ha.pop
  refine query_bound (A.price f) g h hp A.linear A.work hn hr' hw hH ho.trend ho.moment ?_ ?_ ?_
  · exact ho.cost.trans (hr.trans (le_mul_of_one_le_right hr' (one_le_pow₀ hw)))
  · rcases (hazard_nonneg x p).eq_or_lt with he|he
    · rw [← he, zero_mul]; have : 0 ≤ A.work x := by linarith
      positivity
    cases p with
    | neg =>
      have hrst := ha.reset g x hx h hv' hp he
      simpa only [price,exceptional,hx,hrst,↓reduceIte] using ha.rare g x hx h hv' hp he
    | pos | dust => simp [hazard,clash] at he
  · intro i hi
    have hy := ho.next i hi
    have hle := mul_le_mul_of_nonneg_right (A.rate_next g ha.le hp i)
      (show 0 ≤ A.work (x.successor p i)^4 by positivity)
    simp only [price,hx,hy,↓reduceIte,raw,mul_sub,mul_div_cancel₀ _ hn.ne']
    linarith only [hle]

-- A sound local certificate is a supersolution of the count recursions.
theorem Sound.comparison (ha : A.Sound) (f : Census n → ℝ) : Comparison (A.price f) :=
  ⟨fun g _ h hv hp => sound_query ha f g h hv (p := .neg) hp,
   fun g _ h hv h₁ h₂ => sound_query ha f g h hv (p := .pos) ⟨h₁,h₂⟩,
   fun g _ h hv h₁ h₂ => sound_query ha f g h hv (p := .dust) ⟨h₁,h₂⟩⟩

end Local

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
