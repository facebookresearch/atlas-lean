/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Prices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting a single free decision from a continuous mixture

For a feasible mixture and a supported test that vanishes on pure cells, a request at a
missing cell can be replaced in the cost calculation by pure occurrences. Under the strict
cost inequality a single admissible action suffices; the action need not be randomised.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Finset Occupancy Rates

variable {n : ℕ} {x : Census n} {L : Toll} {q : Quotas} {w : TestFn} {T : ℝ} {s : Scale}

/-- Available pure occurrence, with no opposite occurrence at the same variable. -/
def Reservoir (x : Census n) : Prop := ∃ v b, 0 < x.d v b ∧ x.d v (!b) = 0

/-- Mixed occurrences as a test of the two degrees. -/
def totalMixed (i j : ℕ) : ℝ := if i = 0 ∨ j = 0 then 0 else (i:ℝ)+j

-- The unused part of the volume supplies a pure occurrence.
theorem reservoir_of_lt (h : x.score totalMixed < x.volume) : x.Reservoir := by
  by_contra hn
  apply h.not_ge
  unfold volume score
  refine sum_le_sum fun v _ => ?_
  have hh : ∀ b, 0 < x.d v b → x.d v (!b) ≠ 0 := fun b hb he => hn ⟨v,b,hb,he⟩
  by_cases he : x.d v true = 0
  · have hf : x.d v false = 0 := by by_contra hh'; exact hh false (Nat.pos_of_ne_zero hh') he
    simp [totalMixed,he,hf]
  · have hf : x.d v false ≠ 0 := hh true (Nat.pos_of_ne_zero he)
    simp [totalMixed,he,hf]

/-- A test giving zero weight to every unoccupied cell. -/
def Supported (x : Census n) (f : TestFn) : Prop :=
  ∀ i j, (¬∃ v, x.d v true = i ∧ x.d v false = j) → f i j = 0

/-- Sum a test against the mixed free-action rates for indices from one through sixteen. -/
def schedule (w f : TestFn) : ℝ := ∑ ij ∈ square 17, w ij.1 ij.2 * f ij.1 ij.2

/-- Nonnegative rates, two residual quota constraints, a total bound and a pure reserve. -/
structure Feasible (q : Quotas) (x : Census n) (w : TestFn) (T : ℝ) : Prop where
  /-- The weights are nonnegative. -/
  nonneg : ∀ i j, 0 ≤ w i j
  /-- The majority sign fits in the positive quota. -/
  pos : schedule w (fun i j => (max i j : ℕ)) ≤ q.pos x
  /-- The minority sign fits in the negative quota. -/
  neg : schedule w (fun i j => (min i j : ℕ)) ≤ q.neg x
  /-- Upper bound on the sum of the residual quotas. -/
  total : q.pos x + q.neg x ≤ T
  /-- At least one pure occurrence is available. -/
  reserve : x.Reservoir

/-- Net cost of the two quotas after all free mixed requests. -/
def net (q : Quotas) (x : Census n) (w : TestFn) (L : Toll) : ℝ :=
  q.pos x * L.good + q.neg x * L.bad - schedule w L.test

/-- Workload allowance for a pure pick or a whole pick from the stored square. -/
def Scale.initial (s : Scale) := s.S + 32 * (s.A + 1)

private theorem solo_cost (hm : Mixed L.test) (v : Fin n) (b c : Bool) (h : x.d v (!b) = 0) :
    L.eval (x.solo v b c) - L.eval x = if c then L.good else L.bad := by
  rw [Toll.eval_solo]
  cases b <;> simp at h <;> simp [Toll.erase,h,hm.1,hm.2]

private theorem load_solo (hs : s.Valid) (hq : x.Quiet) (v : Fin n) (b c : Bool) :
    (x.load s.S s.A).eval (x.solo v b c) ≤ s.initial := by
  have h := Toll.eval_solo (x.load s.S s.A) x v b c
  rw [load_start hq] at h
  have h₁ : (x.d v true:ℝ) ≤ ((x.d v true - 1:ℕ):ℝ) + 1 := by
    exact_mod_cast (by omega : x.d v true ≤ x.d v true - 1 + 1)
  have h₂ : (x.d v false:ℝ) ≤ ((x.d v false - 1:ℕ):ℝ) + 1 := by
    exact_mod_cast (by omega : x.d v false ≤ x.d v false - 1 + 1)
  have he : (x.load s.S s.A).erase (x.d v true) (x.d v false) b ≤ 1 := by
    cases b <;> simp only [Toll.erase,load,↓reduceIte,Bool.false_eq_true] <;> linarith
  have hc : (if c then (x.load s.S s.A).good else (x.load s.S s.A).bad) ≤ s.A := by
    cases c <;> simp [load]
    linarith [hs.neg]
  unfold Scale.initial
  linarith only [hs.neg,h,he,hc]

private theorem load_whole (hs : s.Valid) (hq : x.Quiet) (v : Fin n) (b : Bool)
    (hi : x.d v true ≤ 16) (hj : x.d v false ≤ 16) :
    (x.load s.S s.A).eval (x.marked v b) ≤ s.initial := by
  have h := Toll.eval_marked (x.load s.S s.A) x v b
  rw [load_start hq] at h
  have h₁ : (x.d v true:ℝ) ≤ 16 := by exact_mod_cast hi
  have h₂ : (x.d v false:ℝ) ≤ 16 := by exact_mod_cast hj
  have ha : 0 ≤ s.A := by linarith [hs.neg]
  have he : (x.load s.S s.A).assign (x.d v true) (x.d v false) b ≤ 32*(s.A+1) := by
    cases b <;> simp only [Toll.assign,load,↓reduceIte,Bool.false_eq_true,Nat.cast_zero] <;>
      linarith [hs.neg,mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ ha]
  unfold Scale.initial
  linarith only [h,he]

private theorem majority_cost (hm : Mixed L.test) (x : Census n) (v : Fin n) :
    L.eval (x.marked v (decide (x.d v false ≤ x.d v true))) - L.eval x =
      (max (x.d v true) (x.d v false) : ℕ) * L.good +
      (min (x.d v true) (x.d v false) : ℕ) * L.bad - L.test (x.d v true) (x.d v false) := by
  rw [Toll.eval_marked,Toll.assign,hm.1]
  by_cases h : x.d v false ≤ x.d v true
  · simp only [h,decide_true,↓reduceIte,max_eq_left h,min_eq_right h]; ring
  · have h' := le_of_not_ge h
    simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,max_eq_right h',min_eq_left h']; ring

private theorem schedule_bound {a b : ℝ} (hf : Feasible q x w T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ ij ∈ square 17, L.test ij.1 ij.2 ≤ (max ij.1 ij.2 : ℕ) * a + (min ij.1 ij.2 : ℕ) * b) :
    schedule w L.test ≤ q.pos x * a + q.neg x * b := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hf.pos ha)
    (mul_le_mul_of_nonneg_right hf.neg hb))
  simp only [schedule,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun ij hij => ?_
  simpa only [mul_add,← mul_assoc] using mul_le_mul_of_nonneg_left (h ij hij) (hf.nonneg ij.1 ij.2)

-- Extract a single action from the strict mixture improvement under the feasibility and support
-- hypotheses.
private theorem Feasible.select (hf : Feasible q x w T) (hs : s.Valid) (hq : x.Quiet)
    (hm : Mixed L.test) (hsup : x.Supported L.test) {e : ℝ} (he : e ≤ 0)
    (hc : net q x w L < T * e) :
    ∃ z, Pick x z ∧ L.eval z - L.eval x ≤ e ∧ (x.load s.S s.A).eval z ≤ s.initial := by
  by_contra! hn
  have h₀ (z) (hz : Pick x z) (hw : (x.load s.S s.A).eval z ≤ s.initial) :
      e ≤ L.eval z - L.eval x := by
    by_contra! hlt; exact (hn z hz hlt.le).not_ge hw
  obtain ⟨v,b,hv,hb⟩ := hf.reserve
  have h₁ := h₀ _ (Pick.pure v b true hv hb) (load_solo hs hq _ _ _)
  have h₂ := h₀ _ (Pick.pure v b false hv hb) (load_solo hs hq _ _ _)
  rw [solo_cost hm v b true hb] at h₁
  rw [solo_cost hm v b false hb] at h₂
  have ha : 0 ≤ L.good - e := sub_nonneg.mpr h₁
  have hd : 0 ≤ L.bad - e := sub_nonneg.mpr h₂
  have hw := schedule_bound (L := L) hf ha hd
  have hh : schedule w L.test ≤ q.pos x*(L.good-e) + q.neg x*(L.bad-e) := by
    apply hw
    rintro ⟨i,j⟩ hij
    simp only [square,mem_product,mem_Ico] at hij
    change L.test i j ≤ (max i j:ℕ)*(L.good-e) + (min i j:ℕ)*(L.bad-e)
    by_cases h : ∃ u, x.d u true = i ∧ x.d u false = j
    · obtain ⟨u,rfl,rfl⟩ := h
      have hh := h₀ _ (Pick.whole u (decide (x.d u false ≤ x.d u true)))
        (load_whole hs hq u _ (by omega) (by omega))
      rw [majority_cost hm] at hh
      have ht : (1:ℝ) ≤ ((max (x.d u true) (x.d u false):ℕ):ℝ) +
          ((min (x.d u true) (x.d u false):ℕ):ℝ) := by
        exact_mod_cast (by omega : 1 ≤ max (x.d u true) (x.d u false) +
          min (x.d u true) (x.d u false))
      linarith only [hh,mul_le_mul_of_nonpos_right ht he]
    · rw [hsup i j h]; positivity
  unfold net at hc
  linarith only [hh,hc,mul_le_mul_of_nonpos_right hf.total he]

-- With valid scale and feasible rates at a quiet census, use the supported mixed test and strict
-- net-cost bound to cover the fourth-power correction.
theorem Feasible.pick (hf : Feasible q x w T) (hs : s.Valid) (hq : x.Quiet)
    (hm : Mixed L.test) (hsup : x.Supported L.test) {u : ℝ} (hu : n * u ≤ L.eval x)
    (hc : net q x w L < T * (n * u - L.eval x - s.r * s.initial ^ 4)) :
    ∃ z, Pick x z ∧ L.eval z + s.r*((x.load s.S s.A).eval z)^4 ≤ n*u := by
  have hr := hs.pos
  obtain ⟨z,hz,hc',hw⟩ := hf.select hs hq hm hsup
    (by linarith [show 0 ≤ s.r*s.initial^4 by positivity]) hc
  have h₁ := (zero_le_one.trans hs.start).trans (shift_le_load (below_pick hz) hs.neg s.S)
  refine ⟨z,hz,?_⟩
  linarith only [hc',mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ hw 4) hr.le]

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
