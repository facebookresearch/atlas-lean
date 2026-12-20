/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineClassification
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Winnow (WINNOW1) for monotone disjunctions and Littlestone's mistake bound

Instances are `x ∈ {0, 1}ⁿ` (`Fin n → Bool`) and targets are monotone
disjunctions `x ↦ ⋁_{i ∈ R} xᵢ` (`monotoneDisjunction R`). WINNOW1 with
promotion factor `α > 1` and threshold `θ > 0` keeps nonnegative weights, all
initially `1` (`System.init`, `System.nonneg`); predicts `1` when the active
weight sum (`activeSum`) exceeds `θ`, `0` when it is below `θ`, and a fixed
tie bit at equality (`System.predict_eq`); and updates weights only on
mistakes and only on active variables, promoting after a false negative and
eliminating after a false positive (`System.update`). The learner
`System.predict` matches the online classification protocol, so its mistakes
are counted by `OnlineClassification.mistakes`.

## Main definitions and statements

* `winnow1`: the WINNOW1 system, whose weights after a history are the fold of the update over
  it.
* `winnow1_mistakes_le`: Littlestone's mistake bound `α k (log_α θ + 1) + n / θ` on every finite
  sequence labelled by a monotone disjunction of `k` variables, for `α > 1` and `α θ ≥ 1` and any
  tie bit, with the specializations `α = 2, θ = n` and `α = 2, θ = n / k`.

## Implementation notes

The mistake bound holds for every `System`, which determines the weights and predictions after
every history (`System.mistakes_le`), and so for `winnow1`. The proof is Littlestone's, in one
potential: `∑ᵢ wᵢ + θ M - α θ ∑_{i ∈ R} log_α wᵢ`, for `M` the number of mistakes and `R` the
relevant variables, never increases. A promotion adds `θ` to `θ M`, at most `(α - 1) θ` to the
total weight, as the active weight sum is then at most `θ`, and at least `1` to the relevant log
sum, as some relevant variable is active; an elimination adds `θ` to `θ M`, removes at least `θ`
from the total weight, and touches no relevant weight. The relevant weights stay in `(0, α θ]`, as
a weight is promoted only when it is at most the active weight sum, which is at most `θ`.

## References

* N. Littlestone, *Learning quickly when irrelevant attributes abound: a new linear-threshold
  algorithm*, Machine Learning 2(4) (1988) 285–318, Section 5: Algorithm 3 (WINNOW1), Table 2,
  Theorem 7 with Lemmas 3–5. Read in the published version, open access at Springer.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Winnow1

/-- **Monotone disjunction.** The target concept for a set `R` of relevant
variables (`Fin n` for `{1, …, n}`): `x ↦ ⋁_{i ∈ R} xᵢ`, true exactly when
some relevant variable is active in `x`. -/
def monotoneDisjunction {n : ℕ} (R : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (∃ i ∈ R, x i = true)

/-- **Active weight sum.** The total weight of the active variables of `x`:
`∑_{i : xᵢ = 1} wᵢ`. -/
def activeSum {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => x i = true), w i

/-- **WINNOW1 system.**
For a dimension `n`, real parameters `α` and `θ`, and a Boolean `tie`, the system assigns real
coordinate weights after each history of labelled Boolean vectors of length `n` and predicts a
Boolean label for the next vector. The weights start at 1 and are nonnegative after every history.
The prediction is true when the active weight sum exceeds θ, false when it is below θ, and tie when
it equals θ. A correct prediction leaves every weight unchanged. After a false negative, multiply
each active weight by α; after a false positive, set each active weight to 0. Inactive weights do
not change. -/
structure System (n : ℕ) (α θ : ℝ) (tie : Bool) where
  weights : List ((Fin n → Bool) × Bool) → Fin n → ℝ
  predict : List ((Fin n → Bool) × Bool) → (Fin n → Bool) → Bool
  init : weights [] = fun _ => 1
  nonneg : ∀ S i, 0 ≤ weights S i
  predict_eq : ∀ S x,
    predict S x =
      if θ < activeSum (weights S) x then true
      else if activeSum (weights S) x < θ then false
      else tie
  update : ∀ S x b,
    weights (S ++ [(x, b)]) =
      if predict S x = b then weights S
      else if b = true then
        fun i => if x i = true then α * weights S i else weights S i
      else
        fun i => if x i = true then 0 else weights S i

-- The prediction of WINNOW1 from the weights `w`: true above the threshold, false below it,
-- and the tie bit at equality.
noncomputable def predictWith {n : ℕ} (θ : ℝ) (tie : Bool) (w : Fin n → ℝ)
    (x : Fin n → Bool) : Bool :=
  if θ < activeSum w x then true else if activeSum w x < θ then false else tie

-- One update of the weights on the labelled example `e`.
noncomputable def step {n : ℕ} (α θ : ℝ) (tie : Bool) (w : Fin n → ℝ)
    (e : (Fin n → Bool) × Bool) : Fin n → ℝ :=
  if predictWith θ tie w e.1 = e.2 then w
  else if e.2 = true then fun i => if e.1 i = true then α * w i else w i
  else fun i => if e.1 i = true then 0 else w i

-- The weights after a history: the updates folded over it from the unit weights.
noncomputable def weightsAfter {n : ℕ} (α θ : ℝ) (tie : Bool)
    (S : List ((Fin n → Bool) × Bool)) : Fin n → ℝ :=
  S.foldl (step α θ tie) fun _ => 1

-- The updates keep the weights nonnegative.
theorem foldl_step_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (θ : ℝ) (tie : Bool)
    (S : List ((Fin n → Bool) × Bool)) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (i : Fin n) :
    0 ≤ S.foldl (step α θ tie) w i := by
  induction S generalizing w with
  | nil => exact hw i
  | cons e S ih =>
    refine ih _ fun j => ?_
    unfold step
    split_ifs
    · exact hw j
    · dsimp only
      split_ifs
      · exact mul_nonneg hα (hw j)
      · exact hw j
    · dsimp only
      split_ifs
      · exact le_refl (0 : ℝ)
      · exact hw j

/-- **Winnow (WINNOW1) for monotone disjunctions.** Instances are
`x ∈ {0, 1}ⁿ` and targets are monotone disjunctions
`x ↦ ⋁_{i ∈ R} xᵢ` (`monotoneDisjunction R`). WINNOW1 with promotion factor
`α > 1` and threshold `θ > 0` keeps weights `wᵢ ≥ 0`, all initially `1`;
predicts `1` when the active weight sum exceeds `θ`, `0` when it is below
`θ`, and the fixed bit `tie` at equality; and, only on mistakes and only on
active variables, promotes (multiplies by `α`) after a false negative and
eliminates (sets to `0`) after a false positive.

Source: Nick Littlestone, *Learning quickly when irrelevant attributes
abound: a new linear-threshold algorithm*, Machine Learning 2(4) (1988). -/
noncomputable def winnow1 {n : ℕ} (α θ : ℝ) (tie : Bool) (hα : 1 < α) (_hθ : 0 < θ) :
    System n α θ tie where
  weights := weightsAfter α θ tie
  predict S x := predictWith θ tie (weightsAfter α θ tie S) x
  init := rfl
  nonneg S i := foldl_step_nonneg (by linarith) θ tie S _ (fun _ => zero_le_one) i
  predict_eq _ _ := rfl
  update S x b := by
    simp only [weightsAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl

open OnlineClassification

-- The mistakes on a sequence with one more example at the end.
private theorem mistakes_append_singleton {X : Type*} (A : List (X × Bool) → X → Bool)
    (S : List (X × Bool)) (e : X × Bool) :
    mistakes A (S ++ [e]) = mistakes A S + (if A S e.1 = e.2 then 0 else 1) := by
  induction S generalizing A with
  | nil => simp [mistakes_cons]
  | cons e₀ S ih =>
    rw [List.cons_append, mistakes_cons, mistakes_cons, ih]
    ring

namespace System

variable {n : ℕ} {α θ : ℝ} {tie : Bool}

-- A weight of an active variable is at most the active weight sum.
theorem le_activeSum (W : System n α θ tie) (S : List ((Fin n → Bool) × Bool))
    (x : Fin n → Bool) {i : Fin n} (hi : x i = true) : W.weights S i ≤ activeSum (W.weights S) x :=
  Finset.single_le_sum (fun j _ => W.nonneg S j) (by simp [hi])

-- Multiplying the active weights by `α` adds `(α - 1)` times the active weight sum to the total.
theorem sum_promote (w : Fin n → ℝ) (x : Fin n → Bool) :
    ∑ i, (if x i = true then α * w i else w i) = ∑ i, w i + (α - 1) * activeSum w x := by
  have h : ∀ i, (if x i = true then α * w i else w i) =
      w i + (if x i = true then (α - 1) * w i else 0) := by
    intro i
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, activeSum, Finset.sum_filter,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

-- Setting the active weights to `0` removes the active weight sum from the total.
theorem sum_eliminate (w : Fin n → ℝ) (x : Fin n → Bool) :
    ∑ i, (if x i = true then 0 else w i) = ∑ i, w i - activeSum w x := by
  have h : ∀ i, (if x i = true then 0 else w i) = w i - (if x i = true then w i else 0) := by
    intro i
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, activeSum, Finset.sum_filter]

-- Littlestone's potential `∑ᵢ wᵢ + θ M - α θ ∑_{i ∈ R} log_α wᵢ` is at most its initial value
-- `n`, and the relevant weights stay in `(0, α θ]`.
theorem potential_le (W : System n α θ tie) (hα : 1 < α) (hαθ : 1 ≤ α * θ)
    (R : Finset (Fin n)) (ex : List ((Fin n → Bool) × Bool))
    (hlabel : ∀ e ∈ ex, e.2 = monotoneDisjunction R e.1) :
    (∀ i ∈ R, 0 < W.weights ex i ∧ W.weights ex i ≤ α * θ) ∧
      ∑ i, W.weights ex i + θ * (mistakes W.predict ex : ℝ) -
        α * θ * ∑ i ∈ R, Real.logb α (W.weights ex i) ≤ n := by
  have hα0 : 0 < α := by linarith
  have hθ : 0 < θ := by
    by_contra h
    push Not at h
    nlinarith
  induction ex using List.reverseRecOn with
  | nil =>
    simp only [W.init, mistakes_nil, Real.logb_one, Finset.sum_const_zero, mul_zero, sub_zero,
      Nat.cast_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, le_refl, and_true]
    exact fun i _ => ⟨one_pos, hαθ⟩
  | append_singleton h e ih =>
    obtain ⟨x, b⟩ := e
    have hlab : b = monotoneDisjunction R x := hlabel (x, b) (by simp)
    obtain ⟨hR, hpot⟩ := ih fun e he => hlabel e (by simp [he])
    have hupd := W.update h x b
    have hpred := W.predict_eq h x
    rw [mistakes_append_singleton]
    by_cases hc : W.predict h x = b
    · rw [ite_eq_left hc] at hupd
      simp only [hupd, hc, ite_true, add_zero]
      exact ⟨hR, hpot⟩
    · rw [ite_eq_right hc] at hupd
      simp only [hc, ite_false, Nat.cast_add, Nat.cast_one]
      cases b with
      | true =>
        -- A promotion: the prediction was false, so the active weight sum is at most `θ`.
        simp only [ite_true] at hupd
        have hA : activeSum (W.weights h) x ≤ θ := by
          by_contra hlt
          push Not at hlt
          rw [ite_eq_left hlt] at hpred
          exact hc hpred
        obtain ⟨j, hjR, hjx⟩ : ∃ j ∈ R, x j = true := by
          simpa [monotoneDisjunction] using hlab.symm
        have hlog : ∀ i ∈ R, Real.logb α (if x i = true then α * W.weights h i else W.weights h i) =
            Real.logb α (W.weights h i) + (if x i = true then 1 else 0) := by
          intro i hi
          split_ifs
          · rw [Real.logb_mul hα0.ne' (hR i hi).1.ne', Real.logb_self_eq_one hα]
            ring
          · ring
        have hcount : (1 : ℝ) ≤ ∑ i ∈ R, (if x i = true then (1 : ℝ) else 0) := by
          have := Finset.single_le_sum (f := fun i => if x i = true then (1 : ℝ) else 0)
            (fun i _ => by positivity) hjR
          simpa [hjx] using this
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [hupd]
          dsimp only
          split_ifs with hxi
          · have hle := le_activeSum W h x hxi
            exact ⟨mul_pos hα0 (hR i hi).1, by nlinarith⟩
          · exact hR i hi
        · rw [hupd, sum_promote, Finset.sum_congr rfl hlog, Finset.sum_add_distrib]
          have h1 : (α - 1) * activeSum (W.weights h) x ≤ (α - 1) * θ :=
            mul_le_mul_of_nonneg_left hA (by linarith)
          have h2 : α * θ * 1 ≤ α * θ * ∑ i ∈ R, (if x i = true then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left hcount (by positivity)
          nlinarith
      | false =>
        -- An elimination: the prediction was true, so the active weight sum is at least `θ`,
        -- and no relevant variable is active.
        simp only [Bool.false_eq_true, ite_false] at hupd
        have hA : θ ≤ activeSum (W.weights h) x := by
          by_contra hlt
          push Not at hlt
          rw [ite_eq_right (not_lt.2 hlt.le), ite_eq_left hlt] at hpred
          exact hc hpred
        have hoff : ∀ i ∈ R, x i = false := by
          intro i hi
          by_contra hx
          have : monotoneDisjunction R x = true := by
            simp only [monotoneDisjunction, decide_eq_true_eq]
            exact ⟨i, hi, by simpa using hx⟩
          rw [← hlab] at this
          exact Bool.false_ne_true this
        have hsame : ∀ i ∈ R, (if x i = true then 0 else W.weights h i) = W.weights h i := by
          intro i hi
          simp [hoff i hi]
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [hupd]
          dsimp only
          rw [hsame i hi]
          exact hR i hi
        · have hL' : ∑ i ∈ R, Real.logb α (W.weights (h ++ [(x, false)]) i) =
              ∑ i ∈ R, Real.logb α (W.weights h i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hupd]
            dsimp only
            rw [hsame i hi]
          have hS : ∑ i, W.weights (h ++ [(x, false)]) i =
              ∑ i, W.weights h i - activeSum (W.weights h) x := by
            rw [hupd]
            exact sum_eliminate _ _
          rw [hL', hS]
          nlinarith

-- Littlestone's mistake bound for every system.
theorem mistakes_le (W : System n α θ tie) (hα : 1 < α) (hαθ : 1 ≤ α * θ)
    (R : Finset (Fin n)) (ex : List ((Fin n → Bool) × Bool))
    (hlabel : ∀ e ∈ ex, e.2 = monotoneDisjunction R e.1) :
    (mistakes W.predict ex : ℝ) ≤ α * R.card * (Real.logb α θ + 1) + n / θ := by
  have hα0 : 0 < α := by linarith
  have hθ : 0 < θ := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨hR, hpot⟩ := potential_le W hα hαθ R ex hlabel
  have hsum : 0 ≤ ∑ i, W.weights ex i := Finset.sum_nonneg fun i _ => W.nonneg ex i
  have hlogθ : Real.logb α (α * θ) = 1 + Real.logb α θ := by
    rw [Real.logb_mul hα0.ne' hθ.ne', Real.logb_self_eq_one hα]
  have hL : ∑ i ∈ R, Real.logb α (W.weights ex i) ≤ R.card * (Real.logb α θ + 1) := by
    have := Finset.sum_le_card_nsmul R (fun i => Real.logb α (W.weights ex i))
      (1 + Real.logb α θ) fun i hi => by
        rw [← hlogθ]
        exact Real.logb_le_logb_of_le hα (hR i hi).1 (hR i hi).2
    rw [nsmul_eq_mul] at this
    linarith
  have hM : θ * (mistakes W.predict ex : ℝ) ≤ n + α * θ * (R.card * (Real.logb α θ + 1)) := by
    have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ α * θ)
    linarith
  have key : (mistakes W.predict ex : ℝ) ≤
      (n + α * θ * (R.card * (Real.logb α θ + 1))) / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  calc (mistakes W.predict ex : ℝ) ≤ (n + α * θ * (R.card * (Real.logb α θ + 1))) / θ := key
    _ = α * R.card * (Real.logb α θ + 1) + n / θ := by
      field_simp
      ring

end System

/-- **Littlestone's Winnow mistake bound `α k (log_α θ + 1) + n / θ`.** Let every example of a
finite sequence over `{0, 1}ⁿ` be labelled by the monotone disjunction of a set `R` of `k`
variables. If `α > 1` and `α θ ≥ 1`, then WINNOW1 with promotion factor `α`, threshold `θ`
(positive, as `α θ ≥ 1` implies) and any tie bit makes at most `α k (log_α θ + 1) + n / θ`
mistakes on the sequence, independently of its length. Specializations: for `n ≥ 1`, `α = 2` and
`θ = n` give at most `2 k (log₂ n + 1) + 1` mistakes; for `1 ≤ k ≤ n`, `α = 2` and `θ = n / k`
give at most `2 k log₂ (n / k) + 3 k`.

Source: N. Littlestone, *Learning quickly when irrelevant attributes abound: a new
linear-threshold algorithm*, Machine Learning 2(4) (1988) 285–318, Section 5, Theorem 7 with its
proof (Lemmas 3–5), and the specialization `θ = n`, `α = 2` after it, for WINNOW1 (Algorithm 3);
the specialization `θ = n / k` is derived here. -/
theorem winnow1_mistakes_le {n : ℕ} (tie : Bool) (R : Finset (Fin n))
    (ex : List ((Fin n → Bool) × Bool)) (hlabel : ∀ e ∈ ex, e.2 = monotoneDisjunction R e.1) :
    (∀ (α θ : ℝ) (hα : 1 < α) (hθ : 0 < θ), 1 ≤ α * θ →
      (mistakes (winnow1 α θ tie hα hθ).predict ex : ℝ) ≤
        α * R.card * (Real.logb α θ + 1) + n / θ) ∧
    (∀ hθ : (0 : ℝ) < n,
      (mistakes (winnow1 2 n tie one_lt_two hθ).predict ex : ℝ) ≤
        2 * R.card * (Real.logb 2 n + 1) + 1) ∧
    (∀ hθ : (0 : ℝ) < n / R.card, 1 ≤ R.card →
      (mistakes (winnow1 2 (n / R.card) tie one_lt_two hθ).predict ex : ℝ) ≤
        2 * R.card * Real.logb 2 (n / R.card) + 3 * R.card) := by
  refine ⟨fun α θ hα hθ hαθ => System.mistakes_le _ hα hαθ R ex hlabel, fun hθ => ?_,
    fun hθ hk => ?_⟩
  · have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.cast_pos.1 hθ)
    have h := System.mistakes_le (winnow1 2 n tie one_lt_two hθ) one_lt_two (by linarith) R ex
      hlabel
    rwa [div_self hθ.ne'] at h
  · have hkn : (R.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ R).trans (by simp)
    have hk' : (1 : ℝ) ≤ R.card := by exact_mod_cast hk
    have hn0 : (0 : ℝ) < n := by linarith
    have hαθ : (1 : ℝ) ≤ 2 * (n / R.card) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      linarith
    have h := System.mistakes_le (winnow1 2 (n / R.card) tie one_lt_two hθ) one_lt_two hαθ R ex
      hlabel
    have hdiv : (n : ℝ) / (n / R.card) = R.card := by
      field_simp
    rw [hdiv] at h
    linarith

end Cslib.MachineLearning.Winnow1
