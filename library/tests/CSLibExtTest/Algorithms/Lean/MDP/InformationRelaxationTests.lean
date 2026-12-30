/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.InformationRelaxation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for information relaxations

* Without penalty (`U = 0`), the bound is the expected value with perfect information.
* Guessing a fair coin twice: the state counts the correct guesses, and the final reward is the
  count. The optimal value from `x` is `x + 1`; with perfect information the decision maker
  always guesses right, and the bound without penalty is `x + 2`, not tight. With `U = V` the
  penalized value is `x + 1` along every path.
* With approximations within `e t` of the optimal values, the second theorem gives the bound
  `V 0 x + 2 * ∑ e t`, since `U t - V t` then varies by at most `2 e t`.
* The constant of the second theorem: one step, three actions, a noise uniform on three values, a
  hit when the action equals the noise, no reward, and `U = -1` after a hit and `1` after a miss,
  so that `U₁ - V₁` varies by `2`. The penalized value is `4/3` along every path; with `K` actions
  it is `2 (1 - 1/K)`, which tends to the variation `2`.
-/

open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.InformationRelaxation

/-- Without penalty, the optimal value is at most the expected value with perfect information. -/
example {S A W : Type*} [Fintype A] [Nonempty A] [Fintype W] {N : ℕ} {f : ℕ → S → A → W → S}
    {r : ℕ → S → A → ℝ} {g : S → ℝ} {q : ℕ → W → ℝ} (hq0 : ∀ t < N, ∀ w, 0 ≤ q t w)
    (hq1 : ∀ t < N, ∑ w, q t w = 1) {V : ℕ → S → ℝ} (hVN : ∀ x, V N x = g x)
    (hV : ∀ t < N, ∀ x, V t x = Finset.univ.sup' Finset.univ_nonempty fun a =>
      r t x a + ∑ w, q t w * V (t + 1) (f t x a w))
    {J : ℕ → S → (Fin N → W) → ℝ} (hJN : ∀ x ω, J N x ω = g x)
    (hJ : ∀ t (ht : t < N) x ω, J t x ω = Finset.univ.sup' Finset.univ_nonempty fun a =>
      r t x a + J (t + 1) (f t x a (ω ⟨t, ht⟩)) ω) (x : S) :
    V 0 x ≤ ∑ ω : Fin N → W, (∏ i : Fin N, q i (ω i)) * J 0 x ω :=
  (informationRelaxation_duality (U := 0) hq0 hq1 hVN hV hJN fun t ht x ω => by
    simp [hJ t ht x ω]).1 x

/-- The maximum over two values. -/
theorem sup'_bool (h : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty h = max (h false) (h true) :=
  le_antisymm (Finset.sup'_le _ _ fun a _ => by cases a <;> simp)
    (max_le (Finset.le_sup' h (Finset.mem_univ _)) (Finset.le_sup' h (Finset.mem_univ _)))

/-! ### Guessing a fair coin twice -/

/-- The number of correct guesses after guessing `a` when the coin shows `w`. -/
def next (_ : ℕ) (x : ℕ) (a w : Bool) : ℕ := x + if a = w then 1 else 0

/-- The fair coin. -/
noncomputable def coin (_ : ℕ) (_ : Bool) : ℝ := 1 / 2

/-- The optimal values: `x + (2 - t) / 2` correct guesses from `x` at time `t`. -/
noncomputable def optValue (t : ℕ) (x : ℕ) : ℝ := x + (2 - t) / 2

/-- The value with perfect information and no penalty: every remaining guess is right. -/
noncomputable def perfectValue (t : ℕ) (x : ℕ) (_ : Fin 2 → Bool) : ℝ := x + (2 - t)

theorem optValue_eq (t : ℕ) (x : ℕ) : optValue t x = Finset.univ.sup' Finset.univ_nonempty
    fun a => (0 : ℝ) + ∑ w, coin t w * optValue (t + 1) (next t x a w) := by
  rw [sup'_bool]
  simp only [Fintype.sum_bool, next, coin, optValue]
  push_cast
  norm_num
  ring_nf
  exact (max_self _).symm

theorem perfectValue_eq (t : ℕ) (ht : t < 2) (x : ℕ) (ω : Fin 2 → Bool) :
    perfectValue t x ω = Finset.univ.sup' Finset.univ_nonempty fun a =>
      (0 : ℝ) - ((0 : ℕ → ℕ → ℝ) (t + 1) (next t x a (ω ⟨t, ht⟩)) -
        ∑ w, coin t w * (0 : ℕ → ℕ → ℝ) (t + 1) (next t x a w)) +
        perfectValue (t + 1) (next t x a (ω ⟨t, ht⟩)) ω := by
  rw [sup'_bool]
  cases ω ⟨t, ht⟩ <;> simp [next, perfectValue] <;> ring_nf

/-- With perfect information and no penalty, the expected value is `x + 2`, strictly above the
optimal value `x + 1`: the bound is not tight. -/
example (x : ℕ) :
    optValue 0 x = x + 1 ∧
    ∑ ω : Fin 2 → Bool, (∏ i : Fin 2, coin i (ω i)) * perfectValue 0 x ω = x + 2 ∧
    optValue 0 x ≤ ∑ ω : Fin 2 → Bool, (∏ i : Fin 2, coin i (ω i)) * perfectValue 0 x ω := by
  refine ⟨by norm_num [optValue], ?_, ?_⟩
  · simp [coin, perfectValue]
    norm_num
    ring
  · exact (informationRelaxation_duality (g := fun x : ℕ => (x : ℝ))
      (fun _ _ _ => by norm_num [coin]) (fun _ _ => by norm_num [coin])
      (fun x => by norm_num [optValue]) (fun t _ x => optValue_eq t x)
      (fun x ω => by norm_num [perfectValue]) perfectValue_eq).1 x

/-- With `U = V`, every solution of the penalized recursion equals `x + 1` at time `0`, along
every path. -/
example (J : ℕ → ℕ → (Fin 2 → Bool) → ℝ) (hJN : ∀ x ω, J 2 x ω = x)
    (hJ : ∀ t (ht : t < 2) x ω, J t x ω = Finset.univ.sup' Finset.univ_nonempty fun a =>
      (0 : ℝ) - (optValue (t + 1) (next t x a (ω ⟨t, ht⟩)) -
        ∑ w, coin t w * optValue (t + 1) (next t x a w)) +
          J (t + 1) (next t x a (ω ⟨t, ht⟩)) ω) (x : ℕ) (ω : Fin 2 → Bool) :
    J 0 x ω = x + 1 := by
  rw [(informationRelaxation_duality (g := fun x : ℕ => (x : ℝ))
    (fun _ _ _ => by norm_num [coin]) (fun _ _ => by norm_num [coin])
    (fun x => by norm_num [optValue]) (fun t _ x => optValue_eq t x) hJN hJ).2 (fun _ _ => rfl) x ω]
  norm_num [optValue]

/-! ### The constant of the second theorem -/

/-- With approximations within `e t` of the optimal values, the bound is `V 0 x + 2 * ∑ e t`. -/
example {S A W : Type*} [Fintype A] [Nonempty A] [Fintype W] {N : ℕ} {f : ℕ → S → A → W → S}
    {r : ℕ → S → A → ℝ} {g : S → ℝ} {q : ℕ → W → ℝ} (hq0 : ∀ t < N, ∀ w, 0 ≤ q t w)
    (hq1 : ∀ t < N, ∑ w, q t w = 1) {V : ℕ → S → ℝ} (hVN : ∀ x, V N x = g x)
    (hV : ∀ t < N, ∀ x, V t x = Finset.univ.sup' Finset.univ_nonempty fun a =>
      r t x a + ∑ w, q t w * V (t + 1) (f t x a w))
    {U : ℕ → S → ℝ} {J : ℕ → S → (Fin N → W) → ℝ} (hJN : ∀ x ω, J N x ω = g x)
    (hJ : ∀ t (ht : t < N) x ω, J t x ω = Finset.univ.sup' Finset.univ_nonempty fun a =>
      r t x a - (U (t + 1) (f t x a (ω ⟨t, ht⟩)) - ∑ w, q t w * U (t + 1) (f t x a w)) +
        J (t + 1) (f t x a (ω ⟨t, ht⟩)) ω)
    {e : ℕ → ℝ} (he : ∀ t < N, ∀ x, |U (t + 1) x - V (t + 1) x| ≤ e (t + 1)) (x : S)
    (ω : Fin N → W) :
    J 0 x ω ≤ V 0 x + ∑ t ∈ Finset.range N, 2 * e (t + 1) :=
  (informationRelaxation_le_add hq0 hq1 hVN hV hJN hJ (s := fun t => 2 * e t)
    fun t ht x y => (abs_sub _ _).trans (by linarith [he t ht x, he t ht y])).1 x ω

/-- The maximum over three values. -/
theorem sup'_fin3 (h : Fin 3 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty h = max (h 0) (max (h 1) (h 2)) :=
  le_antisymm (Finset.sup'_le _ _ fun o _ => by fin_cases o <;> simp)
    (max_le (Finset.le_sup' h (Finset.mem_univ _))
      (max_le (Finset.le_sup' h (Finset.mem_univ _)) (Finset.le_sup' h (Finset.mem_univ _))))

/-- A hit when the action equals the noise. -/
def hit (_ : ℕ) (_ : Bool) (a w : Fin 3) : Bool := decide (a = w)

/-- The approximation: `-1` after a hit, `1` after a miss. -/
def approxValue (_ : ℕ) (y : Bool) : ℝ := if y then -1 else 1

/-- The penalized value along every path: `4/3` at time `0`, `0` at the end. -/
noncomputable def hitValue (t : ℕ) (_ : Bool) (_ : Fin 1 → Fin 3) : ℝ :=
  if t = 0 then 4 / 3 else 0

theorem hitValue_eq (t : ℕ) (ht : t < 1) (x : Bool) (ω : Fin 1 → Fin 3) :
    hitValue t x ω = Finset.univ.sup' Finset.univ_nonempty fun a =>
      (0 : ℝ) - (approxValue (t + 1) (hit t x a (ω ⟨t, ht⟩)) -
        ∑ w, (fun _ _ => (1 / 3 : ℝ)) t w * approxValue (t + 1) (hit t x a w)) +
        hitValue (t + 1) (hit t x a (ω ⟨t, ht⟩)) ω := by
  obtain rfl : t = 0 := by omega
  rw [sup'_fin3]
  simp only [Fin.sum_univ_three, hit, approxValue, hitValue]
  generalize ω ⟨0, ht⟩ = w
  fin_cases w <;> norm_num

/-- The optimal values are `0`, the approximation `U₁` minus `V₁ = 0` varies by `2`, and the
penalized value is `4/3` along every path, within the bound `V₀ + 2 = 2` of the second theorem. -/
example (x : Bool) (ω : Fin 1 → Fin 3) :
    hitValue 0 x ω = 4 / 3 ∧ hitValue 0 x ω ≤ 0 + 2 := by
  refine ⟨by simp [hitValue], ?_⟩
  have h := (informationRelaxation_le_add (N := 1) (f := hit) (r := fun _ _ _ => 0)
    (g := fun _ => 0) (q := fun _ _ => 1 / 3) (V := fun _ _ => 0) (U := approxValue)
    (J := hitValue) (s := fun _ => 2) (fun _ _ _ => by norm_num) (fun _ _ => by simp)
    (fun _ => rfl) (fun t _ x => by simp) (fun x ω => by simp [hitValue]) hitValue_eq
    (fun t _ y z => by cases y <;> cases z <;> norm_num [approxValue])).1 x ω
  simpa using h

end CSLibExtTest.Algorithms.Lean.MDP.InformationRelaxation
