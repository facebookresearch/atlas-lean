/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TreeMirrorDescent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for mirror descent on a tree of decisions

* One state and one level: the update is $\sigma^+(a) = \sigma(a) e^{-\eta \ell(a)} /
  \sum_b \sigma(b) e^{-\eta \ell(b)}$, and from the uniform policy, with losses in $[0, 1]$ and a
  rate $\eta > 0$, the regret after $T$ rounds is at most $\log |A| / \eta + \eta T / 8$; with one
  action it is at most $\eta T / 8$.
* Two levels with two actions: at the root, one action leads to two states and the other to none.
  With the uniform policy, the losses $(0, 1)$ at the root, $(0, 1)$ and $(1, 1)$ at the two states
  below it and the rate $\log 2$: the normalizers are $3/4$ and $1/2$ below the root and $7/16$ at
  the root, the update is $(3/7, 4/7)$ at the root, $(2/3, 1/3)$ and $(1/2, 1/2)$ below it, the
  expected loss is $5/4$, the largest total loss of a plan is $2$ and the largest number of states
  that one plan can reach is $3$; the bound on the normalizer reads $\log(7/16) \le -\tfrac54 \log
  2 + \tfrac12 (\log 2)^2$.
* A policy that plays the action leading to no state at the root reaches the two states below it
  with weight $0$, and its value of the minimized quantity differs from that of the update.
* No round: the bound on the regret gives $0 \le D(\pi \,\|\, \sigma_0) / \eta$.
-/

namespace MathlibExtTest.GameTheory.TreeMirrorDescent

open Finset
open Real (log exp)
open MathlibExt.GameTheory.TreeMirrorDescent

/-! ### One state -/

/-- **The states of a tree with one state.** One state at the level $0$ and none below. -/
abbrev OneState : ℕ → Type
  | 0 => Unit
  | _ + 1 => Empty

/-- The states of each level of the tree with one state form a finite set. -/
instance instFintypeOneState : ∀ h, Fintype (OneState h)
  | 0 => inferInstanceAs (Fintype Unit)
  | _ + 1 => inferInstanceAs (Fintype Empty)

/-- The states of each level of the tree with one state have decidable equality. -/
instance instDecidableEqOneState : ∀ h, DecidableEq (OneState h)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | _ + 1 => inferInstanceAs (DecidableEq Empty)

/-- **The parents in the tree with one state.** There is no state below the level $0$. -/
def oneParent (A : Type*) : ∀ h, OneState (h + 1) → OneState h × A :=
  fun _ y => Empty.elim y

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [Fintype A] in
-- No state lies below the level `0`.
private theorem next_one (h : ℕ) (x : OneState h) (a : A) : next (oneParent A) h x a = ∅ := by
  ext y
  exact Empty.elim y

/-- **With one state and one level the update is the exponential-weights update.** -/
theorem one_state_update (η : ℝ) (σ ℓ : ∀ h, OneState h → A → ℝ) (a : A) :
    update (oneParent A) 1 η σ ℓ 0 () a =
      σ 0 () a * exp (-(η * ℓ 0 () a)) / ∑ b, σ 0 () b * exp (-(η * ℓ 0 () b)) := by
  simp only [update, normalizer, fromBelow, next_one, prod_empty, mul_one, Nat.sub_self,
    Nat.sub_zero, prod_const_one]

-- The largest total of a cost at the one state.
private theorem planMax_one [Nonempty A] (c : ∀ h, OneState h → A → ℝ) :
    ∑ x, planMax (oneParent A) 1 c 0 x = univ.sup' univ_nonempty fun a => c 0 () a := by
  simp only [planMax, fromBelow, next_one, sum_empty, add_zero, Nat.sub_zero]
  exact Fintype.sum_unique (ι := Unit) _

/-- **With one state, losses in $[0, 1]$ and a rate $\eta > 0$, the uniform start has regret at
most $\log |A| / \eta + \eta T / 8$ after $T$ rounds.** -/
theorem one_state_regret [Nonempty A] {η : ℝ} (hη : 0 < η) (ℓ : ℕ → ∀ h, OneState h → A → ℝ)
    (T : ℕ) (hℓ : ∀ t < T, ∀ a, 0 ≤ ℓ t 0 () a ∧ ℓ t 0 () a ≤ 1)
    (π : ∀ h, OneState h → A → ℝ) (hπ : IsPolicy 1 π) :
    ∑ t ∈ range T, (planLoss (oneParent A) 1
        (run (oneParent A) 1 η (fun _ _ _ => (Fintype.card A : ℝ)⁻¹) ℓ t) (ℓ t) -
      planLoss (oneParent A) 1 π (ℓ t)) ≤ log (Fintype.card A) / η + η * T / 8 := by
  have h := (uniform_start (oneParent A) 1).2.1 η hη ℓ T 1
    (fun t ht h hh x a => by
      obtain rfl : h = 0 := by omega
      exact (hℓ t ht a).1)
    (fun t ht => by
      rw [planMax_one]
      exact sup'_le _ _ fun a _ => (hℓ t ht a).2) π hπ
  rw [planMax_one, sup'_const, one_mul, one_pow, mul_one] at h
  exact h

/-- **With one state and one action, the uniform start has regret at most $\eta T / 8$.** -/
theorem one_action_regret {η : ℝ} (hη : 0 < η) (ℓ : ℕ → ∀ h, OneState h → Unit → ℝ) (T : ℕ)
    (hℓ : ∀ t < T, 0 ≤ ℓ t 0 () () ∧ ℓ t 0 () () ≤ 1) (π : ∀ h, OneState h → Unit → ℝ)
    (hπ : IsPolicy 1 π) :
    ∑ t ∈ range T, (planLoss (oneParent Unit) 1
        (run (oneParent Unit) 1 η (fun _ _ _ => (Fintype.card Unit : ℝ)⁻¹) ℓ t) (ℓ t) -
      planLoss (oneParent Unit) 1 π (ℓ t)) ≤ η * T / 8 := by
  have h := one_state_regret hη ℓ T (fun t ht _ => hℓ t ht) π hπ
  have hl : log (Fintype.card Unit : ℝ) = 0 := by simp
  rw [hl, zero_div, zero_add] at h
  exact h

/-! ### Two levels -/

/-- **The states of a tree with two levels.** One root, two states below it, none further. -/
abbrev TwoLevels : ℕ → Type
  | 0 => Unit
  | 1 => Bool
  | _ + 2 => Empty

/-- The states of each level of the tree with two levels form a finite set. -/
instance instFintypeTwoLevels : ∀ h, Fintype (TwoLevels h)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype Bool)
  | _ + 2 => inferInstanceAs (Fintype Empty)

/-- The states of each level of the tree with two levels have decidable equality. -/
instance instDecidableEqTwoLevels : ∀ h, DecidableEq (TwoLevels h)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | 1 => inferInstanceAs (DecidableEq Bool)
  | _ + 2 => inferInstanceAs (DecidableEq Empty)

/-- **The parents in the tree with two levels.** Both states of the level $1$ have the parent
(the root, the action false), so the action false leads to two states and the action true to
none. -/
def twoParent : ∀ h, TwoLevels (h + 1) → TwoLevels h × Bool
  | 0, _ => ((), false)
  | _ + 1, y => Empty.elim y

/-- **The uniform policy on the tree with two levels.** -/
noncomputable def halfPolicy : ∀ h, TwoLevels h → Bool → ℝ := fun _ _ _ => 1 / 2

/-- **The losses on the tree with two levels.** At the root $0$ for the action false and $1$ for
the action true; at the state true below it $0$ and $1$; at the state false $1$ and $1$. -/
noncomputable def twoLoss : ∀ h, TwoLevels h → Bool → ℝ
  | 0, _, a => if a then 1 else 0
  | 1, true, a => if a then 1 else 0
  | 1, false, _ => 1
  | _ + 2, _, _ => 0

-- The action false leads to both states below the root.
private theorem next_root_false : next twoParent 0 () false = univ := by
  ext y
  simp [next, twoParent]

-- The action true leads to no state.
private theorem next_root_true : next twoParent 0 () true = ∅ := by
  ext y
  simp [next, twoParent, Prod.ext_iff]

-- No state lies below the level `1`.
private theorem next_one_two (x : TwoLevels 1) (a : Bool) : next twoParent 1 x a = ∅ := by
  ext y
  exact Empty.elim y

-- `e^{-(log 2) ℓ}` for the loss `1`.
private theorem exp_log_two_one : exp (-(log 2 * 1)) = 1 / 2 := by
  rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

-- Sums and products over the levels of the tree with two levels.
private theorem sum_level_zero (f : TwoLevels 0 → ℝ) : ∑ x, f x = f () :=
  Fintype.sum_unique (ι := Unit) f

private theorem sum_level_one (f : TwoLevels 1 → ℝ) : ∑ x, f x = f true + f false :=
  Fintype.sum_bool f

private theorem prod_level_one (f : TwoLevels 1 → ℝ) : ∏ x, f x = f true * f false :=
  Fintype.prod_bool f

-- The largest of two values.
private theorem sup'_bool (f : Bool → ℝ) : univ.sup' univ_nonempty f = max (f true) (f false) :=
  le_antisymm (sup'_le _ _ fun b _ => by cases b <;> simp)
    (max_le (le_sup' f (mem_univ _)) (le_sup' f (mem_univ _)))

-- The normalizer below the level `H`.
private theorem normalizer_lt {X : ℕ → Type} [∀ h, Fintype (X h)] [∀ h, DecidableEq (X h)]
    (p : ∀ h, X (h + 1) → X h × Bool) {H h : ℕ} (hh : h < H) (η : ℝ) (σ ℓ : ∀ h, X h → Bool → ℝ)
    (x : X h) : normalizer p H η σ ℓ h x =
      ∑ a, σ h x a * exp (-(η * ℓ h x a)) * ∏ y ∈ next p h x a, normalizer p H η σ ℓ (h + 1) y := by
  simp only [normalizer]
  rw [show H - h = H - (h + 1) + 1 by omega]
  rfl

-- The normalizer from the level `H` on.
private theorem normalizer_ge {X : ℕ → Type} [∀ h, Fintype (X h)] [∀ h, DecidableEq (X h)]
    (p : ∀ h, X (h + 1) → X h × Bool) {H h : ℕ} (hh : H ≤ h) (η : ℝ) (σ ℓ : ∀ h, X h → Bool → ℝ)
    (x : X h) : normalizer p H η σ ℓ h x = 1 := by
  simp only [normalizer]
  rw [show H - h = 0 by omega]
  rfl

-- The largest total below the level `H`.
private theorem planMax_lt {X : ℕ → Type} [∀ h, Fintype (X h)] [∀ h, DecidableEq (X h)]
    (p : ∀ h, X (h + 1) → X h × Bool) {H h : ℕ} (hh : h < H) (c : ∀ h, X h → Bool → ℝ)
    (x : X h) : planMax p H c h x =
      univ.sup' univ_nonempty fun a => c h x a + ∑ y ∈ next p h x a, planMax p H c (h + 1) y := by
  simp only [planMax]
  rw [show H - h = H - (h + 1) + 1 by omega]
  rfl

-- The normalizers below the root.
private theorem normalizer_one_true :
    normalizer twoParent 2 (log 2) halfPolicy twoLoss 1 true = 3 / 4 := by
  rw [normalizer_lt twoParent (by norm_num), Fintype.sum_bool, next_one_two, next_one_two,
    prod_empty]
  simp only [halfPolicy, twoLoss, ite_true, Bool.false_eq_true, ite_false, exp_log_two_one]
  norm_num

private theorem normalizer_one_false :
    normalizer twoParent 2 (log 2) halfPolicy twoLoss 1 false = 1 / 2 := by
  rw [normalizer_lt twoParent (by norm_num), Fintype.sum_bool, next_one_two, next_one_two,
    prod_empty]
  simp only [halfPolicy, twoLoss, exp_log_two_one]
  norm_num

-- The normalizer at the root.
private theorem normalizer_root :
    normalizer twoParent 2 (log 2) halfPolicy twoLoss 0 () = 7 / 16 := by
  rw [normalizer_lt twoParent (by norm_num), Fintype.sum_bool, next_root_false, next_root_true,
    prod_empty, prod_level_one, normalizer_one_true, normalizer_one_false]
  simp only [halfPolicy, twoLoss, ite_true, Bool.false_eq_true, ite_false, exp_log_two_one]
  norm_num

/-- **The normalizers and the update in the tree with two levels.** With the uniform policy, the
losses $(0, 1)$ at the root, $(0, 1)$ and $(1, 1)$ at the two states below it and the rate
$\log 2$, the normalizers are $7/16$ at the root, $3/4$ and $1/2$ below it, and the update is
$(3/7, 4/7)$ at the root, $(2/3, 1/3)$ and $(1/2, 1/2)$ below it. -/
theorem two_levels_update :
    normalizer twoParent 2 (log 2) halfPolicy twoLoss 0 () = 7 / 16 ∧
    normalizer twoParent 2 (log 2) halfPolicy twoLoss 1 true = 3 / 4 ∧
    normalizer twoParent 2 (log 2) halfPolicy twoLoss 1 false = 1 / 2 ∧
    update twoParent 2 (log 2) halfPolicy twoLoss 0 () false = 3 / 7 ∧
    update twoParent 2 (log 2) halfPolicy twoLoss 0 () true = 4 / 7 ∧
    update twoParent 2 (log 2) halfPolicy twoLoss 1 true false = 2 / 3 ∧
    update twoParent 2 (log 2) halfPolicy twoLoss 1 true true = 1 / 3 ∧
    update twoParent 2 (log 2) halfPolicy twoLoss 1 false false = 1 / 2 ∧
    update twoParent 2 (log 2) halfPolicy twoLoss 1 false true = 1 / 2 := by
  refine ⟨normalizer_root, normalizer_one_true, normalizer_one_false, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [update]
    rw [next_root_false, prod_level_one, normalizer_one_true, normalizer_one_false,
      normalizer_root]
    simp only [halfPolicy, twoLoss, Bool.false_eq_true, ite_false]
    norm_num
  · simp only [update]
    rw [next_root_true, prod_empty, normalizer_root]
    simp only [halfPolicy, twoLoss, ite_true, exp_log_two_one]
    norm_num
  all_goals
    simp only [update]
    rw [next_one_two, prod_empty]
    first
      | rw [normalizer_one_true] | rw [normalizer_one_false]
    simp only [halfPolicy, twoLoss, ite_true, Bool.false_eq_true, ite_false, exp_log_two_one]
    norm_num

-- The probabilities of reaching the states below the root under the uniform policy.
private theorem reach_half (s : TwoLevels 1) : reach twoParent halfPolicy 1 s = 1 / 2 := by
  simp [reach, halfPolicy]

/-- **The expected loss, the largest total loss of a plan and the largest number of states that one
plan can reach in the tree with two levels.** With the uniform policy and the losses $(0, 1)$ at the
root, $(0, 1)$ and $(1, 1)$ below it, they are $5/4$, $2$ and $3$. -/
theorem two_levels_totals :
    planLoss twoParent 2 halfPolicy twoLoss = 5 / 4 ∧
    ∑ x, planMax twoParent 2 twoLoss 0 x = 2 ∧
    ∑ x, planMax twoParent 2 (fun _ _ _ => 1) 0 x = 3 := by
  have hm : ∀ (c : ∀ h, TwoLevels h → Bool → ℝ) (s : TwoLevels 1),
      planMax twoParent 2 c 1 s = max (c 1 s true) (c 1 s false) := by
    intro c s
    rw [planMax_lt twoParent (by norm_num)]
    simp only [next_one_two, sum_empty, add_zero]
    exact sup'_bool _
  refine ⟨?_, ?_, ?_⟩
  · simp only [planLoss, sum_range_succ, sum_range_zero, zero_add, reach_half, Fintype.sum_bool,
      show reach twoParent halfPolicy 0 () = 1 from rfl]
    simp only [halfPolicy, twoLoss, ite_true, Bool.false_eq_true, ite_false]
    norm_num
  · rw [sum_level_zero, planMax_lt twoParent (by norm_num), sup'_bool, next_root_false,
      next_root_true, sum_empty, sum_level_one, hm, hm]
    simp only [twoLoss, ite_true, Bool.false_eq_true, ite_false]
    norm_num
  · rw [sum_level_zero, planMax_lt twoParent (by norm_num), sup'_bool, next_root_false,
      next_root_true, sum_empty, sum_level_one, hm, hm]
    norm_num

-- The uniform policy is a positive policy.
private theorem halfPolicy_spec :
    IsPolicy 2 halfPolicy ∧ ∀ h < 2, ∀ x a, 0 < halfPolicy h x a :=
  ⟨fun _ _ _ => ⟨fun _ => by norm_num [halfPolicy], by
    rw [Fintype.sum_bool]; norm_num [halfPolicy]⟩, fun _ _ _ _ => by norm_num [halfPolicy]⟩

-- The losses of the tree with two levels are nonnegative.
private theorem twoLoss_nonneg : ∀ h < 2, ∀ x a, 0 ≤ twoLoss h x a := by
  intro h hh x a
  match h, hh with
  | 0, _ => cases a <;> simp [twoLoss]
  | 1, _ => cases x <;> cases a <;> simp [twoLoss]

/-- **The bound on the normalizer in the tree with two levels:
$\log(7/16) \le -\tfrac54 \log 2 + \tfrac12 (\log 2)^2$.** -/
theorem two_levels_normalizer_bound :
    log (7 / 16) ≤ -(log 2 * (5 / 4)) + (log 2) ^ 2 / 2 := by
  have h := sum_log_normalizer_le twoParent 2 (log 2) halfPolicy_spec.1 twoLoss_nonneg
  rw [sum_level_zero, normalizer_root, two_levels_totals.1, two_levels_totals.2.1] at h
  linarith

/-- **The policy that plays at the root the action leading to no state.** It plays the action
true at the root, with probability $1$, and the uniform law below it. -/
noncomputable def rootTrue : ∀ h, TwoLevels h → Bool → ℝ
  | 0, _, a => if a then 1 else 0
  | _ + 1, _, _ => 1 / 2

/-- **A policy that never reaches the states below the root is not a minimizer.** It reaches the
two states below the root with probability $0$, and its value of
$\log 2\, \langle \mu_\pi, \ell \rangle + D(\pi \,\|\, \sigma)$ differs from that of the update. -/
theorem never_below_not_minimizer :
    (∀ s, reach twoParent rootTrue 1 s = 0) ∧
    log 2 * planLoss twoParent 2 rootTrue twoLoss + treeKL twoParent 2 rootTrue halfPolicy ≠
      log 2 * planLoss twoParent 2 (update twoParent 2 (log 2) halfPolicy twoLoss) twoLoss +
        treeKL twoParent 2 (update twoParent 2 (log 2) halfPolicy twoLoss) halfPolicy := by
  have hπ : IsPolicy 2 rootTrue := by
    intro h hh x
    match h, hh with
    | 0, _ => exact ⟨fun a => by cases a <;> simp [rootTrue], by simp [rootTrue]⟩
    | 1, _ => exact ⟨fun _ => by norm_num [rootTrue], by rw [Fintype.sum_bool]; norm_num [rootTrue]⟩
  refine ⟨fun s => by simp [reach, twoParent, rootTrue], fun heq => ?_⟩
  have h := ((update_spec twoParent 2 (log 2) halfPolicy_spec.1 halfPolicy_spec.2 twoLoss).2.2.2.2
    rootTrue hπ).1 heq 0 (by norm_num) () true
  rw [two_levels_update.2.2.2.2.1] at h
  norm_num [rootTrue] at h

/-! ### No round -/

/-- **With no round, the bound on the regret reads $0 \le D(\pi \,\|\, \sigma_0) / \eta$.** -/
theorem no_round {η : ℝ} (hη : 0 < η) (ℓ : ℕ → ∀ h, TwoLevels h → Bool → ℝ) (M : ℝ)
    (π : ∀ h, TwoLevels h → Bool → ℝ) (hπ : IsPolicy 2 π) :
    0 ≤ treeKL twoParent 2 π halfPolicy / η := by
  have h := regret_le twoParent 2 hη halfPolicy_spec.1 halfPolicy_spec.2 (ℓ := ℓ) (T := 0) (M := M)
    (fun t ht => absurd ht (Nat.not_lt_zero t)) (fun t ht => absurd ht (Nat.not_lt_zero t)) hπ
  simpa using h

end MathlibExtTest.GameTheory.TreeMirrorDescent
