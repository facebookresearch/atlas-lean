/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SimulationLemmaLp
public meta import CSLibExt.Algorithms.Lean.MDP.SimulationLemmaLp
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation

/-!
# Weighted `L_p` simulation lemma tests

* An executed fixture over `ℚ`: two states, two actions, `γ = 4/5`, and a second model that moves
  a quarter of every transition row from state `0` to state `1`. For three policies and two
  initial weightings the run checks both bounds at `p = 1` and `p = 2`, with `μ` uniform on the
  state-action pairs and `C` the largest ratio `d'/μ`. Here the model error is positive, and the
  run checks that the first bound is an equality at `p = 1`, so its constant cannot be lowered. It
  throws otherwise.
* Closed checks over `ℝ`: with discount `0` the two values agree at every state, and with `C = 1`
  and `μ = d'` the second bound is an instance of the theorem.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset

private abbrev St := Fin 2
private abbrev Ac := Fin 2

private meta def rewardQ : St → Ac → ℚ := ![![1, 3/4], ![0, 1/4]]

private meta def probQ : St → Ac → St → ℚ :=
  ![![![3/4, 1/4], ![1/2, 1/2]], ![![3/4, 1/4], ![1/4, 3/4]]]

private meta def probQ' : St → Ac → St → ℚ :=
  ![![![1/2, 1/2], ![1/4, 3/4]], ![![1/2, 1/2], ![0, 1]]]

private meta def γm : ℚ := 4 / 5
private meta def sts : List St := List.finRange 2
private meta def acs : List Ac := List.finRange 2
private meta def sumS (f : St → ℚ) : ℚ := sts.foldl (fun x s => x + f s) 0
private meta def sumA (f : Ac → ℚ) : ℚ := acs.foldl (fun x a => x + f a) 0

/-- Solve the two-by-two system `(I - γ K) x = b` by Cramer's rule. -/
private meta def solve2 (K : St → St → ℚ) (b : St → ℚ) : St → ℚ :=
  let a00 := 1 - γm * K 0 0
  let a01 := -γm * K 0 1
  let a10 := -γm * K 1 0
  let a11 := 1 - γm * K 1 1
  let det := a00 * a11 - a01 * a10
  ![(b 0 * a11 - a01 * b 1) / det, (a00 * b 1 - b 0 * a10) / det]

private meta def kernel (P : St → Ac → St → ℚ) (σ : St → Ac → ℚ) (s s' : St) : ℚ :=
  sumA fun a => σ s a * P s a s'

private meta def value (P : St → Ac → St → ℚ) (σ : St → Ac → ℚ) : St → ℚ :=
  solve2 (kernel P σ) fun s => sumA fun a => σ s a * rewardQ s a

/-- The discounted state occupancy from the weighting `ρ`: `(1 - γ) ρ (I - γ K)⁻¹`. -/
private meta def occupancyQ (P : St → Ac → St → ℚ) (σ : St → Ac → ℚ) (ρ : St → ℚ) : St → ℚ :=
  fun s => (1 - γm) * solve2 (fun x y => kernel P σ y x) ρ s

private meta def dirac (π : St → Ac) : St → Ac → ℚ := fun s a => if a = π s then 1 else 0

private meta def policies : List (St → Ac → ℚ) :=
  [dirac ![0, 0], dirac ![1, 1], ![![1/2, 1/2], ![1/3, 2/3]]]

private meta def weightings : List (St → ℚ) := [![1/3, 2/3], ![1, 0]]

#eval do
  let μ : St → Ac → ℚ := fun _ _ => 1 / 4
  let mut checks := 0
  for σ in policies do
    let V := value probQ σ
    let V' := value probQ' σ
    let e : St → Ac → ℚ := fun s a => sumS fun s' => (probQ s a s' - probQ' s a s') * V s'
    for ρ in weightings do
      let dS := occupancyQ probQ' σ ρ
      let d : St → Ac → ℚ := fun s a => dS s * σ s a
      let C := sts.foldl (fun m s => acs.foldl (fun m a => max m (d s a / μ s a)) m) 0
      for p in [1, 2] do
        let lhs := sumS fun s => ρ s * |V s - V' s| ^ p
        let k := (γm / (1 - γm)) ^ p
        let occ := k * sumS fun s => sumA fun a => d s a * |e s a| ^ p
        let conc := C * k * sumS fun s => sumA fun a => μ s a * |e s a| ^ p
        unless lhs ≤ occ do throw (IO.userError "occupancy bound fails")
        unless occ ≤ conc do throw (IO.userError "concentrability bound fails")
        if p == 1 then
          unless sts.all (fun s => acs.all fun a => 0 < e s a) do
            throw (IO.userError "the fixture's model error is not positive")
          unless lhs == occ do throw (IO.userError "no equality at p = 1")
        checks := checks + 1
  IO.println s!"weighted simulation lemma: {checks} exact checks passed"

/-! Closed checks over `ℝ` -/

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M M' : MDP S A ℝ}

/-- With discount `0`, models with the same rewards give every policy the same value. -/
example (hM : M.Stochastic) (hM' : M'.Stochastic) (hr : M.reward = M'.reward)
    (π : StochasticPolicy S A) (s : S) :
    stochValue M 0 hM le_rfl zero_lt_one π s = stochValue M' 0 hM' le_rfl zero_lt_one π s := by
  have h := sum_mul_abs_stochValue_sub_rpow_le hM hM' le_rfl zero_lt_one hr π
    (ρ := Pi.single s 1) (p := 1) (fun t => by by_cases ht : t = s <;> simp [ht]) le_rfl
  have h0 : |stochValue M 0 hM le_rfl zero_lt_one π s -
      stochValue M' 0 hM' le_rfl zero_lt_one π s| ≤ 0 := by
    simpa [Pi.single_apply] using h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- With `C = 1` and `μ` the occupancy weights, the concentrability bound applies. -/
example (hM : M.Stochastic) (hM' : M'.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : M.reward = M'.reward) (π : StochasticPolicy S A) {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) :
    ∑ s₀, ρ s₀ * |stochValue M γ hM hγ0 hγ1 π s₀ - stochValue M' γ hM' hγ0 hγ1 π s₀| ^ (2 : ℝ) ≤
      1 * (γ / (1 - γ)) ^ (2 : ℝ) * ∑ s, ∑ a,
        ((∑ s₀, ρ s₀ * occupancy hM' hγ0 hγ1 π s₀ s) * π.prob s a) *
          |∑ s', (M.prob s a s' - M'.prob s a s') * stochValue M γ hM hγ0 hγ1 π s'| ^ (2 : ℝ) :=
  sum_mul_abs_stochValue_sub_rpow_le_of_le_mul hM hM' hγ0 hγ1 hr π hρ (by norm_num)
    (fun _ _ => (one_mul _).ge)

#print axioms sum_mul_abs_stochValue_sub_rpow_le
#print axioms sum_mul_abs_stochValue_sub_rpow_le_of_le_mul

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
