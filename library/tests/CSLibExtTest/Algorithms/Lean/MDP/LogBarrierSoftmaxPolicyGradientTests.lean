/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LogBarrierSoftmaxPolicyGradient
public meta import CSLibExt.Algorithms.Lean.MDP.LogBarrierSoftmaxPolicyGradient

/-!
# Near-stationary points of the log-barrier regularized softmax objective: tests

A floating-point check on the maintenance MDP of the softmax policy gradient tests (three states,
two actions, rewards rescaled to `[0, 1]`, `γ = 9/10`). Policies are evaluated by Gauss-Jordan
elimination. For three logit tables `θ`:

* in every coordinate `θ(s, a)`, the central difference quotient of the regularized objective
  `L_λ(θ) = V^{π_θ}(μ) + λ / (|S| |A|) ∑ s, ∑ a, log π_θ(a | s)`, with `h = 10⁻⁴`, is compared up to
  `10⁻⁶` with `g(s, a) + λ / (|S| |A|) (1 - |A| π_θ(a | s))`, where `g` is the closed form of the
  softmax policy gradient, for two weight vectors and `λ ∈ {1/2, 2}`;
* with `μ` uniform and `λ*` the least `λ ≥ 0` for which every partial derivative is at most
  `λ / (|S| |A|)`, the suboptimality `∑ s₀, ρ s₀ (V*(s₀) - V^{π_θ}(s₀))` is compared with the bound
  `C λ* / (1 - γ)` of item 2, for two weight vectors `ρ`. The optimal value is the best of the eight
  deterministic policies, and `C` is the largest ratio of the optimal policy's `ρ`-weighted
  occupancy to `μ`.

It throws otherwise. This is a numerical diagnostic: the theorem itself is proved over `ℝ`. Closed
checks derive the version of the theorem with the threshold `λ / (2 |S| |A|)` and show that the
hypothesis on the optimal policy can be met.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

private meta def nS : Nat := 3
private meta def nA : Nat := 2
private meta def γf : Float := 0.9

private meta def rewardF (s a : Nat) : Float :=
  let r : List (List Float) := [[3, 1], [2, 0], [-1, -4]]
  ((r.getD s []).getD a 0 + 4) / 7

private meta def probF (s a s' : Nat) : Float :=
  let p : List (List (List Float)) := [[[0.5, 0.5, 0], [1, 0, 0]],
    [[0, 0.5, 0.5], [0.75, 0.25, 0]], [[0, 0, 1], [0.5, 0.5, 0]]]
  ((p.getD s []).getD a []).getD s' 0

private meta def sumN (n : Nat) (f : Nat → Float) : Float :=
  (List.range n).foldl (fun x i => x + f i) 0

private meta def maxN (n : Nat) (f : Nat → Float) : Float :=
  (List.range n).foldl (fun x i => max x (f i)) (f 0)

/-- Solve `(I - γ K) x = b` by Gauss-Jordan elimination with partial pivoting. -/
private meta def solveF (K : Nat → Nat → Float) (b : Nat → Float) : Array Float := Id.run do
  let n := nS
  let mut m : Array (Array Float) := (List.range n).toArray.map fun i =>
    ((List.range n).toArray.map fun j => (if i = j then 1 else 0) - γf * K i j).push (b i)
  for c in [0:n] do
    let mut p := c
    for r in [c:n] do
      if ((m.getD r #[]).getD c 0).abs > ((m.getD p #[]).getD c 0).abs then p := r
    let tmp := m.getD c #[]
    m := (m.set! c (m.getD p #[])).set! p tmp
    let pivot := ((m.getD c #[]).getD c 0)
    m := m.set! c ((m.getD c #[]).map (· / pivot))
    for r in [0:n] do
      if r != c then
        let f := ((m.getD r #[]).getD c 0)
        m := m.set! r (((m.getD r #[]).zip (m.getD c #[])).map fun (x, y) => x - f * y)
  return (List.range n).toArray.map fun i => ((m.getD i #[]).getD n 0)

/-- A stochastic policy as a table of action probabilities. -/
private meta abbrev Pol := Nat → Nat → Float

private meta def softmaxF (θ : Array (Array Float)) : Pol := fun s a =>
  let row := θ.getD s #[]
  Float.exp (row.getD a 0) / sumN nA fun b => Float.exp (row.getD b 0)

private meta def detF (σ : List Nat) : Pol := fun s a => if σ.getD s 0 = a then 1 else 0

private meta def kernelF (π : Pol) (s s' : Nat) : Float := sumN nA fun a => π s a * probF s a s'

private meta def valueF (π : Pol) : Array Float :=
  solveF (kernelF π) (fun s => sumN nA fun a => π s a * rewardF s a)

/-- The `w`-weighted discounted occupancy `∑ s₀, w s₀ (1 - γ) (I - γ P^π)⁻¹ (s₀, s)`. -/
private meta def occupancyF (w : Array Float) (π : Pol) (s : Nat) : Float :=
  let col := solveF (kernelF π) (fun s' => if s' = s then 1 else 0)
  sumN nS fun s₀ => w.getD s₀ 0 * ((1 - γf) * col.getD s₀ 0)

private meta def advantageF (π : Pol) (s a : Nat) : Float :=
  let V := valueF π
  rewardF s a + γf * (sumN nS fun s' => probF s a s' * V.getD s' 0) - V.getD s 0

/-- The regularized objective `L_λ(θ)`. -/
private meta def objectiveF (μ : Array Float) (lam : Float) (θ : Array (Array Float)) : Float :=
  let π := softmaxF θ
  let V := valueF π
  (sumN nS fun s₀ => μ.getD s₀ 0 * V.getD s₀ 0) +
    lam / (nS.toFloat * nA.toFloat) * sumN nS fun s => sumN nA fun a => Float.log (π s a)

/-- The closed form `g(s, a) + λ / (|S| |A|) (1 - |A| π(a | s))` of the partial derivative. -/
private meta def derivF (μ : Array Float) (lam : Float) (θ : Array (Array Float)) (s a : Nat) :
    Float :=
  let π := softmaxF θ
  occupancyF μ π s * π s a * advantageF π s a / (1 - γf) +
    lam / (nS.toFloat * nA.toFloat) * (1 - nA.toFloat * π s a)

private meta def shiftF (θ : Array (Array Float)) (s a : Nat) (δ : Float) : Array (Array Float) :=
  θ.set! s ((θ.getD s #[]).set! a ((θ.getD s #[]).getD a 0 + δ))

private meta def detPolicies : List (List Nat) :=
  [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

#eval do
  let h : Float := 1e-4
  let mut checks := 0
  let thetas : List (Array (Array Float)) :=
    [#[#[0, 0], #[0, 0], #[0, 0]], #[#[0.3, -1.2], #[2, 0.5], #[-0.7, 1.1]],
      #[#[4, -3], #[-5, 2.5], #[3, 6]]]
  -- the partial derivatives of the regularized objective
  for θ in thetas do
    for μ in [#[1 / 3, 1 / 3, 1 / 3], #[0.5, 0.2, 0.3]] do
      for lam in [0.5, 2] do
        for s in List.range nS do
          for a in List.range nA do
            let fd := (objectiveF μ lam (shiftF θ s a h) -
              objectiveF μ lam (shiftF θ s a (-h))) / (2 * h)
            unless (fd - derivF μ lam θ s a).abs ≤ 1e-6 do
              throw (IO.userError s!"θ = {θ}, μ = {μ}, λ = {lam}, (s, a) = ({s}, {a}): \
                difference quotient {fd} but closed form {derivF μ lam θ s a}")
            checks := checks + 1
  -- the optimal value and an optimal deterministic policy
  let Vstar : Nat → Float := fun s => maxN detPolicies.length fun i =>
    (valueF (detF (detPolicies.getD i []))).getD s 0
  let σ := (detPolicies.toArray.qsort fun p q =>
    sumN nS (fun s => (valueF (detF p)).getD s 0) > sumN nS (fun s => (valueF (detF q)).getD s 0)
    ).getD 0 []
  for s in List.range nS do
    unless ((valueF (detF σ)).getD s 0 - Vstar s).abs ≤ 1e-9 do
      throw (IO.userError s!"the policy {σ} is not optimal at {s}")
  -- the suboptimality bound at the least admissible regularization
  let μ : Array Float := #[1 / 3, 1 / 3, 1 / 3]
  for θ in thetas do
    let π := softmaxF θ
    let lamStar := max 0 (maxN nS fun s => maxN nA fun a =>
      nS.toFloat * occupancyF μ π s * advantageF π s a / (1 - γf))
    for s in List.range nS do
      for a in List.range nA do
        unless derivF μ lamStar θ s a ≤ lamStar / (nS.toFloat * nA.toFloat) + 1e-9 do
          throw (IO.userError s!"θ = {θ}: the hypothesis fails at λ* = {lamStar}")
        unless occupancyF μ π s * advantageF π s a ≤ (1 - γf) * lamStar / nS.toFloat + 1e-9 do
          throw (IO.userError s!"θ = {θ}: item 1 fails at ({s}, {a})")
    for ρ in [#[1 / 3, 1 / 3, 1 / 3], #[0, 0, 1]] do
      let C := maxN nS fun s => occupancyF ρ (detF σ) s / μ.getD s 1
      let V := valueF π
      let gap := sumN nS fun s₀ => ρ.getD s₀ 0 * (Vstar s₀ - V.getD s₀ 0)
      unless gap ≤ C * lamStar / (1 - γf) + 1e-9 do
        throw (IO.userError s!"θ = {θ}, ρ = {ρ}: suboptimality {gap} above the bound \
          {C * lamStar / (1 - γf)}")
      checks := checks + 1
  IO.println s!"log-barrier softmax policy gradient: {checks} floating-point checks passed"

/-! Closed checks over `ℝ` -/

open StochasticPolicy

/-- The threshold `λ / (2 |S| |A|)` gives the same conclusions, since it is at most
`λ / (|S| |A|)` for `λ ≥ 0`. -/
example {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] [DecidableEq A]
    {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) {lam : ℝ} (hlam : 0 ≤ lam) (θ : S → A → ℝ) {D : S → A → ℝ}
    (hD : ∀ s a, HasDerivAt (fun x => logBarrierObjective hM hγ0 hγ1 μ lam
      (Function.update θ s (Function.update (θ s) a x))) (D s a) (θ s a))
    (hDle : ∀ s a, D s a ≤ lam / (2 * Fintype.card S * Fintype.card A)) (s : S) (a : A) :
    (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (softmax θ) s₀ s) *
      advantage hM hγ0 hγ1 (softmax θ) s a ≤ (1 - γ) * lam / Fintype.card S := by
  refine (logBarrierObjective_near_stationary hM hγ0 hγ1 hμ hlam θ hD fun s a => ?_).1 s a
  refine (hDle s a).trans (div_le_div_of_nonneg_left hlam ?_ ?_)
  · have : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨s⟩
    have : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    positivity
  · have : (0 : ℝ) ≤ Fintype.card S * Fintype.card A := by positivity
    linarith

/-- The hypothesis on the deterministic policy can be met: a greedy policy for the optimal value
is optimal. -/
example {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] [DecidableEq A]
    {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) {lam : ℝ} (hlam : 0 ≤ lam) (θ : S → A → ℝ) {D : S → A → ℝ}
    (hD : ∀ s a, HasDerivAt (fun x => logBarrierObjective hM hγ0 hγ1 μ lam
      (Function.update θ s (Function.update (θ s) a x))) (D s a) (θ s a))
    (hDle : ∀ s a, D s a ≤ lam / (Fintype.card S * Fintype.card A)) {ρ : S → ℝ}
    (hρ : ∀ s, 0 ≤ ρ s) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s, ∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1
      (ofDet (greedy M γ (optimalValue M γ hM hγ0 hγ1))) s₀ s ≤ C * μ s) :
    ∑ s₀, ρ s₀ * (optimalValue M γ hM hγ0 hγ1 s₀ - stochValue M γ hM hγ0 hγ1 (softmax θ) s₀) ≤
      C * lam / (1 - γ) :=
  (logBarrierObjective_near_stationary hM hγ0 hγ1 hμ hlam θ hD hDle).2 ρ hρ _
    (policyValue_greedy hM hγ0 hγ1) hC0 hC

#print axioms logBarrierObjective_near_stationary

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
