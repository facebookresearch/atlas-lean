/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Hedge
public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import MathlibExt.GameTheory.CorrelatedEquilibrium

/-!
# Hedge dynamics in a finite game

Each player `i` of a finite cost-minimization game runs Hedge on its nonempty action set
`Fin (n i)`, with a positive learning rate and costs in `[-M, M]`. At each round all players'
loss vectors are expectations against the same current product of mixed strategies. The
rounds are indexed from zero. No realized actions are sampled to compute the updates.

## References

* Tim Roughgarden, *CS364A: Algorithmic Game Theory, Lecture #17: No-Regret Dynamics*, Stanford
  University, Fall 2013, §3, p. 7 (simultaneous play and the opponents' product distribution).
* Sanjeev Arora, Elad Hazan and Satyen Kale, *The Multiplicative Weights Update Method: A
  Meta-Algorithm and Applications*, Theory of Computing 8 (2012), 121–164, §2 and §2.1,
  equation (2.6), p. 128 (exponential update).
* Yoav Freund and Robert E. Schapire, *A decision-theoretic generalization of on-line learning
  and an application to boosting*, Journal of Computer and System Sciences 55(1) (1997),
  119–139, §2, Figure 1 (Hedge with factor $\beta^{\ell}$, which is $e^{-\eta\ell}$ for
  $\beta=e^{-\eta}$).
-/

public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Hedge

open Convexity
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {M : ℝ}

private noncomputable def mixedOfWeights {m : ℕ} (hm : 0 < m)
    (w : {w : Fin m → ℝ // ∀ a, 0 < w a}) : StdSimplex ℝ (Fin m) :=
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  StdSimplex.normalize w.val (fun a => (w.property a).le)

/-- **Hedge (multiplicative-weights) dynamics in a finite game.** Fix finitely many players,
with `n i > 0` actions for each player `i`, costs `c i s ∈ [-M, M]` at every pure profile `s`,
and positive learning rates `η i`. In round `t`, the result for player `i` consists of the
positive weights $w_i^t$ and the mixed strategy $p_i^t$ on `Fin (n i)`. The weights start at
$w_i^0(a)=1$, and $p_i^t(a)=w_i^t(a)/\sum_b w_i^t(b)$; the denominator is strictly positive.
With $C_i(p^t;a)$ the expected cost of action $a$ against the other players' product mix in
round $t$, the next weight is $w_i^{t+1}(a)=w_i^t(a)\exp(-\eta_i C_i(p^t;a))$. Every update uses
the same old profile, so the coupled loss sequences are deterministic. Round zero is the
first round of play; if there are no players, each round is the empty profile.

This combines Roughgarden's Lecture #17, §3, p. 7 with the exponential Hedge update of Arora,
Hazan and Kale (2012), equation (2.6), using one round of `weights` per player. -/
noncomputable def gameDynamics (hn : ∀ i, 0 < n i)
    (c : ι → (∀ i, Fin (n i)) → Set.Icc (-M) M) (η : ι → Set.Ioi (0 : ℝ)) :
    ℕ → ∀ i, {w : Fin (n i) → ℝ // ∀ a, 0 < w a} × StdSimplex ℝ (Fin (n i))
  | 0, i =>
    let w : {w : Fin (n i) → ℝ // ∀ a, 0 < w a} := ⟨fun _ => 1, fun _ => one_pos⟩
    (w, mixedOfWeights (hn i) w)
  | t + 1, i =>
    let r := gameDynamics hn c η t
    let ℓ := pureCost (fun j s => (c j s).val) (fun j => (r j).2.weights) i
    let w : {w : Fin (n i) → ℝ // ∀ a, 0 < w a} :=
      ⟨weights (η i).val [ℓ] (r i).1.val, by
        simpa only [weights] using update_pos (η := (η i).val) (r i).1.property ℓ⟩
    (w, mixedOfWeights (hn i) w)

variable (hn : ∀ i, 0 < n i) (c : ι → (∀ i, Fin (n i)) → Set.Icc (-M) M)
  (η : ι → Set.Ioi (0 : ℝ))

/-- **Initial Hedge weight.** In a finite game with nonempty action sets, costs in `[-M, M]`
and positive learning rates, every pure action starts with weight one. -/
theorem gameDynamics_weight_zero (i : ι) (a : Fin (n i)) :
    (gameDynamics hn c η 0 i).1.val a = 1 := by
  rw [gameDynamics]

/-- **Probability in a Hedge round.** In a finite game with nonempty action sets, costs in
`[-M, M]` and positive learning rates, the probability of each action is its current weight
divided by that player's strictly positive sum of weights. -/
theorem gameDynamics_probability (t : ℕ) (i : ι) (a : Fin (n i)) :
    (gameDynamics hn c η t i).2.weights a =
      (gameDynamics hn c η t i).1.val a / ∑ b, (gameDynamics hn c η t i).1.val b := by
  have h (w : {w : Fin (n i) → ℝ // ∀ a, 0 < w a}) :
      (mixedOfWeights (hn i) w).weights a = w.val a / ∑ b, w.val b := by
    let : Nonempty (Fin (n i)) := ⟨⟨0, hn i⟩⟩
    have hsum := Finset.sum_pos (fun b _ => w.property b) ⟨a, Finset.mem_univ a⟩
    exact (StdSimplex.normalize_weights _ _ _).trans (StdSimplex.normalizeWeights_of_pos hsum a)
  cases t with
  | zero => simpa only [gameDynamics] using h ⟨fun _ => 1, fun _ => one_pos⟩
  | succ t => simp only [gameDynamics, h]

/-- **Hedge weight after one more round.** In a finite game with nonempty action sets, costs in
`[-M, M]` and positive learning rates, the round `t + 1` weight of a pure action is its round `t`
weight times the exponential of minus its player's rate times the action's expected cost
against the round `t` mix of the opponents. -/
theorem gameDynamics_weight_succ (t : ℕ) (i : ι) (a : Fin (n i)) :
    (gameDynamics hn c η (t + 1) i).1.val a = (gameDynamics hn c η t i).1.val a *
      Real.exp (-(η i).val *
        pureCost (fun j s => (c j s).val) (fun j => (gameDynamics hn c η t j).2.weights) i a) := by
  rw [gameDynamics]
  rfl

end Cslib.MachineLearning.Hedge
