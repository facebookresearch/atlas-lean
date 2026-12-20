/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Regret

/-!
# Causal prediction with expert advice

At round `t` a full-information policy receives the `t` earlier loss vectors, not the loss vector
of round `t`. The loss of each expert lies in the unit interval. With a fixed sequence of losses,
only the choice of the expert is randomized. No regret bound is assumed.

Reference: A. Blum and Y. Mansour, “Learning, Regret Minimization, and Equilibria”, in
*Algorithmic Game Theory* (2007), Chapter 4.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineExperts

open Convexity MathlibExt.GameTheory.Regret

/-- Full-information policy: on a finite nonempty expert set `X`, a policy maps the `t` previous
loss vectors, each in `[0,1]^X`, to a probability distribution on `X` for round `t`. -/
abbrev Policy (X : Type*) [Fintype X] [Nonempty X] :=
  (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → StdSimplex ℝ X

/-- The policy determined by a deterministic decision rule puts all weight on its chosen expert. -/
noncomputable def ofDeterministic {X : Type*} [Fintype X] [Nonempty X]
    (choose : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X) : Policy X :=
  fun t hist => StdSimplex.single (choose t hist)

/-- The decision in round `t` reads the strict prefix of the loss sequence, including the empty
prefix in the first round. -/
def decision {X : Type*} [Fintype X] [Nonempty X] (H : Policy X)
    (loss : ℕ → X → Set.Icc (0 : ℝ) 1) (t : ℕ) : StdSimplex ℝ X :=
  H t (fun s => loss s.val)

/-- Agreeing on earlier loss vectors forces the same decision, even if losses differ from the
current round onward. -/
theorem decision_congr {X : Type*} [Fintype X] [Nonempty X] (H : Policy X)
    {loss loss' : ℕ → X → Set.Icc (0 : ℝ) 1} {t : ℕ} (h : ∀ s < t, loss s = loss' s) :
    decision H loss t = decision H loss' t :=
  congrArg (H t) (funext fun s => h s.val s.isLt)

/-- Minimum cumulative loss of a single fixed expert, not the sum of the per-round minima. -/
noncomputable def bestLoss {X : Type*} [Fintype X] [Nonempty X]
    (loss : ℕ → X → Set.Icc (0 : ℝ) 1) (t : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (cumulativeLoss (fun (s : Fin t) i => (loss s.val i : ℝ)))

/-- All experts tied for the smallest cumulative loss strictly before round `t`. -/
def leaders {X : Type*} [Fintype X] [Nonempty X]
    (loss : ℕ → X → Set.Icc (0 : ℝ) 1) (t : ℕ) : Set X :=
  {i | cumulativeLoss (fun (s : Fin t) a => (loss s.val a : ℝ)) i = bestLoss loss t}

/-- For a finite nonempty set of experts, at least one fixed expert attains the least cumulative
loss, including at horizon zero. -/
theorem leaders_nonempty {X : Type*} [Fintype X] [Nonempty X]
    (loss : ℕ → X → Set.Icc (0 : ℝ) 1) (t : ℕ) : (leaders loss t).Nonempty := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (cumulativeLoss (fun (s : Fin t) i => (loss s.val i : ℝ)))
  exact ⟨a, ha.symm⟩

/-- External regret of the induced play uses the game-theory comparator: the sum of the policy's
expected round losses minus the cumulative loss of the best single expert. -/
theorem externalRegret_decisions {X : Type*} [Fintype X] [Nonempty X] (H : Policy X)
    (loss : ℕ → X → Set.Icc (0 : ℝ) 1) (T : ℕ) :
    externalRegret (fun (t : Fin T) i => (decision H loss t.val).weights i)
      (fun t i => (loss t.val i : ℝ)) =
        (∑ t : Fin T, ∑ i : X, (decision H loss t.val).weights i * (loss t.val i : ℝ)) -
          bestLoss loss T := rfl

end Cslib.MachineLearning.OnlineExperts
