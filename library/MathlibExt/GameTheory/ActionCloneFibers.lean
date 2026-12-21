/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteConditioning
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Mixed strategy fibers under replication of pure actions -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ActionCloneFibers

open Finset

/-- **Aggregate the mass of identical copies.** Given a map from a finite set of new actions
to a set of original actions with decidable equality, sum the real weights over each fiber.
Unrepresented actions receive zero. For nonnegative weights of mass one this is the induced
distribution on the original action labels.

The cited example discusses a normal form with a repeated row. Aggregation uses
`MathlibExt.Probability.FiniteConditioning.cellMass`.

Source: [Karlin and Peres, *Game Theory, Alive*
(Example 6.2.1, Fig. 6.5, p. 119)][karlin2016alive]. -/
abbrev aggregate {X I : Type*} [Fintype X] [DecidableEq I] (f : X → I) (p : X → ℝ) (i : I) :=
  MathlibExt.Probability.FiniteConditioning.cellMass p f i

private theorem expect {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (f : X → I) (p : X → ℝ) (u : I → ℝ) :
    (∑ i, aggregate f p i * u i) = ∑ x, p x * u (f x) := by
  unfold aggregate MathlibExt.Probability.FiniteConditioning.cellMass
  simp_rw [sum_filter, sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro x _
  simp [ite_mul]

private def mean {I J : Type*} [Fintype I] [Fintype J] (p : I → ℝ) (q : J → ℝ)
    (u : I → J → ℝ) := ∑ i, p i*∑ j, q j * u i j

/-- **Mixed best-response inequalities for a bimatrix game.** For real row and column weights
on finite action sets, compare each side's bilinear payoff with that of every pure deviation
against the same opponent. The predicate tests only these two families of inequalities. For
nonnegative weights of mass one on each side, they characterise a Nash equilibrium: finite
mixtures of pure deviations cannot exceed these pure bounds. The two payoff tables need not be
zero-sum.

The cited lemma gives the best-response support criterion. This equivalent pure-deviation
notation is used for comparing replicated games.

Source: [Karlin and Peres, *Game Theory, Alive* (Lemma 4.3.7, p. 84)][karlin2016alive]. -/
def BestReplies {I J : Type*} [Fintype I] [Fintype J] (p : I → ℝ) (q : J → ℝ)
    (a b : I → J → ℝ) : Prop :=
  (∀ i, (∑ j, q j * a i j) ≤ ∑ r, p r*∑ j, q j * a r j) ∧
  (∀ j, (∑ i, p i * b i j) ≤ ∑ r, p r*∑ k, q k * b r k)

/-- **All Nash profiles project from action copies.** Let both players' finite refined action
sets map onto their finite original action sets. Both players' payoffs at copied labels are the
old payoffs on the images. For any real weights on the refined actions, the best-response tests
hold if and only if they hold for the aggregated weights. For nonnegative weights of mass one,
any redistribution within fibers therefore preserves Nash play, including arbitrary splitting of
mass among tied copies.

The cited example notes that one repeated row leaves a particular normal form's equilibria
unchanged. The two-sided surjection equivalence for all fibers is proved here.

Source: [Karlin and Peres, *Game Theory, Alive*
(Example 6.2.1, Fig. 6.5, p. 119)][karlin2016alive]. -/
theorem project {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq I] [DecidableEq J] (f : X → I) (g : Y → J) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (p : X → ℝ) (q : Y → ℝ) (a b : I → J → ℝ) :
    BestReplies p q (fun x y => a (f x) (g y)) (fun x y => b (f x) (g y)) ↔
      BestReplies (aggregate f p) (aggregate g q) a b := by
  have val (u : I → J → ℝ) : mean (aggregate f p) (aggregate g q) u =
      mean p q (fun x y => u (f x) (g y)) := by
    unfold mean; rw [expect]; apply sum_congr rfl; intro i _; rw [expect]
  unfold BestReplies
  change ((∀ i, _ ≤ mean p q _) ∧ (∀ j, _ ≤ mean p q _)) ↔
    ((∀ i, _ ≤ mean (aggregate f p) (aggregate g q) a) ∧
      (∀ j, _ ≤ mean (aggregate f p) (aggregate g q) b))
  rw [val a, val b]; simp_rw [expect]
  constructor
  · rintro ⟨r, c⟩; exact ⟨fun i => by obtain ⟨x, rfl⟩ := hf i; exact r x,
      fun j => by obtain ⟨y, rfl⟩ := hg j; exact c y⟩
  · rintro ⟨r, c⟩; exact ⟨fun x => r (f x), fun y => c (g y)⟩

/-- **A probability-preserving lift for any selected representatives.** For a surjective
finite action map choose one representative of each original action. Every original mixed
strategy lifts to a normalized nonnegative strategy supported on these representatives,
whose aggregated weights are the original ones. Thus the projection theorem does not lose
any original Nash equilibrium. Fibers of actions with original probability zero stay empty
of positive mass in this lift.

The cited example illustrates a repeated row. The representative-based lifting and
normalization statements are proved here.

Source: [Karlin and Peres, *Game Theory, Alive* (Example 6.2.1, p. 119)][karlin2016alive]. -/
theorem lift {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] (f : X → I) (s : I → X)
    (right : ∀ i, f (s i) = i) (p : I → ℝ) (hn : ∀ i, 0 ≤ p i) (mass : (∑ i, p i) = 1) :
    ∃ q : X → ℝ, (∀ x, 0 ≤ q x) ∧ (∑ x, q x) = 1 ∧ aggregate f q=p ∧ ∀ x, x ≠ s (f x) → q x=0 := by
  classical
  let q := fun x => if x=s (f x) then p (f x) else 0
  have eq (i : I) : aggregate f q i=p i := by
    unfold aggregate MathlibExt.Probability.FiniteConditioning.cellMass
    rw [sum_filter]
    have one (x : X) : (if f x=i then q x else 0) = if x=s i then p i else 0 := by
      dsimp [q]; split_ifs <;> grind
    simp_rw [one]; simp
  refine ⟨q, fun x => by dsimp [q]; split_ifs <;> simp [hn], ?_, funext eq, ?_⟩
  · have h := expect f q (fun _ => 1); simpa [eq, mass] using h.symm
  · intro x ne; simp [q, ne]

end MathlibExt.GameTheory.ActionCloneFibers
