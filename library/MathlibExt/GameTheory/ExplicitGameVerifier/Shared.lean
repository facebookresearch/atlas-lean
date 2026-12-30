/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExplicitGameVerifier.Specification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-! # Reusing opponent probabilities in explicit Nash verification

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2.
-/

@[expose] public section

open scoped BigOperators
open Convexity

namespace MathlibExt.GameTheory.ExplicitGame

/-- Enumerate profiles in lexicographic order with their product weights,
threading the weight of each prefix into the traversal of its children.
The empty suffix contributes one profile with the accumulated weight.

Derived here as the shared-prefix enumeration for the finite deviation test.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
def prefixMass : {n : ℕ} → (m : Fin n → ℕ) →
    ((i : Fin n) → Fin (m i) → ℚ) → ℚ → List (((i : Fin n) → Fin (m i)) × ℚ)
  | 0, m, _, p => [(fun i => Fin.elim0 (α := Fin (m i)) i, p)]
  | n + 1, m, w, p => (List.ofFn (fun a : Fin (m 0) => a)).flatMap fun a =>
      (prefixMass (n := n) (m ∘ Fin.succ) (fun i => w i.succ) (p * w 0 a)).map
        fun (s, q) => (Fin.cons a s, q)

private theorem sum_map_flatMap {X Y : Type*} (xs : List X) (g : X → List Y)
    (f : Y → ℚ) : ((xs.flatMap g).map f).sum =
      (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Summing the weighted leaves of the prefix traversal is exactly the
finite product-distribution sum, with any starting prefix weight.

Derived here by splitting the sum into its first action and remaining profile.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
theorem sum_prefixMass {n : ℕ} (m : Fin n → ℕ) (w : (i : Fin n) → Fin (m i) → ℚ)
    (p : ℚ) (f : ((i : Fin n) → Fin (m i)) → ℚ) :
    (((prefixMass m w p).map fun z => z.2 * f z.1).sum) =
      ∑ s, (p * ∏ i, w i (s i)) * f s := by
  induction n generalizing p with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [prefixMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact congrArg (fun s => p * f s) (funext fun i => i.elim0)
  | succ n ih =>
    rw [← (Fin.consEquiv fun i => Fin (m i)).sum_comp, Fintype.sum_prod_type]
    simp only [prefixMass, sum_map_flatMap, List.map_map, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Function.comp_apply]
    erw [ih (m ∘ Fin.succ) (fun i => w i.succ) (p * w 0 a) (fun s => f (Fin.cons a s))]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

/-- For one player, compute all pure-deviation payoffs using a single
opponent traversal. The same opponent weights score every candidate action.
There is no division by the player's current probability of an action.

Derived here for explicit rational tables, including actions of weight zero.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
def deviationRow : (G : ExplicitGame) →
    ((i : Fin G.numPlayers) → G.Strategy i → ℚ) → (i : Fin G.numPlayers) → G.Strategy i → ℚ
  | ⟨0, _, _, _⟩, _, i => i.elim0
  | ⟨_n + 1, m, _, u⟩, w, i =>
    let opponents := prefixMass (m ∘ i.succAbove) (fun j => w (i.succAbove j)) 1
    fun a => (opponents.map fun z => z.2 * u i (Fin.insertNth i a z.1)).sum

/-- Each entry of the shared row equals the pinned verifier's pure-deviation
payoff, even if the deviating strategy was outside the original support.

Derived here by splitting off the deviator's coordinate; the point mass
annihilates all other actions.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
theorem deviationRow_eq (G : ExplicitGame) (w : (i : Fin G.numPlayers) → G.Strategy i → ℚ)
    (i : Fin G.numPlayers) (a : G.Strategy i) :
    G.deviationRow w i a = G.rationalExpectedPayoff (G.unilateralWeight w i a) i := by
  rcases G with ⟨_ | n, m, hm, u⟩
  · exact i.elim0
  change (List.map _ (prefixMass (m ∘ i.succAbove) _ 1)).sum = _
  erw [sum_prefixMass (m ∘ i.succAbove) (fun j => w (i.succAbove j)) 1
    (fun s => u i (Fin.insertNth i a s))]
  unfold rationalExpectedPayoff
  rw [← (Fin.insertNthEquiv (fun j => Fin (m j)) i).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro s _
    simp only [Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ i, unilateralWeight,
      Function.update_self, Fin.insertNth_apply_same, ite_true, one_mul,
      Function.update_of_ne (i.succAbove_ne _), Fin.insertNth_apply_succAbove]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro s _
    simp only [Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ i, unilateralWeight,
      Function.update_self, Fin.insertNth_apply_same, ite_eq_right hb, zero_mul]
  · simp

/-- The current expected payoff is the weighted average of the shared
pure-deviation row, with the player's original action probabilities.

Derived here by the same decomposition of the payoff table by that player's action.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
theorem expected_eq_sum_deviationRow (G : ExplicitGame)
    (w : (i : Fin G.numPlayers) → G.Strategy i → ℚ) (i : Fin G.numPlayers) :
    G.rationalExpectedPayoff w i = ∑ a, w i a * G.deviationRow w i a := by
  rcases G with ⟨_ | n, m, hm, u⟩
  · exact i.elim0
  unfold rationalExpectedPayoff
  rw [← (Fin.insertNthEquiv (fun j => Fin (m j)) i).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  change _ = w i a * (List.map _ (prefixMass (m ∘ i.succAbove) _ 1)).sum
  erw [sum_prefixMass (m ∘ i.succAbove) (fun j => w (i.succAbove j)) 1
    (fun s => u i (Fin.insertNth i a s)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, one_mul, mul_assoc]

/-- Compute one shared row per player, then compare its entries with its
weighted average plus the requested nonnegative tolerance.

Derived here by caching the row before both the averaging and comparison passes.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
def checkShared (G : ExplicitGame) (w : (i : Fin G.numPlayers) → G.Strategy i → ℚ)
    (ε : ℚ) : Bool :=
  decide (0 ≤ ε) && (List.ofFn (fun i : Fin G.numPlayers => i)).all fun i =>
    let scores := Vector.ofFn (G.deviationRow w i)
    let budget := (List.ofFn (fun a => w i a * scores[a.val]'(a.isLt))).sum + ε
    (List.ofFn (fun a : G.Strategy i => a)).all fun a => decide (scores[a.val]'(a.isLt) ≤ budget)

/-- The cached verifier gives exactly the same answer as the pinned verifier
on rational probability profiles. Thus the existing exact, approximate,
and support characterizations apply without a separate game semantics.

Derived here using the two row identities.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2. -/
theorem checkShared_eq (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → StdSimplex ℚ (G.Strategy i)) (ε : ℚ) :
    G.checkShared (fun i => (σ i).weights) ε = G.isApproxNash σ ε := by
  apply Bool.eq_iff_iff.mpr
  rw [isApproxNash_eq_true_iff]
  simp only [checkShared, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_ofFn, exists_eq, forall_const, Vector.getElem_ofFn, List.sum_ofFn]
  let w (i : Fin G.numPlayers) (a : G.Strategy i) := (σ i).weights a
  change (0 ≤ ε ∧ ∀ i a, G.deviationRow w i a ≤ (∑ b, w i b * G.deviationRow w i b) + ε) ↔ _
  simp only [← expected_eq_sum_deviationRow]
  simp only [deviationRow_eq]
  rfl

/-- At tolerance zero the cached checker accepts exactly when each pure
strategy used with nonzero probability is a best response. Strategies
outside the support are still tested as possible deviations.

Derived here by composing the verifier with the pinned support theorem.

Source: Roughgarden, CS364A Lecture 20, <https://theory.stanford.edu/~tim/f13/l/l20.pdf>, §2.
-/
theorem checkShared_zero_iff_support (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → StdSimplex ℚ (G.Strategy i)) :
    G.checkShared (fun i => (σ i).weights) 0 = true ↔
      ∀ (i : Fin G.numPlayers) (a : G.Strategy i), (G.realizeProfile σ i).weights a ≠ 0 →
        ∀ b : G.Strategy i,
          MixedNashExistence.pureExpectedPayoff G.toStrategicGame.payoff (G.realizeProfile σ) i b ≤
            MixedNashExistence.pureExpectedPayoff G.toStrategicGame.payoff
              (G.realizeProfile σ) i a := by
  rw [checkShared_eq, isApproxNash_zero_iff_isMixedNash, MixedNashExistence.isMixedNash_iff_support]

end MathlibExt.GameTheory.ExplicitGame
