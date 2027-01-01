/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Precedence
import Mathlib.Algebra.BigOperators.Fin

/-!
# Serializing the guard and item chains

A schedule on a concatenation of chains amounts to one increasing sequence for
each chain. Equality of sums retains all data needed to count jobs and compute costs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

/-- A slot assignment respecting the mask realizes the sums `F` for all functions
of weight and slot, with jobs labeled in the order of `w`. -/
def Realizes (w : List ℕ) (bs : List Bool) (F : (ℕ → ℕ → ℕ) → ℕ) :=
  ∃ u, Follows bs u ∧ ∀ f, evaluate w u f = F f

variable {n P B W : ℕ} {w : List ℕ} {bs : List Bool} {F : (ℕ → ℕ → ℕ) → ℕ}

/-- For a valid mask, realization on natural indices is equivalent to realization
on the finite type of job labels with the encoded arcs. -/
theorem Valid.realizes_iff (h : Valid w bs) :
    Realizes w bs F ↔ ∃ u : Fin w.length → ℕ,
      (∀ i j, UnitFlowShopPrecedenceMakespan.Prec (arcsFrom 0 bs) i j → u i < u j) ∧
      ∀ f, (∑ j, f (w.get j) (u j)) = F f := by
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨fun i => u i.val, (h.follows_iff u).mp hu,
      fun f => (evaluate_fin w u f).symm.trans (he f)⟩
  · rintro ⟨u, hu, he⟩
    let v i := if h : i < w.length then u ⟨i, h⟩ else 0
    have hv (i : Fin w.length) : v i.val = u i := by simp [v]
    refine ⟨v, (h.follows_iff v).mpr ?_, fun f => ?_⟩
    · simpa only [hv] using hu
    · rw [evaluate_fin]
      simpa only [hv] using he f

/-- Split a realization at the first chain of `n` jobs with weight function `v`. -/
theorem realizes_prepend (v : ℕ → ℕ) :
    Realizes ((List.range n).map v ++ w) (mask n ++ bs) F ↔
      ∃ x G, Steps n x ∧ Realizes w bs G ∧
        ∀ f, F f = (∑ k ∈ range n, f (v k) (x k)) + G f := by
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨h₁, h₂⟩ := (follows_prepend bs n u).mp hu
    refine ⟨u, evaluate w (fun i => u (n + i)), h₁, ⟨_, h₂, fun _ => rfl⟩, fun f => ?_⟩
    rw [← he, evaluate_prepend]
  · rintro ⟨x, G, hx, ⟨u, hu, he⟩, hh⟩
    let y i := if i < n then x i else u (i - n)
    have hy : (fun i => y (n + i)) = u := by funext i; simp [y]
    refine ⟨y, (follows_prepend _ _ _).mpr ⟨?_, by rw [hy]; exact hu⟩, fun f => ?_⟩
    · intro i hi
      simpa [y, hi, show i < n by omega] using hx i hi
    · rw [evaluate_prepend, hy, he, hh]
      exact congrArg (· + G f) (sum_congr rfl fun k hk => by simp [y, mem_range.mp hk])

/-- Weights for an item of length `a` at baseline `W` with `P` cuts. -/
def itemBlock (P W a : ℕ) := (List.range a).map (itemWeight P W a)

/-- Weights for the guard followed by the items of lengths `as`. -/
def weights (P B W : ℕ) (as : List ℕ) :=
  (List.range (guardSize P B)).map (guardWeight P B W) ++ as.flatMap (itemBlock P W)

/-- Mask for the guard followed by the items of lengths `as`. -/
def bits (P B : ℕ) (as : List ℕ) := mask (guardSize P B) ++ as.flatMap mask

/-- The mask of the serialized chains is valid even for empty items. -/
theorem valid_bits (P B W : ℕ) (as : List ℕ) :
    Valid (weights P B W as) (bits P B as) := by
  apply Valid.prepend
  induction as with
  | nil => simp [Valid]
  | cons a as ih => exact ih.prepend a (itemWeight P W a)

/-- The serialized weight list contains one entry per guard and item position. -/
theorem length_weights (P B W : ℕ) (as : List ℕ) :
    (weights P B W as).length = guardSize P B + as.sum := by
  simp [weights, List.length_flatMap, itemBlock]

private theorem realizes_items (a : Fin n → ℕ) :
    Realizes ((List.ofFn a).flatMap (itemBlock P W)) ((List.ofFn a).flatMap mask) F ↔
      ∃ x : Fin n → ℕ → ℕ, (∀ j, Steps (a j) (x j)) ∧ ∀ f,
        F f = ∑ j, ∑ k ∈ range (a j), f (itemWeight P W (a j) k) (x j k) := by
  induction n generalizing F with
  | zero =>
    simp only [List.ofFn_zero, List.flatMap_nil, Realizes, Follows, List.getElem?_nil,
      reduceCtorEq, implies_true, evaluate, List.length_nil, range_zero,
      sum_empty, Finset.univ_eq_empty, IsEmpty.forall_iff, true_and]
    exact ⟨fun ⟨_, h⟩ => ⟨Fin.elim0, fun f => (h f).symm⟩,
      fun ⟨_, h⟩ => ⟨fun _ => 0, fun f => (h f).symm⟩⟩
  | succ n ih =>
    rw [List.ofFn_succ, List.flatMap_cons, List.flatMap_cons, itemBlock, realizes_prepend]
    constructor
    · rintro ⟨y, G, hy, hg, he⟩
      obtain ⟨x, hx, hh⟩ := (ih _).mp hg
      refine ⟨Fin.cases y x, ?_, fun f => ?_⟩
      · intro j
        cases j using Fin.cases
        · exact hy
        · exact hx _
      · rw [he, hh, Fin.sum_univ_succ]
        simp
    · rintro ⟨x, hx, he⟩
      let G (f : ℕ → ℕ → ℕ) := ∑ j : Fin n, ∑ k ∈ range (a j.succ),
        f (itemWeight P W (a j.succ) k) (x j.succ k)
      refine ⟨x 0, G, hx 0, (ih _).mpr ⟨fun j => x j.succ, fun j => hx _, fun _ => rfl⟩, ?_⟩
      intro f
      rw [he, Fin.sum_univ_succ]

/-- Finite item lengths and their guard realize precisely the sums of a collection
of ordered chain schedules. -/
theorem realizes_chains (a : Fin n → ℕ) :
    Realizes (weights P B W (List.ofFn a)) (bits P B (List.ofFn a)) F ↔
      ∃ g x, Steps (guardSize P B) g ∧ (∀ j, Steps (a j) (x j)) ∧
        ∀ f, F f = tally P B W a g x f := by
  rw [weights, bits, realizes_prepend]
  constructor
  · rintro ⟨g, G, hg, hi, he⟩
    obtain ⟨x, hx, hh⟩ := (realizes_items a).mp hi
    exact ⟨g, x, hg, hx, fun f => by rw [he, hh, tally]⟩
  · rintro ⟨g, x, hg, hx, he⟩
    exact ⟨g, fun f => ∑ j, ∑ k ∈ range (a j), f (itemWeight P W (a j) k) (x j k),
      hg, (realizes_items a).mpr ⟨x, hx, fun _ => rfl⟩, he⟩

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
