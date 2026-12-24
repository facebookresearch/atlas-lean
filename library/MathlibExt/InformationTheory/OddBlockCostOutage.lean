/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

namespace InformationTheory
open Finset

private def flip {n : ℕ} : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun z i := !(z i)
  invFun z i := !(z i)
  left_inv z := by ext; simp
  right_inv z := by ext; simp

private def good {n : ℕ} (k : ℕ) (z : Fin n → Bool) :=
  (univ.filter fun i => z i = true).card ≤ k

open Classical in
private lemma half (k : ℕ) :
    2 * (univ.filter (good (n := 2 * k + 1) k)).card = 2^(2 * k + 1) := by
  classical
  let A := univ.filter (good (n := 2 * k + 1) k)
  have toggle (z : Fin (2 * k + 1) → Bool) : good k (flip z) ↔ ¬good k z := by
    have co : (univ.filter fun i => flip z i = true) = (univ.filter fun i => z i = true)ᶜ := by
      ext i; cases h : z i <;> simp [flip,h]
    unfold good; rw [co, card_compl, Fintype.card_fin]
    have h := card_le_univ (univ.filter fun i => z i = true); rw [Fintype.card_fin] at h
    omega
  have image : A.map flip.toEmbedding = Aᶜ := by
    ext z; rw [mem_map_equiv]; simp only [A,mem_filter,mem_univ,true_and,mem_compl]
    exact toggle z
  have eq := congrArg card image
  simp only [card_map, card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at eq
  have bound := card_le_univ A
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
  change 2 * A.card = 2^(2 * k + 1)
  omega

/-- **Best joint success one half for a noiseless channel with fair cost bits
at odd block lengths.**
A channel reports its input without noise and appends an independent fair cost bit on each
use. A block of length `2k+1` fails the cost condition when more than `k` of its `2k+1`
cost bits are one; declare a failure either for a wrong message or for this. For any
injective encoder the greatest joint-success probability over decoders is exactly one
half, even when the decoder sees the cost bits. No encoder can exceed it. Counts below
use uniform messages and equiprobable cost words, without rounding any probabilities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.25, p. 467, asks for a counterexample at the smallest feasible
mean input-output cost. The noiseless-data example and the exact odd-block optimum are
constructed here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem odd_block_cost_outage {A M : Type*} [Fintype M] [DecidableEq M] [Nonempty M] (k : ℕ)
    (enc : M → Fin (2 * k + 1) → A) :
    let success := fun dec : (Fin (2 * k + 1) → A) → (Fin (2 * k + 1) → Bool) → M =>
      ∑ m : M, (univ.filter fun z : Fin (2 * k + 1) → Bool =>
        (univ.filter fun i => z i = true).card ≤ k ∧ dec (enc m) z = m).card
    (∀ dec, 2 * success dec ≤ Fintype.card M * 2^(2 * k + 1)) ∧
      (Function.Injective enc → ∃ dec, 2 * success dec = Fintype.card M * 2^(2 * k + 1)) := by
  classical
  intro success
  let Z := Fin (2 * k + 1) → Bool
  let S := univ.filter (good (n := 2 * k + 1) k)
  have hS : 2 * S.card = 2^(2 * k + 1) := half k
  have den : Fintype.card M * 2^(2 * k + 1) = 2 * ∑ _m : M, S.card := by
    rw [←hS]; simp [Nat.mul_left_comm]
  rw [den]; constructor
  · intro dec; apply Nat.mul_le_mul_left; apply sum_le_sum; intro m _
    apply card_le_card; intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩
  · intro hi
    let dec := fun (x : Fin (2 * k + 1) → A) (_ : Z) => Function.invFun enc x
    refine ⟨dec, congrArg (2 * ·) (sum_congr rfl (fun m _ => ?_))⟩
    have hit : dec (enc m) = fun _ => m := by funext z; exact Function.leftInverse_invFun hi m
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, hit, and_true, S, good]

end InformationTheory
