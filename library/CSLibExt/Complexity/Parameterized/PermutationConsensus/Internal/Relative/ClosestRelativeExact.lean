/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestRelativeDriverBound
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestRelativeSemantics
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestNamedSearch
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestTimeConditional

@[expose] public section

/-! # The raw-input swap and block-interchange assembly -/

namespace Cslib.Complexity.ClosestRelativeDriver

open Function _root_.Turing Computability MetaMathlibExt.TM2Program
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.ClosestAssembly Cslib.Complexity.PermutationConsensus
open Cslib.Complexity.PermutationConsensus.ClosestSearch

private lemma absent_family_tapes (rows : List Bool) (j : PermutationRelativeFamily.K) :
    PermutationRelativeFamily.boundary rows [] [] j = if j=.source then rows else [] := by
  cases j with
  | count s => cases s <;> rfl
  | rel s =>
    cases s with
    | wire t => cases t <;> rfl
    | count s => cases s <;> rfl
    | _ => rfl
  | _ => rfl

abbrev rowsTape {J : Type} : K J := .prep (.family .source)
abbrev thresholdTape {J : Type} : K J := .prep ClosestRelativePrep.threshold

private lemma initial_eq_named {J : Type} [DecidableEq J] (rs : List (List ℕ)) (d : ℕ) :
    (initial (J := J) (bitEncode rs) d (rs.headD []).length) =
      namedInput rowsTape thresholdTape .degree rs d := by
  funext j
  cases j with
  | prep q =>
    cases q with
    | family s =>
      simp [initial,ClosestRelativePrep.initial,absent_family_tapes,namedInput,rowsTape,
        thresholdTape]
    | clock q =>
      cases q with
      | order a => cases a with
        | word side => cases side <;> rfl
        | work side => cases side <;> rfl
        | temp => rfl
      | out => rfl
    | _ => rfl
  | _ => rfl

section Relative

variable {b : Bool} {J A : Type} [DecidableEq J] [DecidableEq A]

/- Plug the verified relative driver into the shared raw-input assembler. Only the exact
block metric bridge is needed in block mode; no distance hypothesis is used in swap mode. -/
noncomputable def namedSearch (P : SizeSolver b J A) (C e : ℕ)
    (hCost : ∀ c r k, P.cost c r k ≤
      C * (c + r + k + 1) ^ e * (k * k + 1) ^ k * (8 * r ^ 2 + 1) ^ k)
    (hMetric : ∀ n d, b = true → BlockPairMetricAt n d) :
    NamedSearch (selectedRelativeMove b) (K J) (Lab A) where
  rows := rowsTape
  threshold := thresholdTape
  degree := .degree
  output := .output
  rt := by intro h; cases h
  rn := by intro h; cases h
  tn := by intro h; cases h
  ro := by intro h; cases h
  threshold_ne_output := by intro h; cases h
  no := by intro h; cases h
  entry := .prep (.family .copy)
  exit := .done
  initial := false
  prog := prog P
  halt_exit := rfl
  q := Polynomial.C (coeff C e) * (Polynomial.X+1)^(power e)
  c := 64+power e
  runs := by
    intro rs d hWF
    cases rs with
    | nil => simp [wellFormed] at hWF
    | cons x xs =>
      obtain ⟨p,qs,hrows⟩ := exists_permWord_family x xs hWF
      obtain ⟨v,S,hr,hout⟩ := run_input_envelope P C e hCost p qs d
      have hbits : PermutationRelativeFamily.familyBits (p::qs) = bitEncode (x::xs) :=
        congrArg bitEncode hrows
      rw [hbits] at hr
      change RunLe (prog P) _ ⟨some (.prep (.family .copy)),false,
        initial (bitEncode (x::xs)) d ((x::xs).headD []).length⟩ ⟨some .done,v,S⟩ at hr
      rw [initial_eq_named] at hr
      have he := solveRelative_normalized b p qs d (hMetric x.length d)
      refine ⟨v,S,hr.mono ?_,?_⟩
      · simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
          Polynomial.eval_X,Polynomial.eval_one]
        have hs : (bitEncode (x::xs)).length+1 ≤ size (x::xs) d+1 := by unfold size; omega
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
      · rw [hout]
        exact congrArg (fun a => [a]) (he.trans (congrArg (fun ys =>
          accepts (.moves (selectedRelativeMove b)) .closest none (ys,d)) hrows))

end Relative

end Cslib.Complexity.ClosestRelativeDriver
