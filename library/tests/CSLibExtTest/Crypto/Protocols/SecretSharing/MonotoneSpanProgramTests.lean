/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.SecretSharing.MonotoneSpanProgram
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
open Matrix

private abbrev K := ZMod 2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

-- The false party receives `r`; the true party receives `z + r`.
private def twoOfTwo : MonotoneSpanProgram K Bool 1 where
  rows _ := 1
  matrix p _ := ![if p then 1 else 0, 1]

-- The two rows swapped, equivalent by the seed change `r ↦ r + z`.
private def swapped : MonotoneSpanProgram K Bool 1 where
  rows _ := 1
  matrix p _ := ![if p then 0 else 1, 1]

-- Same individual share laws as twoOfTwo, but both parties see the same bit.
private def blind : MonotoneSpanProgram K Bool 1 where
  rows _ := 1
  matrix _ _ := ![0, 1]

-- Width one: no randomness. The false party sees nothing, the true party sees `[0, z]`.
private def noCoins : MonotoneSpanProgram K Bool 0 where
  rows p := if p then 2 else 0
  matrix _p i _ := if i.val = 0 then 0 else 1

-- Add one random coordinate with coefficient zero in every row.
private def noCoinsPadded : MonotoneSpanProgram K Bool 1 where
  rows := noCoins.rows
  matrix p i := ![noCoins.matrix p i 0, 0]

private abbrev both : Finset Bool := .univ

-- The true party's rows sum to `[1]`; adding the zero-row party leaves that sum unchanged.
example : ({true} : Finset Bool) ⊂ both ∧ noCoins.Accepts {true} ∧ noCoins.Accepts both := by
  refine ⟨by decide, ?_, ?_⟩
  · refine (noCoins.accepts_iff_exists_coefficients {true}).2 ⟨fun _ => 1, ?_⟩
    funext j
    fin_cases j
    decide
  · refine (noCoins.accepts_iff_exists_coefficients both).2 ⟨fun _ => 1, ?_⟩
    funext j
    fin_cases j
    decide

private theorem both_coefficients :
    ∑ i : Σ p : both, Fin (twoOfTwo.rows p), (1 : K) • twoOfTwo.matrix i.1 i.2 =
      Pi.single 0 1 := by
  funext j
  fin_cases j <;> decide

example : twoOfTwo.Accepts both :=
  (twoOfTwo.accepts_iff_exists_coefficients both).2 ⟨fun _ => 1, both_coefficients⟩

example : ¬ twoOfTwo.Accepts ∅ := by
  rw [twoOfTwo.accepts_iff_exists_coefficients]
  rintro ⟨c, hc⟩
  have h := congrFun hc 0
  simp at h

example : ¬ twoOfTwo.Accepts {false} := by
  rw [twoOfTwo.accepts_iff_exists_coefficients]
  rintro ⟨c, hc⟩
  have h := congrFun hc 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h
  have hz : ∀ i : Σ p : ({false} : Finset Bool), Fin (twoOfTwo.rows p),
      twoOfTwo.matrix i.1 i.2 0 = 0 := by
    intro i
    have hi := Finset.mem_singleton.mp i.1.property
    simp [twoOfTwo, hi]
  simp [hz] at h

example : ¬ twoOfTwo.Accepts {true} := by
  rw [twoOfTwo.accepts_iff_exists_coefficients]
  rintro ⟨c, hc⟩
  have h := congrArg (fun v : Fin 2 → K => (v 0, v 1)) hc
  simp [Finset.sum_apply, twoOfTwo] at h
  exact zero_ne_one (h.2.symm.trans h.1)

private theorem twoOfTwo_share (r : Fin 1 → K) (z : K) (p : Bool) :
    twoOfTwo.toScheme.share r z p = [if p then z + r 0 else r 0] := by
  rw [twoOfTwo.toScheme_share]
  cases p <;> simp [twoOfTwo, List.ofFn_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem swapped_share (r : Fin 1 → K) (z : K) (p : Bool) :
    swapped.toScheme.share r z p = [if p then r 0 else z + r 0] := by
  rw [swapped.toScheme_share]
  cases p <;> simp [swapped, List.ofFn_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem blind_share (r : Fin 1 → K) (z : K) (p : Bool) :
    blind.toScheme.share r z p = [r 0] := by
  rw [blind.toScheme_share]
  simp [blind, List.ofFn_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Hand calculation: for secret 1 the two coin values give (0, 1) and (1, 0).
example : (twoOfTwo.toScheme.share (fun _ => 0) 1 false,
    twoOfTwo.toScheme.share (fun _ => 0) 1 true) = ([0], [1]) := by
  simp [twoOfTwo_share]

example : (twoOfTwo.toScheme.share (fun _ => 1) 1 false,
    twoOfTwo.toScheme.share (fun _ => 1) 1 true) = ([1], [0]) := by
  simp [twoOfTwo_share, show (1 : K) + 1 = 0 by decide]

-- Adding the two shares gives the secret independently of the reconstruction theorem.
example (r : Fin 1 → K) (z : K) :
    (twoOfTwo.toScheme.share r z false).getD 0 0 +
      (twoOfTwo.toScheme.share r z true).getD 0 0 = z := by
  have hh : ∀ a b : K, a + (b + a) = b := by decide
  simpa [twoOfTwo_share] using hh (r 0) z

-- A client reconstructs using CSLib's public API and a row-span witness.
example (r : Fin 1 → K) (z : K) :
    twoOfTwo.toScheme.reconstruct both (twoOfTwo.toScheme.view both r z) = z :=
  twoOfTwo.toScheme.reconstruct_view_eq_secret r z
    ((twoOfTwo.toScheme_authorized_iff both).2
      ((twoOfTwo.accepts_iff_exists_coefficients both).2 ⟨fun _ => 1, both_coefficients⟩))

example (z : K) :
    (noCoins.toScheme.share Fin.elim0 z false, noCoins.toScheme.share Fin.elim0 z true) =
      ([], [0, z]) := by
  simp only [noCoins.toScheme_share]
  simp [noCoins, Matrix.mulVec, dotProduct]

-- There are two seeds, each with mass 1/2.
example (r : Fin 1 → K) : twoOfTwo.toScheme.gen r = (2 : ENNReal)⁻¹ := by
  rw [twoOfTwo.toScheme_gen, Cslib.Probability.PMF.uniformOfFintype_apply]
  simp [K, ZMod.card]

-- The true singleton sees a fair bit with either secret: changing the secret flips the seed.
example : twoOfTwo.toScheme.viewDist {true} 0 = twoOfTwo.toScheme.viewDist {true} 1 := by
  simp only [Scheme.viewDist, viewDistOf, twoOfTwo.toScheme_gen]
  let e : (Fin 1 → K) ≃ (Fin 1 → K) := Equiv.addRight (fun _ => 1)
  conv_rhs => rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext r p
  have hp : (p : Bool) = true := Finset.mem_singleton.mp p.property
  have flip : ∀ a : K, 1 + (a + 1) = a := by decide
  simp [twoOfTwo_share, e, flip, hp]

-- Reindex the two equiprobable coins. This checks the entire correlated share assignment.
example : twoOfTwo.ShareLawEquivalent swapped := by
  apply (twoOfTwo.shareLawEquivalent_iff swapped).2
  intro z
  simp only [Scheme.shareDist, twoOfTwo.toScheme_gen, swapped.toScheme_gen]
  let e : (Fin 1 → K) ≃ (Fin 1 → K) := Equiv.addRight (fun _ => z)
  conv_rhs => rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext r p
  have hz : ∀ a b : K, b + (a + b) = a := by decide
  cases p <;> simp [twoOfTwo_share, swapped_share, e, hz, add_comm z]

-- Both full assignments are deterministic, even when the padded program samples a coin.
example : noCoins.ShareLawEquivalent noCoinsPadded := by
  apply (noCoins.shareLawEquivalent_iff noCoinsPadded).2
  intro z
  let v : Bool → List K := fun p => if p then [0, z] else []
  have h₀ : (fun r => noCoins.toScheme.share r z) = Function.const _ v := by
    funext r p
    rw [noCoins.toScheme_share]
    cases p <;> simp [noCoins, Function.const, v, Matrix.mulVec, dotProduct]
  have h₁ : (fun r => noCoinsPadded.toScheme.share r z) = Function.const _ v := by
    funext r p
    rw [noCoinsPadded.toScheme_share]
    cases p <;> simp [noCoinsPadded, noCoins, Function.const, v, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  simp only [Scheme.shareDist, h₀, h₁, PMF.map_const]

-- At secret 1, (0, 1) has positive probability for twoOfTwo and zero for blind.
example : ¬ twoOfTwo.ShareLawEquivalent blind := by
  intro h
  have heq := (twoOfTwo.shareLawEquivalent_iff blind).1 h 1
  let v : Bool → List K := fun p => [if p then 1 else 0]
  have hmem : v ∈ (twoOfTwo.toScheme.shareDist 1).support := by
    rw [Scheme.shareDist, PMF.mem_support_map_iff]
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [twoOfTwo.toScheme_gen, Cslib.Probability.PMF.uniformOfFintype]
    · funext p
      cases p <;> simp [twoOfTwo_share, v]
  rw [heq, Scheme.shareDist, PMF.mem_support_map_iff] at hmem
  obtain ⟨r, _, hr⟩ := hmem
  have h₀ := congrFun hr false
  have h₁ := congrFun hr true
  simp [blind_share, v] at h₀ h₁
  exact zero_ne_one (h₀.symm.trans h₁)
