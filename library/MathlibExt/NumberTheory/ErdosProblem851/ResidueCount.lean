/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.QuotientRing
import MathlibExt.NumberTheory.PrimeCounting.CalzadoShiftedPrimes
import Mathlib.Tactic

/-! # Counts of simultaneous residue conditions on an interval -/

namespace MathlibExt.NumberTheory.Brun

open Finset

/-- **Remainder for simultaneous prime-modulus conditions.** For distinct primes in a finite set
$S$, choose an arbitrary residue set $A_p$ modulo each $p$. The count of $0\le n<N$ whose
residue lies in $A_p$ for every $p\in S$ differs from $N\prod_{p\in S}|A_p|/p$ by at most
$\prod_{p\in S}|A_p|$. -/
public theorem abs_card_simultaneous_sub_le (N : ℕ) (s : Finset ℕ) (A : (p : ℕ) → Finset (ZMod p))
    (hp : ∀ p ∈ s, p.Prime) :
    |(((range N).filter fun n : ℕ ↦ ∀ p ∈ s, (n : ZMod p) ∈ A p).card : ℝ) -
      N * ∏ p ∈ s, ((A p).card : ℝ) / p| ≤ ∏ p ∈ s, ((A p).card : ℝ) := by
  classical
  let d := ∏ p : s, (p : ℕ)
  let hd : NeZero d := ⟨(prod_pos (s := (univ : Finset s)) (f := fun p : s ↦ (p : ℕ))
    fun p _ ↦ (hp p p.property).pos).ne'⟩
  let e := ZMod.prodEquivPi (fun p : s ↦ (p : ℕ)) fun i j hij ↦
    (Nat.coprime_primes (hp i i.property) (hp j j.property)).mpr (fun h ↦ hij (Subtype.ext h))
  let R := (Fintype.piFinset fun p : s ↦ A p).map e.symm.toEquiv.toEmbedding
  have hm (n : ℕ) : (n : ZMod d) ∈ R ↔ ∀ p ∈ s, (n : ZMod p) ∈ A p := by
    change (n : ZMod d) ∈ (Fintype.piFinset _).map e.toEquiv.symm.toEmbedding ↔ _
    rw [mem_map_equiv]
    change e (n : ZMod d) ∈ Fintype.piFinset _ ↔ _
    rw [map_natCast, Fintype.mem_piFinset]
    exact Subtype.forall
  have hc : R.card = ∏ p ∈ s, (A p).card := by
    simp only [R, card_map, Fintype.card_piFinset]
    exact prod_coe_sort s (fun p ↦ (A p).card)
  have h := MetaMathlibExt.calzado_shifted_primes_sifted_multiple_le.class_error N R
  simp only [hm, hc, Nat.cast_prod, d, prod_coe_sort] at h
  rw [prod_div_distrib]
  convert h using 2; ring

end MathlibExt.NumberTheory.Brun
