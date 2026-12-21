/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.ZMod.Basic
import MathlibExt.NumberTheory.ConsecutiveQuadraticPairs
import Mathlib.Tactic

/-!
# Consecutive quadratic residues and nonresidues

## References

* Keith Conrad, *Quadratic residue patterns modulo a prime*, §3, table on p. 5,
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QuadraticResiduePatterns.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset

/-- **Aladov's four counts of consecutive quadratic-character signs.**
For an odd prime $p$, let $N(a,b)$ count $x$ modulo $p$ with quadratic characters $a$ at $x$
and $b$ at $x+1$, where each sign is $+1$ or $-1$. Neither zero nor minus one contributes.
If $p=1\bmod4$, only $(+,+)$ has count $(p-5)/4$ and the rest have $(p-1)/4$.
If $p=3\bmod4$, only $(+,-)$ has count $(p+1)/4$ and the rest have $(p-3)/4$.

Source: Keith Conrad, *Quadratic residue patterns modulo a prime*, §3, table on p. 5,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QuadraticResiduePatterns.pdf>.
Conrad reports these four exact counts and attributes them to Aladov. Here they follow from
`ZMod.card_consecutive_quadratic_signs` at the four sign pairs. -/
public theorem aladov_adjacent_signs (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    let N (a b : ℤ) := (Finset.univ.filter fun x : ZMod p ↦ quadraticChar (ZMod p) x = a ∧
      quadraticChar (ZMod p) (x+1) = b).card
    let counts := (4*(N 1 1:ℤ),4*(N 1 (-1):ℤ),4*(N (-1) 1:ℤ),4*(N (-1) (-1):ℤ))
    counts = if p%4=1 then ((p:ℤ)-5,(p:ℤ)-1,(p:ℤ)-1,(p:ℤ)-1)
      else ((p:ℤ)-3,(p:ℤ)+1,(p:ℤ)-3,(p:ℤ)-3) := by
  intro N counts
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  have h2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hn := quadraticChar_neg_one (F := ZMod p) h2
  rw [ZMod.card] at hn
  have pp := ZMod.card_consecutive_quadratic_signs p hp2 1 1 (Or.inl rfl) (Or.inl rfl)
  have pm := ZMod.card_consecutive_quadratic_signs p hp2 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have mp := ZMod.card_consecutive_quadratic_signs p hp2 (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have mm := ZMod.card_consecutive_quadratic_signs p hp2 (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  dsimp only at pp pm mp mm
  dsimp only [counts,N]; rw [pp,pm,mp,mm,hn]; split_ifs with h
  · rw [ZMod.χ₄_nat_one_mod_four h]; ring_nf
  · have h3 : p%4=3 := by obtain ⟨j,hj⟩ := hp; omega
    rw [ZMod.χ₄_nat_three_mod_four h3]; ring_nf

end MathlibExt.NumberTheory
