/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

/-! # The distribution of quadratic-residue triples modulo 1009 -/

namespace MetaMathlibExt
open Finset

local instance qrttm1Inst1 : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private abbrev K := ZMod 1009
private def signs : Fin 8 → ℤ × ℤ × ℤ :=
  ![(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
private def counts : Fin 8 → ℕ := ![128,122,122,122,130,130,130,122]
private def χ (a : ℕ) := legendreSym 1009 a
private def powSign (a : ℕ) : K := (a^504 % 1009 : ℕ)

private lemma code (a : ℕ) (e : ℤ) (E : e = 1 ∨ e = -1) : χ a=e ↔ powSign a=(e:K) := by
  have pow : ((χ a:ℤ):K)=powSign a := by
    rw [powSign,ZMod.natCast_mod,Nat.cast_pow]
    simpa only [χ,Int.cast_natCast] using legendreSym.eq_pow 1009 (a:ℤ)
  rw [← pow]; constructor
  · intro h; rw [h]
  · intro H
    by_cases z : ((a:ℤ):K)=0
    · have Z := (legendreSym.eq_zero_iff 1009 a).mpr z
      change χ a=0 at Z; rcases E with rfl|rfl <;> rw [Z] at H <;> norm_num at H
    · have T := legendreSym.eq_one_or_neg_one 1009 z
      change χ a=1 ∨ χ a= -1 at T
      rcases T with h|h <;> rcases E with rfl|rfl <;> first
        | exact h
        | rw [h] at H; norm_num only [Int.cast_one,Int.cast_neg] at H
          exact False.elim ((by decide : (1:K) ≠ -1) H)
        | rw [h] at H; norm_num only [Int.cast_one,Int.cast_neg] at H
          exact False.elim ((by decide : (-1:K) ≠ 1) H)

/-- **All eight quadratic-residue triple counts modulo 1009.**
Count starts $a$ by the Legendre signs of $a,a+1,a+2$, omitting zeros. Three positive
signs occur $128$ times; exactly two positive signs occur $122$ times for each placement;
exactly one positive sign occurs $130$ times for each placement; three negative signs
occur $122$ times.

Source: K. Conrad, [*Quadratic residue patterns modulo a prime*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QuadraticResiduePatterns.pdf),
Example 1.3, pp. 1–2, triple table. -/
public theorem quadratic_residue_triple_table_mod_1009 :
    letI : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
    let s : Fin 8 → ℤ × ℤ × ℤ :=
      ![(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
    ∀ j : Fin 8, ((range 1009).filter fun a : ℕ ↦ legendreSym 1009 a = (s j).1 ∧
      legendreSym 1009 (a + 1 : ℕ) = (s j).2.1 ∧ legendreSym 1009 (a + 2 : ℕ) = (s j).2.2).card =
        (![128,122,122,122,130,130,130,122] : Fin 8 → ℕ) j := by
  dsimp only; intro j; change ((range 1009).filter fun a ↦ χ a=(signs j).1 ∧ χ (a+1)=(signs j).2.1 ∧
    χ (a+2)=(signs j).2.2).card=counts j
  have E (j : Fin 8) : ((signs j).1=1 ∨ (signs j).1= -1) ∧
      ((signs j).2.1=1 ∨ (signs j).2.1= -1) ∧ ((signs j).2.2=1 ∨ (signs j).2.2= -1) := by
    revert j; decide +kernel
  simp_rw [code _ _ (E j).1,code _ _ (E j).2.1,code _ _ (E j).2.2]
  revert j; decide +kernel

end MetaMathlibExt
