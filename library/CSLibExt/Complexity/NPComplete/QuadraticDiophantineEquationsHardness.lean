/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticDiophantineEquationsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.QuadraticCongruencesHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to QUADRATIC DIOPHANTINE EQUATIONS

Compose the reduction to QUADRATIC CONGRUENCES with the following construction. For positive
`a`, `b` and `c`, take the least `C` congruent to `a` modulo `b` strictly above `(c - 1)²`.
Then a positive `x` with `x² ≡ a [MOD b]` satisfies `x < c` exactly when `x² + b * y = C`
for some positive `y`: subtracting even one copy of `b` brings `C` back down to at most
`(c - 1)²`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticDiophantineEquations

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_nat polyDecodable_prod)
open QuadraticCongruences (QuadraticCongruencesInstance QuadraticCongruencesFeasible
  quadraticCongruencesDec)

private def liftResidue (a b d : ℕ) : ℕ := d + (a + b - d % b) % b

private theorem liftResidue_spec (a b d : ℕ) (hb : 0 < b) :
    d ≤ liftResidue a b d ∧ liftResidue a b d < d + b ∧ liftResidue a b d ≡ a [MOD b] := by
  unfold liftResidue
  refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hb) _, ?_⟩
  have h : d % b ≤ a + b := (Nat.mod_lt d hb).le.trans (Nat.le_add_left _ _)
  calc
    _ ≡ d % b + (a + b - d % b) [MOD b] := (Nat.mod_modEq d b).symm.add (Nat.mod_modEq _ b)
    _ = a + b := Nat.add_sub_of_le h
    _ ≡ a [MOD b] := Nat.add_modEq_right

-- The second coefficient is unchanged, so a zero modulus already gives a malformed instance.
private def reduceInstance (i : QuadraticCongruencesInstance) :
    QuadraticDiophantineEquationsInstance :=
  if decide (0 < i.1) && decide (0 < i.2.2) then
    (1, i.2.1, liftResidue i.1 i.2.1 ((i.2.2 - 1) * (i.2.2 - 1) + 1))
  else (0, 0, 0)

private theorem reduceInstance_iff (i : QuadraticCongruencesInstance) :
    (QuadraticCongruences.WellFormed i ∧ QuadraticCongruencesFeasible i) ↔
      WellFormed (reduceInstance i) ∧ QuadraticDiophantineEquationsFeasible (reduceInstance i) := by
  obtain ⟨a, b, c⟩ := i
  by_cases ha : 0 < a
  case neg => simp [reduceInstance, ha, QuadraticCongruences.WellFormed, WellFormed]
  by_cases hc : 0 < c
  case neg => simp [reduceInstance, hc, QuadraticCongruences.WellFormed, WellFormed]
  by_cases hb : 0 < b
  case neg => simp [reduceInstance, ha, hb, hc, QuadraticCongruences.WellFormed, WellFormed]
  let d := (c - 1) * (c - 1) + 1
  obtain ⟨hlo, hhi, hr⟩ := liftResidue_spec a b d hb
  have hp : 0 < liftResidue a b d := lt_of_lt_of_le (Nat.succ_pos _) hlo
  simp only [reduceInstance, ha, hc, decide_true, Bool.and_self, ↓reduceIte,
    QuadraticCongruences.WellFormed, hb, WellFormed, QuadraticCongruencesFeasible,
    QuadraticDiophantineEquationsFeasible, Nat.zero_lt_one, true_and, one_mul]
  constructor
  · rintro ⟨x, hx, hxc, he⟩
    have hs : x ^ 2 < liftResidue a b d := by
      rw [pow_two]
      exact lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.mul_self_le_mul_self (by omega))) hlo
    obtain ⟨y, hy⟩ := (Nat.modEq_iff_exists_eq_add hs.le).mp (he.trans hr.symm)
    refine ⟨hp, x, y, hx, Nat.pos_of_ne_zero ?_, hy.symm⟩
    rintro rfl
    rw [mul_zero, add_zero] at hy
    exact hs.ne hy.symm
  · rintro ⟨-, x, y, hx, hy, he⟩
    change x ^ 2 + b * y = liftResidue a b d at he
    rw [← he] at hr hhi
    have hby := Nat.le_mul_of_pos_right b hy
    have hs : x ^ 2 ≤ (c - 1) * (c - 1) := by
      unfold d at hhi
      omega
    rw [pow_two, Nat.mul_self_le_mul_self_iff] at hs
    exact ⟨x, hx, by omega, Nat.add_modulus_mul_modEq_iff.mp hr⟩

private theorem polyRaw_reduceInstance : PolyRaw reduceInstance := by
  have a : PolyRaw (fun i : QuadraticCongruencesInstance => i.1) := PolyRaw.fst
  have b : PolyRaw (fun i : QuadraticCongruencesInstance => i.2.1) := PolyRaw.snd_fst
  have c : PolyRaw (fun i : QuadraticCongruencesInstance => i.2.2) := PolyRaw.snd_snd
  have u := c.natSub (PolyRaw.const 1)
  have d := (u.natMul u).natAdd (PolyRaw.const 1)
  have r := (d.pair b).comp BinaryNatArith.natMod_raw
  have s := (((a.natAdd b).natSub r).pair b).comp BinaryNatArith.natMod_raw
  have ha := ((PolyRaw.const 0).pair a).comp PolyRaw.natLt
  have hc := ((PolyRaw.const 0).pair c).comp PolyRaw.natLt
  exact PolyRaw.ite (PolyRaw.boolOp Bool.and ha hc)
    ((PolyRaw.const 1).pair (b.pair (d.natAdd s))) (PolyRaw.const (0, 0, 0))

/-- **SAT reduces to QUADRATIC DIOPHANTINE EQUATIONS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the positive-integer target: Garey and Johnson (1979), [AN8]; see also P. E. Dunne, COMP202
Assignment 1 (University of Liverpool, 1999–2000), problem 11. Manders and Adleman (1978; report
ERL-M615, §2, Theorem 1) treat natural-number solutions. -/
public theorem satDec_polyManyOneRed_quadraticDiophantineEquations :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quadraticDiophantineEquationsDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    QuadraticCongruences.satDec_polyManyOneRed_quadraticCongruences ?_
  refine ⟨fun x => bitEncode ((bitDecode x).elim (0, 0, 0) reduceInstance), ?_, fun x => ?_⟩
  · have hc := polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
    have hd := polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    exact MetaMathlibExt.ComplexityTheory.IsPolyTime.comp
      (PolyRaw.decodeElim hc hd polyRaw_reduceInstance (0, 0, 0)) polyEncode
  · cases hx : bitDecode (α := QuadraticCongruencesInstance) x with
    | none => simp [quadraticCongruencesDec, quadraticDiophantineEquationsDec, hx,
        bitDecode_bitEncode, WellFormed]
    | some i =>
      simp only [quadraticCongruencesDec, quadraticDiophantineEquationsDec, hx, Option.elim_some,
        bitDecode_bitEncode]
      exact decide_eq_decide.mpr (reduceInstance_iff i)

end MetaMathlibExt.Complexity.NPComplete.QuadraticDiophantineEquations
