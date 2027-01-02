/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimultaneousIncongruencesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SIMULTANEOUS INCONGRUENCES belongs to NP

This module proves `simultaneousIncongruences_mem_NP` in
`MetaMathlibExt.Complexity.NPComplete.SimultaneousIncongruences`: SIMULTANEOUS INCONGRUENCES
belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimultaneousIncongruences

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

-- Source: derived here. A certificate is a natural number `x`. An integer that avoids every
-- `aᵢ` modulo `bᵢ` still does so after reduction modulo the product of the `bᵢ`, so a yes-instance
-- has a witness below that product, whose binary length is at most the total binary length of
-- the `bᵢ`. For natural numbers, `x ≢ a (mod b)` is `x % b ≠ a % b`.

-- The check on a decoded instance and certificate: every pair `(a, b)` has `0 < a ≤ b`, and
-- `x % b ≠ a % b`.
private def accepts (q : SimultaneousIncongruencesInstance × ℕ) : Bool :=
  q.1.all fun p => decide (0 < p.1) && decide (p.1 ≤ p.2) && !decide (q.2 % p.2 = p.1 % p.2)

-- An instance and a certificate that pass the check form a well-formed yes-instance.
private theorem sound {i : SimultaneousIncongruencesInstance} {x : ℕ}
    (h : accepts (i, x) = true) : WellFormed i ∧ SimultaneousIncongruencesFeasible i := by
  simp only [accepts, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  exact ⟨fun p hp => (h p hp).1, x, fun p hp hx => (h p hp).2 (Int.natCast_modEq_iff.mp hx)⟩

-- The product of the moduli.
private def modProd (i : SimultaneousIncongruencesInstance) : ℕ :=
  (i.map Prod.snd).prod

-- A witness of a well-formed instance, reduced modulo the product of the moduli, is a certificate
-- below that product that passes the check.
private theorem complete {i : SimultaneousIncongruencesInstance} (hw : WellFormed i) {z : ℤ}
    (hz : ∀ p ∈ i, ¬ z ≡ (p.1 : ℤ) [ZMOD (p.2 : ℤ)]) :
    (z % (modProd i : ℤ)).toNat < modProd i ∧
      accepts (i, (z % (modProd i : ℤ)).toNat) = true := by
  have hP : 0 < modProd i := List.prod_pos fun b hb => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    exact (hw p hp).1.trans_le (hw p hp).2
  have hP' : (0 : ℤ) < modProd i := by exact_mod_cast hP
  have hcast : ((z % (modProd i : ℤ)).toNat : ℤ) = z % (modProd i : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z hP'.ne')
  refine ⟨?_, ?_⟩
  · rw [← Nat.cast_lt (α := ℤ), hcast]
    exact Int.emod_lt_of_pos z hP'
  · simp only [accepts, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    intro p hp
    refine ⟨hw p hp, fun h => hz p hp ?_⟩
    have hdvd : (p.2 : ℤ) ∣ (modProd i : ℤ) :=
      Int.natCast_dvd_natCast.2 (List.dvd_prod (List.mem_map_of_mem hp))
    have h' := Int.natCast_modEq_iff.mpr h
    rw [hcast] at h'
    exact (Int.emod_emod_of_dvd z hdvd).symm.trans h'

-- A product of natural numbers is at most two to the power of the total binary length of its
-- factors.
private theorem prod_le_two_pow : ∀ l : List ℕ, l.prod ≤ 2 ^ (l.map Nat.size).sum
  | [] => le_rfl
  | b :: l => by
    rw [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self b).le (prod_le_two_pow l)

-- A certificate below the product of the moduli has at most as many bits as the instance.
private theorem length_certificate_le {x : List Bool} {i : SimultaneousIncongruencesInstance}
    (hx : bitDecode x = some i) {n : ℕ} (hn : n < modProd i) :
    (bitEncode n).length ≤ x.length := by
  have hsum : ((i.map Prod.snd).map Nat.size).sum ≤ x.length := by
    rw [List.map_map]
    refine FrameLoop.sum_le_of_decode (fun p : ℕ × ℕ => p.2.size) (fun q p hq => ?_) hx
    obtain ⟨a, b⟩ := p
    obtain ⟨u, r, rfl, -, hr⟩ := decoded_pair_parts hq
    have hb : decodeNat r = b := Option.some.inj hr
    subst hb
    have := MinimumEquivalentDigraph.size_decodeNat_le r
    simp only [List.length_append, length_delimit]
    omega
  rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
  exact hn.trans_le ((prod_le_two_pow (i.map Prod.snd)).trans
    (Nat.pow_le_pow_right Nat.zero_lt_two hsum))

-- The check is polynomial-time: the remainders are binary arithmetic, and the conjunction over
-- the pairs is the public `PolyRaw.all_comp`.
private theorem polyRaw_accepts : PolyRaw accepts := by
  have hp := PolyRaw.snd (α := SimultaneousIncongruencesInstance × ℕ) (β := ℕ × ℕ)
  have ha := PolyRaw.comp hp PolyRaw.fst
  have hb := PolyRaw.comp hp PolyRaw.snd
  have hx := PolyRaw.comp (PolyRaw.fst (α := SimultaneousIncongruencesInstance × ℕ)
    (β := ℕ × ℕ)) PolyRaw.snd
  have hxb := PolyRaw.comp (PolyRaw.pair hx hb) BinaryNatArith.natMod_raw
  have hab := PolyRaw.comp (PolyRaw.pair ha hb) BinaryNatArith.natMod_raw
  exact PolyRaw.all_comp (l := fun q : SimultaneousIncongruencesInstance × ℕ => q.1)
    (p := fun q p => decide (0 < p.1) && decide (p.1 ≤ p.2) && !decide (q.2 % p.2 = p.1 % p.2))
    PolyRaw.fst
    (PolyRaw.boolOp (· && ·)
      (PolyRaw.boolOp (· && ·) (PolyRaw.decide_lt (PolyRaw.const 0) ha)
        (PolyRaw.comp (PolyRaw.pair ha hb) BinaryNatArith.natLe_raw))
      (PolyRaw.not_comp (PolyRaw.decide_eq hxb hab)))

-- The verifier reads the instance from `x` and the certificate from `w`.
private def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SimultaneousIncongruencesInstance × ℕ) (delimit q.1 ++ q.2)).elim false accepts

private theorem verifier_eq (x w : List Bool) :
    verifier (x, w) = (bitDecode (α := SimultaneousIncongruencesInstance) x).elim false
      fun i => accepts (i, decodeNat w) := by
  have hsplit := Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq
    (α := SimultaneousIncongruencesInstance) (β := ℕ) (delimit x ++ w)
  rw [undelimit_delimit, Option.bind_some] at hsplit
  simp only [verifier, hsplit]
  rcases bitDecode (α := SimultaneousIncongruencesInstance) x with _ | i <;> rfl

private theorem polyVerifier : IsPolyTime verifier := by
  have hjoin : PolyRaw fun q : List Bool × List Bool => delimit q.1 ++ q.2 :=
    PolyRaw.append (PolyRaw.comp PolyRaw.fst (PolyRaw.of_bits StreamScan.polyDelimit)) PolyRaw.snd
  have hrun : PolyRaw fun s : List Bool =>
      (bitDecode (α := SimultaneousIncongruencesInstance × ℕ) s).elim false accepts :=
    PolyRaw.of_bits (PolyRaw.decodeElim
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat)) polyCanonical_nat)
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
        FrameLoop.polyDecodable_nat)
      polyRaw_accepts false)
  exact (PolyRaw.comp hjoin hrun).isPolyTime

/-- **SIMULTANEOUS INCONGRUENCES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem simultaneousIncongruences_mem_NP :
    simultaneousIncongruencesDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verifier, polyVerifier, fun x => ?_⟩
  rw [Polynomial.eval_X]
  cases hx : bitDecode (α := SimultaneousIncongruencesInstance) x with
  | none => simp [simultaneousIncongruencesDec, hx, verifier_eq]
  | some i =>
    simp only [simultaneousIncongruencesDec, hx, verifier_eq, Option.elim_some, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, z, hz⟩
      obtain ⟨hlt, hacc⟩ := complete hw hz
      refine ⟨bitEncode (z % (modProd i : ℤ)).toNat, length_certificate_le hx hlt, ?_⟩
      rwa [BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
    · rintro ⟨w, -, hw⟩
      exact sound hw

end MetaMathlibExt.Complexity.NPComplete.SimultaneousIncongruences
