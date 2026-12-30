/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StableRoommatesWithTiesSatDecPolyManyOneRedStableRoommatesWithTies
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# STABLE ROOMMATES WITH TIES (weak stability, complete lists) belongs to NP

This module proves that STABLE ROOMMATES WITH TIES (weak stability, complete lists) belongs to
`Cslib.Complexity.NP` (`stableRoommatesWithTies_mem_NP`).

A certificate for an instance with `n` agents is a list of natural numbers, read as the partners
`μ 0, …, μ (n - 1)`; a missing entry reads as `0` and further entries are ignored. The verifier
checks that the instance is well formed (`n` rank rows of length `n`), that every agent `v < n` has
`μ v < n` and `μ (μ v) = v`, and that no two agents block `μ`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StableRoommatesWithTies

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

-- `v` is unmatched or strictly prefers `w` to its partner, where entry `u` of `z.2` is the partner
-- of `u`.
private def wants (z : StableRoommatesWithTiesInstance × List ℕ) (v w : ℕ) : Bool :=
  decide (z.2.getD v 0 = v) ||
    decide ((z.1.2.getD v []).getD w 0 < (z.1.2.getD v []).getD (z.2.getD v 0) 0)

-- The instance `z.1` is well formed, and the entries of `z.2` at its agents are the partners in a
-- matching blocked by no pair.
private def check (z : StableRoommatesWithTiesInstance × List ℕ) : Bool :=
  decide (z.1.2.length = z.1.1) && z.1.2.all (fun row => decide (row.length = z.1.1)) &&
    (List.range z.1.2.length).all fun v =>
      decide (z.2.getD v 0 < z.1.1) && decide (z.2.getD (z.2.getD v 0) 0 = v) &&
        (List.range z.1.2.length).all fun w =>
          decide (v = w) || decide (z.2.getD v 0 = w) || !(wants z v w && wants z w v)

private theorem polyRaw_check : PolyRaw check := by
  unfold check wants
  fun_prop

private theorem feasible_of_check {i : StableRoommatesWithTiesInstance} {M : List ℕ}
    (h : check (i, M) = true) : WellFormed i ∧ StableRoommatesWithTiesFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hn, hrow⟩, hall⟩ := h
  rw [hn] at hall
  refine ⟨⟨hn, hrow⟩, fun v => ⟨M.getD v 0, (hall v v.isLt).1.1⟩,
    fun v => Fin.ext (hall v v.isLt).1.2, fun v w hb => ?_⟩
  have hvw := (hall v v.isLt).2 w w.isLt
  simp only [Blocks, rank, ne_eq, Fin.ext_iff] at hb
  simp [wants, hb, -List.getD_eq_getElem?_getD] at hvw
  omega

private theorem exists_check {i : StableRoommatesWithTiesInstance} (hi : WellFormed i)
    (hf : StableRoommatesWithTiesFeasible i) : ∃ M : List ℕ, check (i, M) = true ∧
      (bitEncode M).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨μ, hinv, hstab⟩ := hf
  have hget (v : Fin i.1) : (List.ofFn fun u => (μ u).val).getD v 0 = μ v := by simp
  refine ⟨List.ofFn fun v => (μ v).val, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, hi.1]
    refine ⟨⟨trivial, hi.2⟩, fun v hv => ?_⟩
    lift v to Fin i.1 using hv
    refine ⟨⟨by simp only [hget, Fin.isLt], by simp only [hget, hinv v]⟩, fun w hw => ?_⟩
    lift w to Fin i.1 using hw
    have hb := hstab v w
    simp only [Blocks, rank, ne_eq, Fin.ext_iff] at hb
    simp only [wants, hget, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    tauto
  · refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun x hx => ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hx
      exact (PolyRaw.length_encode_nat_mono (μ v).isLt.le).trans (PolyRaw.length_encode_fst_le i)
    · rw [List.length_ofFn, ← hi.1]
      exact (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)

/-- **STABLE ROOMMATES WITH TIES (weak stability, complete lists) belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem stableRoommatesWithTies_mem_NP :
    stableRoommatesWithTiesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_list (polyCanonical_list cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_list dn)))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ StableRoommatesWithTiesFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => feasible_of_check)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + Polynomial.C 1))
    (fun i hi => by simpa using exists_check hi.1 hi.2)
  unfold stableRoommatesWithTiesDec
  cases bitDecode (α := StableRoommatesWithTiesInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.StableRoommatesWithTies
