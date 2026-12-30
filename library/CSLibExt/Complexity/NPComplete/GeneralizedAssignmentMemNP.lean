/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeneralizedAssignmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# GENERALIZED ASSIGNMENT belongs to NP

For a well-formed instance `(R, C, c, K)` with a feasible assignment, the assignment itself
is a certificate: one machine index per job. The verifier checks the matrix dimensions and the
indices, then sums the loads on each machine and the total cost directly. Both the number of
jobs and the number of machines are bounded by the length of the canonical instance encoding,
so the list of machine indices has at most quadratic encoded length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedAssignment

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- Check that `(R, C, c, K)` is well formed and that `a` assigns each job to one machine
with index below `c.length`, respecting every capacity in `c` and the total cost bound `K`. -/
private def check (i : GeneralizedAssignmentInstance) (a : List ℕ) : Bool :=
  let (R, C, c, K) := i
  let jobs := List.range R.length
  R.all (fun row => decide (row.length = c.length)) &&
    C.all (fun row => decide (row.length = c.length)) &&
    decide (R.length = C.length) && decide (a.length = R.length) &&
    jobs.all (fun j => decide (a.getD j 0 < c.length)) &&
    (List.range c.length).all (fun m =>
      decide ((jobs.map fun j => if a.getD j 0 = m then (R.getD j []).getD m 0 else 0).sum ≤
        c.getD m 0)) &&
    decide ((jobs.map fun j => (C.getD j []).getD (a.getD j 0) 0).sum ≤ K)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- **GENERALIZED ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem generalizedAssignment_mem_NP :
    generalizedAssignmentDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ GeneralizedAssignmentFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod (polyCanonical_list hc)
      (polyCanonical_prod (polyCanonical_list hc) (polyCanonical_prod hc polyCanonical_nat)))
    (polyDecodable_prod (polyDecodable_list hd)
      (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_prod hd polyDecodable_nat)))
    hc hd ?_ ?_ ?_ (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := GeneralizedAssignmentInstance) x <;>
      simp [generalizedAssignmentDec, hx]
  · unfold check
    fun_prop
  · intro i a h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      and_assoc] at h
    obtain ⟨hR, hC, hRC, ha⟩ := h
    exact ⟨⟨hR, hC, hRC⟩, a, ha⟩
  · rintro i ⟨⟨hR, hC, hRC⟩, a, hlen, hrange, hload, hcost⟩
    refine ⟨a, ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        and_assoc]
      exact ⟨hR, hC, hRC, hlen, hrange, hload, hcost⟩
    · have hjobs := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
      have hmachines := (PolyRaw.length_le_encode_list i.2.2.1).trans
        ((PolyRaw.length_encode_fst_le i.2.2).trans
          ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)))
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      refine (PolyRaw.length_encode_list_le a (bitEncode i).length ?_).trans
        (Nat.mul_le_mul_right _ (hlen.le.trans hjobs))
      intro m hm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      have h := hrange j (hlen ▸ hj)
      rw [List.getD_eq_getElem _ _ hj] at h
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr ((h.trans_le hmachines).trans Nat.lt_two_pow_self)

end MetaMathlibExt.Complexity.NPComplete.GeneralizedAssignment
