/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiModeRcpspFeasibilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES) belongs to NP

A certificate is a list of natural numbers: entry `j` is the index of the mode chosen for activity
`j`, and a missing entry reads as `0`. The check `check (i, T)` runs on the decoded instance `i` and
the decoded certificate `T`. It asks that `i` is well formed, that every activity has the mode
chosen for it, and that the consumptions of every resource in the chosen modes add up to at most its
availability. A well-formed feasible instance whose encoding has `X` bits has an accepted
certificate of at most `X (2 X + 1)` bits, and membership follows from
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

## Main statements

* `multiModeRcpspFeasibility_mem_NP`: MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES)
  belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The check of a list of mode indices against an instance: the instance is well formed, every
activity has the mode chosen for it, and the consumptions of every resource in the chosen modes add
up to at most its availability. A missing entry of the list reads as `0`. -/
private def check (z : MultiModeRcpspFeasibilityInstance × List ℕ) : Bool :=
  decide (1 < z.1.1) && decide (z.1.2.2.length = z.1.1) &&
    (z.1.2.1.all fun act => !act.isEmpty && act.all fun m => decide (m.length = z.1.1)) &&
    ((List.range z.1.2.1.length).all fun j =>
      decide (z.2.getD j 0 < (z.1.2.1.getD j []).length)) &&
    (List.range z.1.2.2.length).all fun k =>
      decide (((List.range z.1.2.1.length).map fun j =>
        ((z.1.2.1.getD j []).getD (z.2.getD j 0) []).getD k 0).sum ≤ z.1.2.2.getD k 0)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

private theorem check_iff {i : MultiModeRcpspFeasibilityInstance} {T : List ℕ} :
    check (i, T) = true ↔ WellFormed i ∧
      (∀ j : Fin i.2.1.length, T.getD j 0 < (i.2.1.get j).length) ∧
      ∀ k < i.1, ∑ j : Fin i.2.1.length, ((i.2.1.get j).getD (T.getD j 0) []).getD k 0 ≤
        i.2.2.getD k 0 := by
  have hs (k : ℕ) : ((List.range i.2.1.length).map fun j =>
      ((i.2.1.getD j []).getD (T.getD j 0) []).getD k 0).sum =
        ∑ j : Fin i.2.1.length, ((i.2.1.getD j []).getD (T.getD j 0) []).getD k 0 :=
    (Fin.sum_univ_eq_sum_range
      (fun j => ((i.2.1.getD j []).getD (T.getD j 0) []).getD k 0) _).symm
  have hg (j : Fin i.2.1.length) : i.2.1.get j = i.2.1.getD j [] := by simp
  simp only [check, WellFormed, hs, hg, Fin.forall_iff, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.mem_range, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hn => ?_
  rw [hn]

/-- **Completeness.** A well-formed feasible instance has an accepted certificate whose encoding is
at most `X (2 X + 1)` bits long, where `X` is the length of the encoding of the instance. -/
private theorem check_complete {i : MultiModeRcpspFeasibilityInstance} (hw : WellFormed i)
    (hf : MultiModeRcpspFeasibilityFeasible i) : ∃ T, check (i, T) = true ∧
      (bitEncode T).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨μ, hμ, hR⟩ := hf
  refine ⟨List.ofFn μ, check_iff.2 ⟨hw, by simpa using hμ, by simpa using hR⟩, ?_⟩
  have h₁ := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · rw [List.forall_mem_ofFn_iff]
    intro j
    -- The index of a mode of activity `j` has at most as many bits as the activity has modes.
    have hj : (bitEncode (μ j)).length ≤ (i.2.1.get j).length := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.2 ((hμ j).trans Nat.lt_two_pow_self)
    exact hj.trans ((PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_mem_le (List.get_mem _ j)).trans h₁))
  · rw [List.length_ofFn]
    exact (PolyRaw.length_le_encode_list _).trans h₁

/-- **MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiModeRcpspFeasibility_mem_NP :
    multiModeRcpspFeasibilityDec ∈ Cslib.Complexity.NP := by
  have cl := polyCanonical_list polyCanonical_nat
  have dl := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list cl)) cl))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list dl)) dl))
    cl dl (P := fun i => WellFormed i ∧ MultiModeRcpspFeasibilityFeasible i) (fun x => ?_)
    polyRaw_check (fun i T h => ?_) (Polynomial.X * (2 * Polynomial.X + 1))
    fun i h => by simpa using check_complete h.1 h.2
  · unfold multiModeRcpspFeasibilityDec
    cases bitDecode (α := MultiModeRcpspFeasibilityInstance) x <;> simp
  · obtain ⟨hw, hμ, hR⟩ := check_iff.1 h
    exact ⟨hw, fun j => T.getD j 0, hμ, hR⟩

end MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility
