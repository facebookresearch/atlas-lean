/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Certificate
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Polynomial verification of rectilinear Steiner trees

Read the two ends of each edge as signed coordinates. Moving the smaller cross sums
to the opposite side of the cost equation leaves just binary addition and comparison.
The number of records is quadratic and every field has polynomial bit length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop ListChecks
open Cslib.Complexity.PolyTimeKit
open Rooted

attribute [local fun_prop] PolyRaw.zip in
/-- On an instance paired with a root code and a list of records, testing that the budget is
positive and that the records are accepted is raw polynomial-time. -/
private theorem polyRaw_accepts :
    PolyRaw fun z : RectilinearSteinerTreeInstance × Code × List Entry ↦
      decide (0 < z.1.2) && accepts z.1 z.2.1 z.2.2 := by
  have site_iff (a b : Code) : site a = site b ↔
      a.1.1 + b.1.2 = b.1.1 + a.1.2 ∧ a.2.1 + b.2.2 = b.2.1 + a.2.2 := by
    simp only [site, Prod.mk.injEq, toInt]
    omega
  have step_iff (e f : Entry) : step e f = decide (e.2 +
      min (e.1.1.1.1.1 + e.1.1.2.1.2) (e.1.1.2.1.1 + e.1.1.1.1.2) +
      min (e.1.1.1.2.1 + e.1.1.2.2.2) (e.1.1.2.2.1 + e.1.1.1.2.2) = f.2 +
      max (e.1.1.1.1.1 + e.1.1.2.1.2) (e.1.1.2.1.1 + e.1.1.1.1.2) +
      max (e.1.1.1.2.1 + e.1.1.2.2.2) (e.1.1.2.2.1 + e.1.1.1.2.2)) := by
    rw [step, decide_eq_decide]
    simp only [len, site, rectilinear, toInt, abs_eq_max_neg]
    omega
  unfold accepts
  simp only [chainTo_def, step_iff, site_iff, Nat.min_def, Nat.max_def, ← List.drop_one,
    ← Nat.not_lt, ite_not, decide_not, Bool.decide_and]
  fun_prop

/-- A feasible instance whose encoding has length $n$ has a root code and a list of records that
are accepted and whose joint encoding has length at most $1000 (n + 1)^4$. -/
private theorem exists_short_certificate {i : RectilinearSteinerTreeInstance}
    (h : RectilinearSteinerTreeFeasible i) : ∃ c : Code × List Entry, accepts i c.1 c.2 ∧
      (bitEncode c).length ≤ 1000 * ((bitEncode i).length + 1) ^ 4 := by
  have hi := length_bitEncode_prod i
  have hl := length_le_length_bitEncode i.1
  rw [BinaryNatEncoding.length_bitEncode] at hi
  have grid (a : Code) (ha : a ∈ i.1) (b : Code) (hb : b ∈ i.1) :
      (bitEncode (a.1, b.2)).length ≤ (bitEncode i).length + 4 := by
    have ha := length_bitEncode_le_of_mem ha
    have hb := length_bitEncode_le_of_mem hb
    simp only [length_bitEncode_prod] at ha hb hi ⊢
    omega
  obtain ⟨r, c, pass, hc, hr, fields⟩ := cert_complete h
    (fun z ↦ (bitEncode z).length ≤ (bitEncode i).length + 4) (Nat.le_add_left 4 _) grid
  generalize (bitEncode i).length = n at *
  have square : i.1.length ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have entry (e : Entry) (he : e ∈ c) : (bitEncode e).length ≤ 2 * n ^ 2 + 13 * n + 55 := by
    obtain ⟨ha, hb, hd, hk⟩ := fields e he
    have hd' := size_le_self e.1.2
    have hk' := Nat.size_le_size hk
    simp only [length_bitEncode_prod e, length_bitEncode_prod e.1, length_bitEncode_prod e.1.1,
      BinaryNatEncoding.length_bitEncode]
    omega
  refine ⟨(r, c), pass, ?_⟩
  have := (length_bitEncode_list_le entry).trans (Nat.mul_le_mul_right _ (hc.trans
    (Nat.add_le_add_right square 1)))
  rw [length_bitEncode_prod]
  nlinarith

/-- The bitstring language of integer rectilinear Steiner trees with a positive budget
belongs to NP, with malformed encodings rejected. -/
public theorem rectilinearSteinerTree_mem_NP :
    rectilinearSteinerTreeDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  have c2 := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have d2 := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cc : PolyCanonical Code := polyCanonical_prod c2 c2
  have dc : PolyDecodable Code := polyDecodable_prod d2 d2
  refine mem_NP_of_polyRaw (P := fun i ↦ WellFormed i ∧ RectilinearSteinerTreeFeasible i)
    (polyCanonical_prod (polyCanonical_list cc) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list dc) polyDecodable_nat)
    (polyCanonical_prod cc (polyCanonical_list (polyCanonical_prod (polyCanonical_prod
      (polyCanonical_prod cc cc) polyCanonical_nat) polyCanonical_nat)))
    (polyDecodable_prod dc (polyDecodable_list (polyDecodable_prod (polyDecodable_prod
      (polyDecodable_prod dc dc) polyDecodable_nat) polyDecodable_nat)))
    (fun x ↦ ?_) polyRaw_accepts (fun i c h ↦ ?_) (.C 1000 * (.X + 1) ^ 4) ?_
  · unfold rectilinearSteinerTreeDec
    cases bitDecode (α := RectilinearSteinerTreeInstance) x <;> simp
  · obtain ⟨wf, hc⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true (p := 0 < i.2) wf, cert_sound hc⟩
  · rintro i ⟨wf, h⟩
    obtain ⟨c, hc, bound⟩ := exists_short_certificate h
    exact ⟨c, Bool.and_eq_true_iff.mpr ⟨decide_eq_true wf, hc⟩, by simpa using bound⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree
