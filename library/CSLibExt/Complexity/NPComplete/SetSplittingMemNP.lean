/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SetSplittingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# SET SPLITTING belongs to NP

This module proves `setSplitting_mem_NP`: SET SPLITTING belongs to `Cslib.Complexity.NP`, with a
certificate listing one side of the split.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SetSplitting

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private def check (i : SetSplittingInstance) (t : List ℕ) : Bool :=
  i.2.all fun s =>
    (decide (s.dedup = s) && s.all fun a => decide (a < i.1)) &&
    (s.any (fun a => decide (a ∈ t)) && s.any fun a => !decide (a ∈ t))

private theorem check_iff {i : SetSplittingInstance} {t : List ℕ} :
    check i t = true ↔ WellFormed i ∧
      ∀ s ∈ i.2, (∃ a ∈ s, a ∈ t) ∧ ∃ b ∈ s, b ∉ t := by
  simp only [check, WellFormed, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.dedup_eq_self, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, forall_and]

-- The universe can be exponentially large. Filtering the entries of the given rows and
-- removing the row delimiters can only shorten their encoding.
private theorem certificate_bound (rows : List (List ℕ)) (S : Finset ℕ) :
    (bitEncode (rows.flatten.filter fun a => decide (a ∈ S))).length ≤ (bitEncode rows).length := by
  refine (length_bitEncode_sublist (List.filter_sublist ..)).trans ?_
  induction rows with
  | nil => exact le_rfl
  | cons s rows ih =>
    rw [List.flatten_cons, PolyRaw.encode_append, List.length_append, length_bitEncode_cons]
    omega

/-- **SET SPLITTING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem setSplitting_mem_NP :
    setSplittingDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SetSplittingFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd)) hc hd
    (fun x => ?_) (V := fun z => check z.1 z.2) ?_ ?_ Polynomial.X ?_
  · cases hx : bitDecode (α := SetSplittingInstance) x <;> simp [setSplittingDec, hx]
  · unfold check
    fun_prop
  · intro i t hv
    obtain ⟨hwell, hsplit⟩ := check_iff.mp hv
    refine ⟨hwell, t.toFinset.filter (· < i.1), fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
    intro s hs
    obtain ⟨⟨a, ha, hat⟩, b, hb, hbt⟩ := hsplit s hs
    exact ⟨⟨a, ha, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hat, (hwell s hs).2 a ha⟩⟩,
      b, hb, fun h => hbt (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)⟩
  · rintro i ⟨hwell, S, -, hsplit⟩
    refine ⟨i.2.flatten.filter fun a => decide (a ∈ S), check_iff.mpr ⟨hwell, ?_⟩, ?_⟩
    · intro s hs
      obtain ⟨⟨a, ha, haS⟩, b, hb, hbS⟩ := hsplit s hs
      exact ⟨⟨a, ha, List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨s, hs, ha⟩, decide_eq_true haS⟩⟩,
        b, hb, fun h => hbS (of_decide_eq_true (List.mem_filter.mp h).2)⟩
    · rw [Polynomial.eval_X, length_bitEncode_prod]
      exact (certificate_bound i.2 S).trans (Nat.le_add_left ..)

end MetaMathlibExt.Complexity.NPComplete.SetSplitting
