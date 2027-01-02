/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutTripartiteDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# SIMPLE MAX CUT on tripartite graphs belongs to NP

This module proves `simpleMaxCutTripartite_mem_NP`. The certificate built for a yes-instance
lists, among the ends of its edges, the vertices in the first class of a 3-coloring, those in the
second class, and those on one side of a cut.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTripartite

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The check on decoded certificates -/

-- Three lists `(A, B, S)`: `A` and `B` determine `colorOf`, and `S` is one side of a cut.
private abbrev Certificate := List ℕ × List ℕ × List ℕ

-- The color of `v`: `0` on `A`, `1` on the rest of `B`, and `2` elsewhere.
private def colorOf (A B : List ℕ) (v : ℕ) : ℕ := if v ∈ A then 0 else if v ∈ B then 1 else 2

-- Exactly one end of `e` is in `S`.
private def crosses (S : List ℕ) (e : ℕ × ℕ) : Bool :=
  !decide (decide (e.1 ∈ S) = decide (e.2 ∈ S))

private def check (z : MaxCutInstance × Certificate) : Bool :=
  let E := z.1.2.1
  decide (E.dedup = E) &&
    E.all (fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ E)) &&
    E.all (fun e => !decide (colorOf z.2.1 z.2.2.1 e.1 = colorOf z.2.1 z.2.2.1 e.2)) &&
    decide (0 < z.1.2.2) && !decide ((E.filter (crosses z.2.2.2)).length < z.1.2.2)

private theorem polyRaw_check : PolyRaw check := by
  unfold check colorOf crosses
  fun_prop

private theorem check_iff {i : MaxCutInstance} {A B S : List ℕ} :
    check (i, A, B, S) = true ↔ MaxCut.WellFormed i ∧
      (∀ e ∈ i.2.1, colorOf A B e.1 ≠ colorOf A B e.2) ∧ 0 < i.2.2 ∧
        i.2.2 ≤ (i.2.1.filter (crosses S)).length := by
  simp only [check, MaxCut.WellFormed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self, not_lt, and_assoc, ne_eq]

private theorem crosses_iff {S : List ℕ} {e : ℕ × ℕ} :
    crosses S e = true ↔ (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) := by
  by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;> simp [crosses, h₁, h₂]

private theorem sound {i : MaxCutInstance} {c : Certificate} (h : check (i, c) = true) :
    WellFormed i ∧ MaxCutFeasible i := by
  obtain ⟨A, B, S⟩ := c
  obtain ⟨hw, hcol, hK, hcut⟩ := check_iff.mp h
  have hlt (v : ℕ) : colorOf A B v < 3 := by unfold colorOf; split_ifs <;> decide
  refine ⟨⟨hw, ⟨SimpleGraph.Coloring.mk (fun v => ⟨colorOf A B v, hlt v⟩) fun {v w} hvw he => ?_⟩,
    hK⟩, S.toFinset.filter (· < i.1), by simp, _, List.filter_sublist, hcut, fun e he => ?_⟩
  · have he := congrArg Fin.val he
    rcases hvw.2 with h | h
    · exact hcol _ h he
    · exact hcol _ h he.symm
  · obtain ⟨he, hc⟩ := List.mem_filter.mp he
    simpa [(hw.2 e he).1, (hw.2 e he).2.1] using crosses_iff.mp hc

/-! ### Completeness -/

-- The ends of the edges, in order.
private def ends (E : List (ℕ × ℕ)) : List ℕ := E.flatMap fun e => [e.1, e.2]

private theorem length_encode_ends_le (E : List (ℕ × ℕ)) :
    (bitEncode (ends E)).length ≤ (bitEncode E).length := by
  induction E with
  | nil => exact le_rfl
  | cons e E ih =>
    change (bitEncode (e.1 :: e.2 :: ends E)).length ≤ _
    simp only [length_bitEncode_cons, length_bitEncode_prod]
    omega

private theorem complete {i : MaxCutInstance} (hw : WellFormed i) (hf : MaxCutFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤ 5 * (bitEncode i).length + 2 := by
  classical
  obtain ⟨hbase, ⟨color⟩, hK⟩ := hw
  obtain ⟨S, -, cut, hsub, hlen, hcross⟩ := hf
  -- The ends of edges with a given property.
  let sel (p : ℕ → Prop) : List ℕ := (ends i.2.1).filter fun v => decide (p v)
  have hsel (p : ℕ → Prop) : (bitEncode (sel p)).length ≤ (bitEncode i.2.1).length :=
    (length_bitEncode_sublist List.filter_sublist).trans (length_encode_ends_le _)
  have mem (p : ℕ → Prop) {e : ℕ × ℕ} (he : e ∈ i.2.1) :
      (e.1 ∈ sel p ↔ p e.1) ∧ (e.2 ∈ sel p ↔ p e.2) := by
    have h : e.1 ∈ ends i.2.1 ∧ e.2 ∈ ends i.2.1 := by
      constructor <;> exact List.mem_flatMap.mpr ⟨e, he, by simp⟩
    simp [sel, h.1, h.2]
  let has (k : Fin 3) (v : ℕ) : Prop := ∃ h : v < i.1, color ⟨v, h⟩ = k
  refine ⟨(sel (has 0), sel (has 1), sel (· ∈ S)),
    check_iff.mpr ⟨hbase, fun e he => ?_, hK, ?_⟩, ?_⟩
  · obtain ⟨hu, hv, hne, -⟩ := hbase.2 e he
    have ha : color ⟨e.1, hu⟩ ≠ color ⟨e.2, hv⟩ :=
      color.valid ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    simp only [colorOf, mem _ he, has, hu, hv, exists_true_left]
    generalize color ⟨e.1, hu⟩ = a at ha ⊢
    generalize color ⟨e.2, hv⟩ = b at ha ⊢
    revert a b
    decide
  · have hc : cut.filter (crosses (sel (· ∈ S))) = cut := List.filter_eq_self.mpr fun e he =>
      crosses_iff.mpr (by simpa only [mem _ (hsub.subset he)] using hcross e he)
    exact hlen.trans (hc ▸ hsub.filter _).length_le
  · have h₀ := hsel (has 0)
    have h₁ := hsel (has 1)
    have h₂ := hsel (· ∈ S)
    simp only [length_bitEncode_prod] at h₀ h₁ h₂ ⊢
    omega

/-! ### The theorem -/

/-- **SIMPLE MAX CUT on tripartite graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutTripartite_mem_NP :
    simpleMaxCutTripartiteDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cl := polyCanonical_list polyCanonical_nat
  have dl := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list cp)
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list dp)
      polyDecodable_nat))
    (polyCanonical_prod cl (polyCanonical_prod cl cl))
    (polyDecodable_prod dl (polyDecodable_prod dl dl))
    (P := fun i => WellFormed i ∧ MaxCutFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => sound) (Polynomial.C 5 * Polynomial.X + Polynomial.C 2) fun i ⟨hw, hf⟩ => ?_
  · unfold simpleMaxCutTripartiteDec
    cases bitDecode (α := MaxCutInstance) x <;> simp
  · simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutTripartite
