/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegralFlowWithMultipliersDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# INTEGRAL FLOW WITH MULTIPLIERS belongs to NP

This module proves `integralFlowWithMultipliers_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowWithMultipliers

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private abbrev Arc := ℕ × ℕ × ℕ

-- The sum of the entries of `fs` at the positions of the arcs `a` in `as` with `e a = v`, where a
-- position past the end of `fs` counts as `0`.
private def arcSum (e : Arc → ℕ) (as : List Arc) (fs : List ℕ) (v : ℕ) : ℕ :=
  ((List.range as.length).map fun k => if e (as.getD k (0, 0, 0)) = v then fs.getD k 0 else 0).sum

private theorem arcSum_eq (e : Arc → ℕ) (as : List Arc) (fs : List ℕ) (v : ℕ) :
    arcSum e as fs v =
      ∑ k ∈ (Finset.range as.length).filter fun k => e (as.getD k (0, 0, 0)) = v, fs.getD k 0 := by
  rw [Finset.sum_filter]
  rfl

-- The verifier reads the certificate as the list of the flow values on the arcs, in the order of
-- the arc list, with value `0` past its end. It tests that the instance is well formed, the
-- capacities, the conservation law at every vertex other than `s` and `t`, and the net flow into
-- `t`, written with natural numbers as `R + outflow ≤ inflow`.
private def check (z : IntegralFlowWithMultipliersInstance × List ℕ) : Bool :=
  let i := z.1
  let as := i.2.2.2.1
  let hs := i.2.2.2.2.1
  let ends : List (ℕ × ℕ) := as.map fun a => (a.1, a.2.1)
  let into := arcSum (fun a => a.2.1) as z.2
  let out := arcSum (fun a => a.1) as z.2
  decide (i.2.1 < i.1) && decide (i.2.2.1 < i.1) && !decide (i.2.1 = i.2.2.1) &&
    (as.all fun a => decide (a.1 < i.1) && decide (a.2.1 < i.1) && !decide (a.1 = a.2.1) &&
      decide (0 < a.2.2)) &&
    decide (ends.dedup = ends) && decide (hs.length = i.1) && decide (0 < i.2.2.2.2.2) &&
    ((List.range as.length).all fun k => decide (z.2.getD k 0 ≤ (as.getD k (0, 0, 0)).2.2)) &&
    ((List.range hs.length).all fun v => decide (v = i.2.1) || decide (v = i.2.2.1) ||
      (decide (0 < hs.getD v 0) && decide (hs.getD v 0 * into v = out v))) &&
    decide (i.2.2.2.2.2 + out i.2.2.1 ≤ into i.2.2.1)

private theorem polyRaw_check : PolyRaw check := by
  unfold check arcSum
  dsimp only
  fun_prop

private theorem check_iff (i : IntegralFlowWithMultipliersInstance) (fs : List ℕ) :
    check (i, fs) = true ↔ WellFormed i ∧
      (∀ k < i.2.2.2.1.length, fs.getD k 0 ≤ (i.2.2.2.1.getD k (0, 0, 0)).2.2) ∧
      (∀ v < i.1, v ≠ i.2.1 → v ≠ i.2.2.1 →
        i.2.2.2.2.1.getD v 0 * inflow i (fs.getD · 0) v = outflow i (fs.getD · 0) v) ∧
      (i.2.2.2.2.2 : ℤ) ≤
        (inflow i (fs.getD · 0) i.2.2.1 : ℤ) - outflow i (fs.getD · 0) i.2.2.1 := by
  have hin (v : ℕ) : arcSum (fun a => a.2.1) i.2.2.2.1 fs v = inflow i (fs.getD · 0) v :=
    arcSum_eq _ _ _ _
  have hout (v : ℕ) : arcSum (fun a => a.1) i.2.2.2.1 fs v = outflow i (fs.getD · 0) v :=
    arcSum_eq _ _ _ _
  simp only [check, hin, hout, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.mem_range,
    List.dedup_eq_self, le_sub_iff_add_le, ← Nat.cast_add, Nat.cast_le]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, ht⟩, hst⟩, ha⟩, hn⟩, hl⟩, hr⟩, hc⟩, hv⟩, hnet⟩
    rw [hl] at hv
    exact ⟨⟨hs, ht, hst, fun a h => by simpa only [and_assoc] using ha a h, hn, hl,
      fun v h h₁ h₂ => ((hv v h).resolve_left (by tauto)).1, hr⟩, hc,
      fun v h h₁ h₂ => ((hv v h).resolve_left (by tauto)).2, hnet⟩
  · rintro ⟨⟨hs, ht, hst, ha, hn, hl, hm, hr⟩, hc, hv, hnet⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, ht⟩, hst⟩, fun a h => by simpa only [and_assoc] using ha a h⟩, hn⟩, hl⟩,
      hr⟩, hc⟩, fun v h => ?_⟩, hnet⟩
    rw [hl] at h
    by_cases h₁ : v = i.2.1
    · exact .inl (.inl h₁)
    by_cases h₂ : v = i.2.2.1
    · exact .inl (.inr h₂)
    exact .inr ⟨hm v h h₁ h₂, hv v h h₁ h₂⟩

-- A feasible well-formed instance `i` has an accepted certificate, the list of the values of a
-- feasible flow on the arcs, of encoded length at most `n * (2 * n + 1)`, where `n` is the length
-- of the encoding of `i`.
private theorem exists_check (i : IntegralFlowWithMultipliersInstance) (hw : WellFormed i)
    (h : IntegralFlowWithMultipliersFeasible i) :
    ∃ fs : List ℕ, check (i, fs) = true ∧
      (bitEncode fs).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨f, hc, hv, hn⟩ := h
  have hget (k : ℕ) (hk : k < i.2.2.2.1.length) :
      ((List.range i.2.2.2.1.length).map f).getD k 0 = f k := by
    simp [List.getD_eq_getElem?_getD, hk]
  have hin (v : ℕ) : inflow i (((List.range i.2.2.2.1.length).map f).getD · 0) v = inflow i f v :=
    Finset.sum_congr rfl fun k hk => hget k (by simp_all)
  have hout (v : ℕ) :
      outflow i (((List.range i.2.2.2.1.length).map f).getD · 0) v = outflow i f v :=
    Finset.sum_congr rfl fun k hk => hget k (by simp_all)
  have harcs : (bitEncode i.2.2.2.1).length ≤ (bitEncode i).length :=
    (PolyRaw.length_encode_fst_le i.2.2.2).trans <| (PolyRaw.length_encode_snd_le i.2.2).trans <|
      (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
  refine ⟨(List.range i.2.2.2.1.length).map f, (check_iff i _).mpr ⟨hw,
    fun k hk => by rw [hget k hk]; exact hc k hk, fun v h h₁ h₂ => by
      rw [hin, hout]; exact hv v h h₁ h₂, by rw [hin, hout]; exact hn⟩, ?_⟩
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun x hx => ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hk
    have hmem : i.2.2.2.1.getD k (0, 0, 0) ∈ i.2.2.2.1 := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    exact (PolyRaw.length_encode_nat_mono (hc k hk)).trans <|
      (PolyRaw.length_encode_snd_le _).trans <| (PolyRaw.length_encode_snd_le _).trans <|
        (PolyRaw.length_encode_mem_le hmem).trans harcs
  · simpa using (PolyRaw.length_le_encode_list i.2.2.2.1).trans harcs

/-- **INTEGRAL FLOW WITH MULTIPLIERS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem integralFlowWithMultipliers_mem_NP :
    integralFlowWithMultipliersDec ∈ Cslib.Complexity.NP
    := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := IntegralFlowWithMultipliersInstance) (β := List ℕ)
    (P := fun i => WellFormed i ∧ IntegralFlowWithMultipliersFeasible i)
    (polyCanonical_prod hc (polyCanonical_prod hc (polyCanonical_prod hc (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc)))
      (polyCanonical_prod (polyCanonical_list hc) hc)))))
    (polyDecodable_prod hd (polyDecodable_prod hd (polyDecodable_prod hd (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd)))
      (polyDecodable_prod (polyDecodable_list hd) hd)))))
    (polyCanonical_list hc) (polyDecodable_list hd) (fun x => ?_) polyRaw_check
    (fun i fs h => ?_) (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · unfold integralFlowWithMultipliersDec
    cases bitDecode (α := IntegralFlowWithMultipliersInstance) x <;> simp
  · obtain ⟨hw, h⟩ := (check_iff i fs).mp h
    exact ⟨hw, _, h⟩
  · simpa using exists_check i h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowWithMultipliers
