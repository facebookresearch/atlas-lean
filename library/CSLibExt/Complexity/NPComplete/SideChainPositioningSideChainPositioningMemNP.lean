/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.SideChainPositioningSatDecPolyManyOneRedSideChainPositioning

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Side-chain positioning belongs to NP

* `sideChainPositioning_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SideChainPositioning

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def component (positive : Bool) (z : ℕ × ℕ) : ℕ :=
  if positive then z.1 else z.2

private def term (i : SideChainPositioningInstance) (c : ℕ → ℕ)
    (j k : ℕ) : ℕ × ℕ :=
  if k < j then (i.2.2.2.1.getD (c j) []).getD (c k) (0, 0)
  else if k = j then i.2.2.1.getD (c j) (0, 0) else (0, 0)

-- Run both loops over the list of choices, not up to the binary position count.
private def energyPart (positive : Bool) (i : SideChainPositioningInstance) (cs : List ℕ) : ℕ :=
  let js := List.range cs.length
  (js.map fun j => (js.map fun k => component positive (term i (cs.getD · 0) j k)).sum).sum

private theorem totalEnergy_eq_parts (i : SideChainPositioningInstance) (cs : List ℕ)
    (hlen : cs.length = i.1) :
    totalEnergy i (fun j => cs.getD j 0) =
      (energyPart true i cs : ℤ) - (energyPart false i cs : ℤ) := by
  let c := fun j => cs.getD j 0
  have hpart (positive : Bool) : energyPart positive i cs =
      ∑ j : Fin i.1, ∑ k : Fin i.1, component positive (term i c j k) := by
    simp only [energyPart, hlen, ← List.map_coe_finRange_eq_range, List.map_map,
      Function.comp_def, Fin.sum_univ_def, c]
  have splitRow (j : Fin i.1) :
      ∑ k : Fin i.1, intOf (term i c j k) =
        selfEnergy i (c j) + ∑ k ∈ Finset.Iio j, pairEnergy i (c j) (c k) := by
    have ht (k : Fin i.1) : intOf (term i c j k) =
        (if k = j then selfEnergy i (c j) else 0) +
          (if k < j then pairEnergy i (c j) (c k) else 0) := by
      by_cases hk : k < j
      · have hne : k ≠ j := ne_of_lt hk
        simp [term, hk, hne, pairEnergy]
      · by_cases he : k = j
        · subst k
          simp [term, selfEnergy]
        · have hv : k.val ≠ j.val := fun h => he (Fin.ext h)
          simp [term, hk, he, hv, intOf]
    simp_rw [ht]
    have hdiag : (∑ k : Fin i.1, if k = j then selfEnergy i (c j) else 0) =
        selfEnergy i (c j) := by simp
    rw [Finset.sum_add_distrib, hdiag, ← Finset.sum_filter]
    have hf : Finset.univ.filter (· < j) = Finset.Iio j := by ext k; simp
    rw [hf]
  rw [totalEnergy, ← Finset.sum_add_distrib]
  simp_rw [hpart, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← splitRow]
  rfl

private def verifier (q : SideChainPositioningInstance × List ℕ) : Bool :=
  let i := q.1
  let cs := q.2
  decide (cs.length = i.1) &&
    i.2.1.all (fun j => decide (j < i.1)) &&
    decide (i.2.2.1.length = i.2.1.length ∧ i.2.2.2.1.length = i.2.1.length) &&
    i.2.2.2.1.all (fun row => decide (row.length = i.2.1.length)) &&
    (List.range cs.length).all (fun j =>
      decide (cs.getD j 0 < i.2.1.length ∧ i.2.1.getD (cs.getD j 0) 0 = j)) &&
    decide (energyPart true i cs + i.2.2.2.2.2 ≤ energyPart false i cs + i.2.2.2.2.1)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyVerifier : PolyRaw verifier := by
  unfold verifier
  simp only [energyPart, component, term, Bool.false_eq_true, ↓reduceIte]
  fun_prop

private theorem verifier_iff (i : SideChainPositioningInstance) (cs : List ℕ) :
    verifier (i, cs) = true ↔ cs.length = i.1 ∧ WellFormed i ∧
      (∀ j : Fin i.1, cs.getD j 0 < i.2.1.length ∧ i.2.1.getD (cs.getD j 0) 0 = j) ∧
      totalEnergy i (fun j => cs.getD j 0) ≤ intOf i.2.2.2.2 := by
  simp only [verifier, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc]
  refine and_congr_right fun hlen => ?_
  rw [hlen, totalEnergy_eq_parts i cs hlen]
  unfold intOf
  constructor
  · rintro ⟨hpos, hself, hmat, hrows, hc, he⟩
    refine ⟨⟨hpos, ?_, hself, hmat, hrows⟩, fun j => hc j j.isLt, by omega⟩
    intro j hj
    obtain ⟨hr, heq⟩ := hc j hj
    rw [List.getD_eq_getElem _ _ hr] at heq
    rw [← heq]
    exact List.getElem_mem hr
  · rintro ⟨⟨hpos, _, hself, hmat, hrows⟩, hc, he⟩
    exact ⟨hpos, hself, hmat, hrows, fun j hj => hc ⟨j, hj⟩, by omega⟩

open Polynomial in
private theorem verifier_complete (i : SideChainPositioningInstance)
    (h : WellFormed i ∧ SideChainPositioningFeasible i) :
    ∃ cs : List ℕ, verifier (i, cs) = true ∧
      (bitEncode cs).length ≤ (X * (2 * X + 1) : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨hf, c, hc, he⟩ := h
  have hget (j : Fin i.1) : (List.ofFn c).getD j 0 = c j := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨List.ofFn c, (verifier_iff i _).mpr ⟨List.length_ofFn, hf, ?_, ?_⟩, ?_⟩
  · intro j
    rw [hget]
    exact hc j
  · rwa [funext hget]
  · have hR : i.2.1.length ≤ (bitEncode i).length :=
      (PolyRaw.length_le_encode_list i.2.1).trans
        ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have hp : i.1 ≤ (bitEncode i).length := by
      have hcard : (Finset.range i.1).card ≤ i.2.1.toFinset.card :=
        Finset.card_le_card (fun j hj => List.mem_toFinset.mpr (hf.2.1 j (Finset.mem_range.mp hj)))
      rw [Finset.card_range] at hcard
      exact hcard.trans ((List.toFinset_card_le _).trans hR)
    refine (PolyRaw.length_encode_list_le _ (bitEncode i).length ?_).trans ?_
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
      exact ((hc j).1.trans_le hR).trans Nat.lt_two_pow_self
    · simpa using Nat.mul_le_mul_right (2 * (bitEncode i).length + 1) hp

/-- **SIDE-CHAIN POSITIONING (PROTEIN DESIGN) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem sideChainPositioning_mem_NP :
    sideChainPositioningDec ∈ Cslib.Complexity.NP := by
  have hC := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hD := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hI : PolyCanonical SideChainPositioningInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod (polyCanonical_list hC)
        (polyCanonical_prod (polyCanonical_list (polyCanonical_list hC)) hC)))
  have hI' : PolyDecodable SideChainPositioningInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list hD)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list hD)) hD)))
  refine mem_NP_of_polyRaw hI hI' (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ SideChainPositioningFeasible i)
    ?_ polyVerifier ?_ _ verifier_complete
  · intro x
    classical
    cases hx : bitDecode (α := SideChainPositioningInstance) x <;>
      simp [sideChainPositioningDec, hx]
  · intro i cs h
    obtain ⟨_, hf, hc, he⟩ := (verifier_iff i cs).mp h
    exact ⟨hf, fun j => cs.getD j 0, hc, he⟩

end MetaMathlibExt.Complexity.NPComplete.SideChainPositioning
