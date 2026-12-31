/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KSupplierDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# K-SUPPLIER belongs to NP

`kSupplier_mem_NP` uses a list of supplier vertices as the certificate. The verifier checks that
the instance is well formed, that the listed vertices exist, that their total construction cost,
each vertex counted once, is within the bound, and that every vertex has a listed supplier within
the weighted distance bound.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KSupplier

section Helpers

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The check on an instance and a list of suppliers. Its loops run over the row indices of the
-- matrix instead of the numbers below the vertex count, which is written in binary.
private def check (z : KSupplierInstance × List ℕ) : Bool :=
  let V := List.range z.1.2.1.length
  decide (z.1.2.1.length = z.1.1) && (z.1.2.1.all fun row => decide (row.length = z.1.1)) &&
  decide (z.1.2.2.1.length = z.1.1) && decide (z.1.2.2.2.1.length = z.1.1) &&
  (V.all fun a => decide (distance z.1 a a = 0)) &&
  (V.all fun a => V.all fun b => decide (distance z.1 a b = distance z.1 b a)) &&
  (V.all fun a => V.all fun b => V.all fun c =>
    decide (distance z.1 a c ≤ distance z.1 a b + distance z.1 b c)) &&
  decide (0 < z.1.2.2.2.2.2) && (z.2.all fun s => decide (s < z.1.1)) &&
  decide ((z.2.dedup.map fun s => z.1.2.2.1.getD s 0).sum ≤ z.1.2.2.2.2.1) &&
  V.all fun v => z.2.any fun s =>
    decide (z.1.2.2.2.1.getD v 0 * distance z.1 v s ≤ z.1.2.2.2.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check distance
  fun_prop

private theorem check_iff (i : KSupplierInstance) (l : List ℕ) :
    check (i, l) = true ↔ WellFormed i ∧ (∀ s ∈ l, s < i.1) ∧
      ∑ s ∈ l.toFinset, i.2.2.1.getD s 0 ≤ i.2.2.2.2.1 ∧
      ∀ v < i.1, ∃ s ∈ l, i.2.2.2.1.getD v 0 * distance i v s ≤ i.2.2.2.2.2 := by
  have hs : (l.dedup.map fun s => i.2.2.1.getD s 0).sum =
      ∑ s ∈ l.toFinset, i.2.2.1.getD s 0 := rfl
  simp only [check, WellFormed, hs, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_range, and_assoc]
  exact and_congr_right fun h => by rw [h]

private theorem sound (i : KSupplierInstance) (l : List ℕ) (h : check (i, l) = true) :
    WellFormed i ∧ KSupplierFeasible i := by
  obtain ⟨hw, hs, hc, hd⟩ := (check_iff i l).mp h
  exact ⟨hw, l.toFinset, by simpa using hs, hc, by simpa using hd⟩

-- A yes-instance has an accepted certificate of quadratic encoded length: the vertices of a legal
-- supplier set, each listed once.
private theorem complete (i : KSupplierInstance) (h : WellFormed i ∧ KSupplierFeasible i) :
    ∃ l, check (i, l) = true ∧ (bitEncode l).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨hw, S, hs, hc, hd⟩ := h
  refine ⟨S.toList, (check_iff _ _).mpr ⟨hw, by simpa using hs, by simpa using hc,
    by simpa using hd⟩, ?_⟩
  have hn : i.1 ≤ (bitEncode i).length := by
    rw [← hw.1]
    exact (PolyRaw.length_le_encode_list _).trans ((PolyRaw.length_encode_fst_le _).trans
      (PolyRaw.length_encode_snd_le i))
  have hcard : S.card ≤ i.1 := by
    simpa using Finset.card_le_card fun s h => Finset.mem_range.mpr (hs s h)
  simpa using bounded_nat_list_encode_length_le S.toList _ (by simpa using hcard.trans hn)
    fun s h => (hs s (Finset.mem_toList.mp h)).trans_le hn

end Helpers

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- **K-SUPPLIER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem kSupplier_mem_NP :
    kSupplierDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ KSupplierFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cl) (polyCanonical_prod cl
      (polyCanonical_prod cl (polyCanonical_prod cn cn)))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dl) (polyDecodable_prod dl
      (polyDecodable_prod dl (polyDecodable_prod dn dn))))) cl dl (fun x => ?_) polyRaw_check sound
    _ complete
  unfold kSupplierDec
  cases bitDecode (α := KSupplierInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.KSupplier
