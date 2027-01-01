/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionHeightOneDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PartialOrderDimensionFixedMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Preimage
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD

/-!
# PARTIAL ORDER DIMENSION for height-one orders with fixed K ≥ 4 belongs to NP
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionHeightOne

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open PartialOrderDimension (Arc)
open PartialOrderDimensionFixed (partialOrderDimensionFixedDec partialOrderDimensionFixed_mem_NP)

-- Pair entry (u, v) with row v: a true entry requires an all-false row.
private def heightCheck (x : List Bool) : Bool :=
  allF (fun m r => all2 (fun _ b s =>
    !b.headD false || allF (fun _ d => !d.headD false) [] s) [] r m) x x

private theorem heightCheck_iff (K : ℕ) {x : List Bool} {M : List (List Bool)}
    (hx : bitDecode x = some M) (hsq : ∀ r ∈ M, r.length = M.length) :
    heightCheck x = true ↔ ∀ u v w : Fin M.length, Arc (M, K) u v → ¬ Arc (M, K) v w := by
  let R (b : Bool) (s : List Bool) := b = true → ∀ d ∈ s, d ≠ true
  have rows : heightCheck x = true ↔ ∀ r ∈ M, List.Forall₂ R r M := by
    let Q (b : Bool) (s : List Bool) := !b || s.all (fun d => !d)
    rw [heightCheck, allF_decode (Q := fun r => decide (r.length = M.length) &&
      (r.zip M).all fun p => Q p.1 p.2) hx]
    · simp [Q, R, List.forall₂_iff_zip, Prod.forall, imp_iff_not_or]
    · intro y r hy
      refine all2_decode (Q := Q) hy hx fun b s a t hb hs => ?_
      rw [bool_eq_of_decode hb, allF_decode (Q := fun d => !d) hs]
      · rfl
      · intro d c hd
        rw [bool_eq_of_decode hd]
        rfl
  have bound (u v : Fin M.length) : v.val < (M.get u).length := by
    rw [hsq _ (M.get_mem u)]
    exact v.isLt
  have cell (u v : Fin M.length) :
      Arc (M, K) u v ↔ (M.get u).get ⟨v.val, bound u v⟩ = true := by
    unfold Arc
    rw [List.getD_eq_get _ _ u, List.getD_eq_getElem _ _ (bound u v)]
    rfl
  rw [rows, List.forall_mem_iff_get]
  simp only [cell]
  constructor
  · intro h u v w huv
    exact (h u).get (bound u v) v.isLt huv _ (List.get_mem _ ⟨w.val, bound v w⟩)
  · intro h u
    refine List.forall₂_of_length_eq_of_get (hsq _ (M.get_mem u)) ?_
    intro i hi hv huv
    rw [List.forall_mem_iff_get]
    intro j
    have hj : j.val < M.length := j.isLt.trans_eq (hsq _ (M.get_mem ⟨i, hv⟩))
    exact h u ⟨i, hv⟩ ⟨j.val, hj⟩ huv

private theorem polyHeightCheck : IsPolyTime heightCheck := by
  have hid : IsPolyTime (fun x : List Bool => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have a := polyAfterFrame
  unfold heightCheck
  refine polyAllF ?_ hid hid
  refine polyAll2 ?_ (polyConst []) a polyFirstFrame
  exact IsPolyTime.combine Bool.or (polyNotB (polyHead (a.comp polyFirstFrame)))
    (polyAllF (P := fun _ d => !d.headD false) (polyNotB (polyHead a)) (polyConst []) (a.comp a))

/-- **PARTIAL ORDER DIMENSION for height-one orders (fixed K >= 4) belongs to NP.** For every fixed
`K ≥ 4`, the question is whether a partial order of height one has dimension at most `K`. A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem partialOrderDimensionHeightOne_mem_NP (K : ℕ) (_hK : 4 ≤ K) :
    partialOrderDimensionHeightOneDec K ∈ Cslib.Complexity.NP := by
  apply mem_NP_of_polyManyOneRed (partialOrderDimensionFixed_mem_NP K (by omega))
  -- A lone continuation bit cannot decode as a matrix.
  have bad : bitDecode (α := List (List Bool)) [true] = none := rfl
  refine ⟨fun x => if heightCheck x then x else [true],
    polyIte polyHeightCheck ⟨Turing.idComputableInPolyTime bitEncode⟩ (polyConst [true]), ?_⟩
  intro x
  have pass : partialOrderDimensionFixedDec K (if heightCheck x then x else [true]) = true ↔
      heightCheck x = true ∧ partialOrderDimensionFixedDec K x = true := by
    by_cases h : heightCheck x = true <;> simp [h, partialOrderDimensionFixedDec, bad]
  rw [Bool.eq_iff_iff, pass]
  cases hx : bitDecode (α := List (List Bool)) x with
  | none => simp [partialOrderDimensionHeightOneDec, partialOrderDimensionFixedDec, hx]
  | some M =>
    simp only [partialOrderDimensionHeightOneDec, partialOrderDimensionFixedDec, hx,
      decide_eq_true_eq]
    unfold WellFormed
    by_cases hw : PartialOrderDimensionFixed.WellFormed K M
    · simp [hw, heightCheck_iff K hx hw.1]
    · simp [hw]

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionHeightOne
