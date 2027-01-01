/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FiniteFieldSubsetSumDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor

/-!
# FINITE-FIELD SUBSET SUM belongs to NP

For an instance `(rows, y, K)`, the verifier `check` asks for one mask bit per row. It checks
that `K` is positive, that the rows and `y` are pairwise distinct and have the same positive
length, and that the mask selects at most `K` rows summing to `y`. Starting from a zero vector
as long as `y`, it adds each selected row by bitwise exclusive or. This never lengthens the
accumulator, even on malformed inputs.

`check_ofFn` relates the check to the matrix equation over `GF(2)` and the Hamming weight.
For any solution of a well-formed instance, marking the nonzero coordinates of the solution
gives an accepted mask whose encoding has three bits per row. `mem_NP_of_polyRaw` handles
decoding both inputs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FiniteFieldSubsetSum

open MetaMathlibExt BitstringEncoding Matrix
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open DecodingOfLinearCodes (DecodingOfLinearCodesInstance DecodingOfLinearCodesFeasible coeffMatrix
  target)

/-! ### Running sums over `GF(2)` -/

/-- A bit read in `ZMod 2`: `1` for `true` and `0` for `false`. -/
private def zb (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem zb_xor (a b : Bool) : zb (a ^^ b) = zb a + zb b := by
  cases a <;> cases b <;> decide

private theorem zb_eq_zero {b : Bool} : zb b = 0 ↔ b = false := by
  cases b <;> decide

/-- The running sum `s` after a pair `(r, b)` of a row and its mask bit: the bitwise exclusive or of
`s` and `r` when `b` holds, and `s` otherwise. -/
private def addRow (s : List Bool) (p : List Bool × Bool) : List Bool :=
  if p.2 then List.zipWith xor s p.1 else s

/-- The running sum after the pairs of `l`, in order, from `s`. -/
private def sumRows (s : List Bool) (l : List (List Bool × Bool)) : List Bool :=
  l.foldl addRow s

private theorem getD_zipWith_xor {s r : List Bool} {c : ℕ} (hs : c < s.length)
    (hr : c < r.length) :
    (List.zipWith xor s r).getD c false = (s.getD c false ^^ r.getD c false) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ hr]

/-- If the start and every row have `m` bits, the running sum has `m` bits and is the start
plus the selected rows, coordinate by coordinate over `GF(2)`. -/
private theorem sumRows_spec (m : ℕ) :
    ∀ (l : List (List Bool × Bool)) (s : List Bool), s.length = m →
      (∀ p ∈ l, p.1.length = m) → (sumRows s l).length = m ∧ ∀ c < m,
        zb ((sumRows s l).getD c false) =
          zb (s.getD c false) + (l.map fun p => zb p.2 * zb (p.1.getD c false)).sum
  | [], s, hs, _ => ⟨hs, fun c _ => by simp [sumRows]⟩
  | p :: l, s, hs, hl => by
    have hp := hl p List.mem_cons_self
    have hs' : (addRow s p).length = m := by
      unfold addRow
      split
      · rw [List.length_zipWith, hs, hp, min_self]
      · exact hs
    obtain ⟨h₁, h₂⟩ := sumRows_spec m l _ hs' fun q hq => hl q (List.mem_cons_of_mem _ hq)
    refine ⟨h₁, fun c hc => ?_⟩
    have hrow : zb ((addRow s p).getD c false) =
        zb (s.getD c false) + zb p.2 * zb (p.1.getD c false) := by
      unfold addRow
      cases p.2
      · simp [zb]
      · change zb ((List.zipWith xor s p.1).getD c false) = _
        rw [getD_zipWith_xor (by omega) (by omega), zb_xor]
        simp [zb]
    change zb ((sumRows (addRow s p) l).getD c false) = _
    rw [h₂ c hc, hrow, List.map_cons, List.sum_cons, add_assoc]

/-! ### The check on decoded instances -/

/-- Check well-formedness and whether the mask selects at most `K` rows summing to `y`,
rejecting masks of the wrong length. -/
private def check (i : DecodingOfLinearCodesInstance) (mask : List Bool) : Bool :=
  decide (mask.length = i.1.length) &&
    ((i.1.all fun r => decide (r.length = i.2.1.length)) && decide (0 < i.2.2) &&
      decide (0 < i.2.1.length) && decide (i.1 ++ [i.2.1]).Nodup &&
      decide (mask.count true ≤ i.2.2) &&
      decide (sumRows (i.2.1.map fun _ => false) (i.1.zip mask) = i.2.1))

/-- The combination of the rows of the matrix with coefficients `b`, at the coordinate `c`, as a
sum over the rows paired with their coefficients. -/
private theorem vecMul_coeffMatrix (rows : List (List Bool)) (y : List Bool) (K : ℕ)
    (b : Fin rows.length → Bool) (c : Fin y.length) :
    ((fun k => zb (b k)) ᵥ* coeffMatrix (rows, y, K)) c =
      ((List.ofFn fun k => (rows.get k, b k)).map fun p => zb p.2 * zb (p.1.getD c false)).sum := by
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Matrix.vecMul, dotProduct, Function.comp_apply, coeffMatrix]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.getD_eq_getElem _ _ k.2]
  rfl

private theorem hammingNorm_zb {n : ℕ} (b : Fin n → Bool) :
    hammingNorm (fun k => zb (b k)) = (List.ofFn b).count true := by
  rw [List.count_ofFn]
  unfold hammingNorm
  congr 1
  ext k
  simp [zb_eq_zero]

/-- A mask indexed by the rows passes exactly when the instance is well formed and the mask
as a vector over `ZMod 2` satisfies both the weight bound and the matrix equation. -/
private theorem check_ofFn (i : DecodingOfLinearCodesInstance) (b : Fin i.1.length → Bool) :
    check i (List.ofFn b) = true ↔ WellFormed i ∧ hammingNorm (fun k => zb (b k)) ≤ i.2.2 ∧
      (fun k => zb (b k)) ᵥ* coeffMatrix i = target i := by
  obtain ⟨rows, y, K⟩ := i
  have hz : rows.zip (List.ofFn b) = List.ofFn fun k => (rows.get k, b k) := by
    apply List.ext_getElem (by simp)
    intro k _ _
    simp
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.length_ofFn,
    true_and, WellFormed, DecodingOfLinearCodes.WellFormed, hammingNorm_zb, and_assoc]
  simp only [and_congr_right_iff]
  intro hlen _ _ _ _
  rw [hz, List.map_const']
  obtain ⟨hs, hc⟩ := sumRows_spec y.length (List.ofFn fun k => (rows.get k, b k))
    (List.replicate y.length false) (List.length_replicate ..) (by
      intro p hp
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
      exact hlen _ (List.get_mem rows k))
  constructor
  · intro he
    funext c
    rw [vecMul_coeffMatrix]
    have h := hc c c.2
    rw [he, List.getD_replicate _ c.2, show zb false = 0 from rfl, zero_add] at h
    exact h.symm
  · intro he
    apply List.ext_getElem hs
    intro c h₁ h₂
    have h := hc c h₂
    rw [List.getD_replicate _ h₂, show zb false = 0 from rfl, zero_add,
      ← vecMul_coeffMatrix rows y K b ⟨c, h₂⟩, he] at h
    change _ = zb (y.getD c false) at h
    rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at h
    have hinj : Function.Injective zb := by intro a b; cases a <;> cases b <;> decide
    exact hinj h

/-! ### Polynomial time and membership in NP -/

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun p : DecodingOfLinearCodesInstance × List Bool =>
    check p.1 p.2) := by
  have hz : PolyRaw (fun p : DecodingOfLinearCodesInstance × List Bool => p.1.1.zip p.2) :=
    (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd).comp PolyRaw.zip
  have hstep : PolyRaw (fun p : List Bool × List Bool × Bool => addRow p.1 p.2) :=
    PolyRaw.ite (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
      ((PolyRaw.pair PolyRaw.fst (PolyRaw.comp PolyRaw.snd PolyRaw.fst)).comp
        (PolyRaw.of_bitsPair ZipXor.isPolyTime_zipWith_xor)) PolyRaw.fst
  have hs : PolyRaw (fun p : DecodingOfLinearCodesInstance × List Bool =>
      sumRows (p.1.2.1.map fun _ => false) (p.1.1.zip p.2)) := by
    refine PolyRaw.foldl_delimit (c := fun p => p.1.2.1.map fun _ => false)
      (f := fun p => addRow p.2.1 p.2.2) (by fun_prop) hz (PolyRaw.comp PolyRaw.snd hstep) ?_
    intro _ s p
    simp only [addRow, length_bitEncode_bits]
    split
    · rw [List.length_zipWith]; omega
    · omega
  simp only [check, ← List.dedup_eq_self, List.count_eq_length_filter, Bool.beq_eq_decide_eq]
  fun_prop

/-- **FINITE-FIELD SUBSET SUM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem finiteFieldSubsetSum_mem_NP :
    finiteFieldSubsetSumDec ∈ Cslib.Complexity.NP := by
  classical
  have hB := polyCanonical_list polyCanonical_bool
  have hB' := polyDecodable_list polyDecodable_bool
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list hB) (polyCanonical_prod hB polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list hB') (polyDecodable_prod hB' polyDecodable_nat))
    hB hB' (P := fun i => WellFormed i ∧ DecodingOfLinearCodesFeasible i) ?_ polyCheck ?_
    (Polynomial.C 3 * Polynomial.X) ?_
  · intro x
    cases h : bitDecode (α := DecodingOfLinearCodesInstance) x <;> simp [finiteFieldSubsetSumDec, h]
  · intro i mask h
    have hm : mask.length = i.1.length := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    let b : Fin i.1.length → Bool := fun k => mask.get (k.cast hm.symm)
    have hb : List.ofFn b = mask := (List.ofFn_congr hm mask.get).symm.trans (List.ofFn_get mask)
    rw [← hb, check_ofFn] at h
    exact ⟨h.1, fun k => zb (b k), h.2⟩
  · rintro i ⟨hw, x, hx, he⟩
    let b := fun k => decide (x k ≠ 0)
    have hb : (fun k => zb (b k)) = x := by
      funext k
      unfold b
      generalize x k = a
      revert a
      decide
    refine ⟨List.ofFn b, (check_ofFn i b).mpr ?_, ?_⟩
    · rw [hb]
      exact ⟨hw, hx, he⟩
    · rw [length_bitEncode_bits, List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      exact Nat.mul_le_mul_left _ ((PolyRaw.length_le_encode_list i.1).trans
        (PolyRaw.length_encode_fst_le i))

end MetaMathlibExt.Complexity.NPComplete.FiniteFieldSubsetSum
