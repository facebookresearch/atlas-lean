/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumDistanceBinaryLinearCodeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# MINIMUM DISTANCE OF A BINARY LINEAR CODE belongs to NP

A certificate for an instance with rows $a_0, \dots, a_{n-1}$, vector `y` of `m` bits and bound
`K` is a mask of bits. It selects the rows `r < n` whose bit is present and true, and so gives
the vector $x \in \{0, 1\}^n$ with $x_r = 1$ exactly for the selected rows. The check `check i M`
asks that

* the instance is well formed: every row has `m` entries, `y` is zero and `K` is positive;
* the mask selects at least one row and at most `K` rows;
* for each column `j < m`, the number of selected rows with a true entry in column `j` is even,
  so that $\sum_r x_r a_{r, j} = 0$ modulo 2.

The lemma `check_iff` shows that the check passes exactly when the instance is well formed and
$x$ is nonzero, has at most `K` entries equal to 1 and satisfies $x A = 0$ modulo 2, where `A` is
the matrix with the rows $a_0, \dots, a_{n-1}$. The mask built from such an $x$ has `n` bits, so a
yes-instance whose canonical encoding has `L` bits has an accepted certificate of encoded length
at most `3 L`. Since the check is polynomial-time, the problem belongs to NP
(`minimumDistanceBinaryLinearCode_mem_NP`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDistanceBinaryLinearCode

open Matrix
open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes (coeffMatrix)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- The rows below `n` that the mask `M` selects; missing bits count as false. -/
private def selected (n : ℕ) (M : List Bool) : List ℕ :=
  (List.range n).filter fun r => M.getD r false

/-- The check of a mask against a decoded instance. -/
private def check (i : MinimumDistanceBinaryLinearCodeInstance) (M : List Bool) : Bool :=
  i.1.all (fun row => decide (row.length = i.2.1.length)) && decide (0 < i.2.2) &&
    i.2.1.all (fun b => !b) && decide (0 < (selected i.1.length M).length) &&
    decide ((selected i.1.length M).length ≤ i.2.2) &&
    (List.range i.2.1.length).all fun c =>
      decide (((selected i.1.length M).filter fun r =>
        (i.1.getD r []).getD c false).length % 2 = 0)

/-- The vector with the entry `1` at the positions where the bit of `M` is present and true. -/
private def maskVec (n : ℕ) (M : List Bool) : Fin n → ZMod 2 :=
  fun r => if M.getD r false then 1 else 0

private theorem length_filter_range (n : ℕ) (q : ℕ → Bool) :
    ((List.range n).filter q).length = ∑ r : Fin n, if q r then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Fin.sum_univ_castSucc]
    cases h : q n <;> simp [h]

private theorem length_selected (n : ℕ) (M : List Bool) :
    (selected n M).length = hammingNorm (maskVec n M) := by
  rw [selected, length_filter_range, hammingNorm, Finset.card_filter]
  simp [maskVec]

private theorem check_iff (i : MinimumDistanceBinaryLinearCodeInstance) (M : List Bool) :
    check i M = true ↔ WellFormed i ∧ maskVec i.1.length M ≠ 0 ∧
      hammingNorm (maskVec i.1.length M) ≤ i.2.2 ∧
      maskVec i.1.length M ᵥ* coeffMatrix i = 0 := by
  have hcol (c : Fin i.2.1.length) : ((selected i.1.length M).filter fun r =>
      (i.1.getD r []).getD c false).length % 2 = 0 ↔
        (maskVec i.1.length M ᵥ* coeffMatrix i) c = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, selected, List.filter_filter,
      length_filter_range]
    simp [Matrix.vecMul, dotProduct, coeffMatrix, maskVec, ← ite_and, and_comm]
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true', length_selected, hammingNorm_pos_iff, WellFormed,
    DecodingOfLinearCodes.WellFormed, and_assoc, funext_iff (g := (0 : Fin _ → ZMod 2)),
    Fin.forall_iff, ← hcol, Pi.zero_apply]

attribute [local fun_prop] PolyRaw.le BinaryNatGcd.mod2

private theorem polyCheck : PolyRaw fun z : MinimumDistanceBinaryLinearCodeInstance × List Bool =>
    check z.1 z.2 := by
  unfold check selected
  fun_prop

/-- **MINIMUM DISTANCE OF A BINARY LINEAR CODE belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumDistanceBinaryLinearCode_mem_NP :
    minimumDistanceBinaryLinearCodeDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_bool
  have hd := polyDecodable_list polyDecodable_bool
  refine mem_NP_of_polyRaw
    (P := fun i : MinimumDistanceBinaryLinearCodeInstance =>
      WellFormed i ∧ MinimumDistanceBinaryLinearCodeFeasible i)
    (polyCanonical_prod (polyCanonical_list hc) (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_prod hd polyDecodable_nat))
    hc hd (fun x => ?_) polyCheck
    (fun i M h => ((check_iff i M).mp h).imp_right fun h => ⟨_, h⟩) (3 * Polynomial.X) ?_
  · cases hx : bitDecode (α := MinimumDistanceBinaryLinearCodeInstance) x <;>
      simp [minimumDistanceBinaryLinearCodeDec, hx]
  · rintro i ⟨hw, x, hx⟩
    have hv : maskVec i.1.length (List.ofFn fun r => decide (x r ≠ 0)) = x := by
      funext r
      have h01 : ∀ z : ZMod 2, (if z ≠ 0 then 1 else 0) = z := by decide
      simpa [maskVec, List.getD_eq_getElem?_getD] using h01 (x r)
    refine ⟨List.ofFn fun r => decide (x r ≠ 0), (check_iff i _).mpr ⟨hw, hv.symm ▸ hx⟩, ?_⟩
    have hn := PolyRaw.length_le_encode_list i.1
    have hi := PolyRaw.length_encode_fst_le i
    simp only [length_bitEncode_bits, List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega

end MetaMathlibExt.Complexity.NPComplete.MinimumDistanceBinaryLinearCode
