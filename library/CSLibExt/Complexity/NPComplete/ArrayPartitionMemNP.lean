/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ArrayPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Interval.Set.Monotone

/-!
# ARRAY PARTITION belongs to NP

This module proves `arrayPartition_mem_NP`. An instance `(A, p, K)` is an `n × n` array `A` of
natural numbers, a positive number `p` of parts and a bound `K`. It is a yes-instance when dividers
`0 = h₀ < h₁ < ⋯ < h_p = n` of the rows and `0 = v₀ < v₁ < ⋯ < v_p = n` of the columns cut `A`
into `p²` blocks whose sums are all at most `K`.

The verifier takes just the two divider lists. It checks the shape of the array, positivity of
`p` and the divider conditions, then sums the entries of each block. It enumerates positions
using list lengths, not the binary values of `p` or the dividers. A yes-instance of canonical
encoded length `L` has an accepted pair of divider lists of encoded length at most `10 (L + 1)²`.
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` handles decoding and canonicalization.

Source: derived here.
-/

/- Credits for the raw routines replaced by `mem_NP_of_polyRaw`. The private names below refer
to the original declarations in the cited modules. The following notes credit helpers from
`CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership` (whose `normList` follows
`CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`) and
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`; each one names its source.
-/
-- The private `decodeNat_eq_of_decode` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-- Normalize every framed binary payload of a raw list. Copy of the private `normList` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`, which follows the private
-- `normList` of `CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`.
-- The private `polyNormList` of `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
-- Adapted from the private `normList_frames` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
-- Adapted from the private `verify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: the instance and the certificate
-- decode, and the raw check `R` passes.
-- Adapted from the private `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.

public section

namespace MetaMathlibExt.Complexity.NPComplete.ArrayPartition

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- Dividers increase from `0` to `n`, so the `k`-th lies in `[k, n]`.
private theorem dividers_bounds {n p : ℕ} {d : List ℕ} (hd : IsDividers n p d) {k : ℕ}
    (hk : k ≤ p) : k ≤ d.getD k 0 ∧ d.getD k 0 ≤ n := by
  have hm : StrictMonoOn (fun j => d.getD j 0) (Set.Iic p) :=
    strictMonoOn_Iic_of_lt_succ hd.2.2.2
  exact ⟨hm.Iic_id_le k hk, (hm.monotoneOn hk (Set.mem_Iic.mpr le_rfl) hk).trans_eq hd.2.2.1⟩

-- Enumerate the adjacent pairs by the length of the supplied list, even for malformed inputs.
private def dividersOk (n p : ℕ) (d : List ℕ) : Bool :=
  decide (d.length = p + 1) && decide (d.getD 0 0 = 0) && decide (d.getD p 0 = n) &&
    (List.range (d.drop 1).length).all fun k => decide (d.getD k 0 < d.getD (k + 1) 0)

private theorem dividersOk_iff {n p : ℕ} {d : List ℕ} :
    dividersOk n p d = true ↔ IsDividers n p d := by
  simp only [dividersOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.length_drop, and_assoc, IsDividers]
  exact and_congr_right fun h => by simp [h]

-- The indices of rows or columns in the `k`-th interval.
private def indices (n : ℕ) (d : List ℕ) (k : ℕ) : List ℕ :=
  (List.range n).filter fun r => decide (d.getD k 0 ≤ r) && decide (r < d.getD (k + 1) 0)

private theorem sum_indices {n p : ℕ} {d : List ℕ} (hd : IsDividers n p d) {k : ℕ} (hk : k < p)
    (f : ℕ → ℕ) : ((indices n d k).map f).sum =
      ∑ r ∈ Finset.Ico (d.getD k 0) (d.getD (k + 1) 0), f r := by
  rw [indices, ← List.sum_toFinset _ (List.nodup_range.filter _)]
  congr 1
  ext r
  have := (dividers_bounds hd (k := k + 1) hk).2
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Finset.mem_Ico]
  omega

private def check (i : ArrayPartitionInstance) (d : List ℕ × List ℕ) : Bool :=
  (i.1.all (fun row => decide (row.length = i.1.length)) && decide (0 < i.2.1)) &&
    (dividersOk i.1.length i.2.1 d.1 && dividersOk i.1.length i.2.1 d.2 &&
      (List.range (d.1.drop 1).length).all fun a =>
        (List.range (d.2.drop 1).length).all fun b =>
          decide (((indices i.1.length d.1 a).map fun r =>
            ((indices i.1.length d.2 b).map fun c => entry i.1 r c).sum).sum ≤ i.2.2))

private theorem check_iff {i : ArrayPartitionInstance} {h v : List ℕ} :
    check i (h, v) = true ↔ WellFormed i ∧ IsDividers i.1.length i.2.1 h ∧
      IsDividers i.1.length i.2.1 v ∧ ∀ a < i.2.1, ∀ b < i.2.1, blockSum i.1 h v a b ≤ i.2.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    dividersOk_iff, List.mem_range, List.length_drop, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hh =>
    and_congr_right fun hv => ?_
  simp only [hh.1, hv.1, Nat.add_sub_cancel]
  refine forall_congr' fun a => forall_congr' fun ha =>
    forall_congr' fun b => forall_congr' fun hb => ?_
  simp_rw [sum_indices hh ha, sum_indices hv hb, blockSum]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun z : ArrayPartitionInstance × List ℕ × List ℕ =>
    check z.1 z.2) := by
  unfold check dividersOk indices entry
  fun_prop

/-- **ARRAY PARTITION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem arrayPartition_mem_NP : arrayPartitionDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list hc)
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list hd)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyCanonical_prod hc hc) (polyDecodable_prod hd hd)
    (P := fun i => WellFormed i ∧ ArrayPartitionFeasible i) (fun x => ?_) polyCheck ?_
    (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) ?_
  · cases hx : bitDecode (α := ArrayPartitionInstance) x <;> simp [arrayPartitionDec, hx]
  · rintro i ⟨h, v⟩ hcheck
    obtain ⟨hw, hdiv⟩ := check_iff.mp hcheck
    exact ⟨hw, h, v, hdiv⟩
  · rintro i ⟨hw, h, v, hh, hv, hblocks⟩
    refine ⟨(h, v), check_iff.mpr ⟨hw, hh, hv, hblocks⟩, ?_⟩
    have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    set L := (bitEncode i).length
    have hlen (d : List ℕ) (hdiv : IsDividers i.1.length i.2.1 d) :
        (bitEncode d).length ≤ (L + 1) * (2 * (L + 1) + 1) := by
      have hp := (dividers_bounds hdiv le_rfl).1.trans (dividers_bounds hdiv le_rfl).2
      refine bounded_nat_list_encode_length_le d (L + 1) (by rw [hdiv.1]; omega) fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [← List.getD_eq_getElem _ 0 hk]
      exact Nat.lt_succ_of_le ((dividers_bounds hdiv (by rw [hdiv.1] at hk; omega)).2.trans hn)
    rw [PolyRaw.length_encode_prod]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    nlinarith [hlen h hh, hlen v hv]

end MetaMathlibExt.Complexity.NPComplete.ArrayPartition
