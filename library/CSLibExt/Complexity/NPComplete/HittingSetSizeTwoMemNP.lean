/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HittingSetSizeTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests

/-!
# HITTING SET with subsets of size at most 2 belongs to NP

A certificate is a list `L` of natural numbers. The check `check i L` asks that the instance
`(n, C, K)` is well formed (`0 < K ≤ n`, and each subset in `C` has at most two entries, each
below `n`, and two different entries when it has two), that `L` has at most `K` entries, and that
each subset in `C` has an entry that `L` lists. Elements are only compared, never enumerated, so
the certificate stays short when `n` and `K` are large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  hitting set of at most `K` elements, the elements of `{0, …, n - 1}` that `L` lists; and a
  well-formed instance with a hitting set `S'` of at most `K` elements passes the certificate that
  lists, without repetition, the entries of the subsets in `C` that lie in `S'`, which has at most
  `(|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le_of_decode`).
* `checkPoly`: bounded quantifiers test the subsets and their intersections with `L`. Two
  indexed lookups check that the entries of a two-element list differ.
* `hittingSetSizeTwo_mem_NP`: HITTING SET with subsets of size at most 2 belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests
open HittingSet (HittingSetInstance HittingSetFeasible)

/-! ### The check on decoded instances -/

/-- A subset `c` with at most two entries, each below `n`, and two different entries when it has
two. -/
private def subsetOk (n : ℕ) (c : List ℕ) : Bool :=
  !decide (2 < c.length) && c.all (fun e => decide (e < n)) &&
    (!decide (1 < c.length) || !decide (c.getD 0 0 = c.getD 1 0))

/-- The check of a certificate `L` against a decoded instance `(n, C, K)`. -/
private def check (i : HittingSetInstance) (L : List ℕ) : Bool :=
  decide (0 < i.2.2) && !decide (i.1 < i.2.2) && i.2.1.all (subsetOk i.1) &&
    !decide (i.2.2 < L.length) && i.2.1.all fun c => c.any fun e => L.any fun y => decide (y = e)

private theorem subsetOk_iff (n : ℕ) (c : List ℕ) :
    subsetOk n c = true ↔ c.length ≤ 2 ∧ (∀ e ∈ c, e < n) ∧ c.Nodup := by
  match c with
  | [] => simp [subsetOk]
  | [a] => simp [subsetOk]
  | [a, b] => simp [subsetOk, and_assoc]
  | a :: b :: d :: l => simp [subsetOk]

/-- **Soundness.** A passing certificate gives a well-formed instance with a hitting set of at
most `K` elements. -/
private theorem check_sound {i : HittingSetInstance} {L : List ℕ} (h : check i L = true) :
    WellFormed i ∧ HittingSetFeasible i := by
  obtain ⟨n, C, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hK, hKn⟩, hC⟩, hL⟩, hhit⟩ := h
  have hsub := fun c hc => (subsetOk_iff n c).mp (hC c hc)
  refine ⟨⟨⟨fun c hc => ⟨(hsub c hc).2.2, (hsub c hc).2.1⟩, hK, by dsimp only; omega⟩,
    fun c hc => (hsub c hc).1⟩, Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ L, ?_, ?_⟩
  · calc (Finset.univ.filter fun x : Fin n => (x : ℕ) ∈ L).card ≤ L.toFinset.card :=
          Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx)
            Fin.val_injective.injOn
      _ ≤ L.length := List.toFinset_card_le L
      _ ≤ K := by omega
  · intro c hc
    obtain ⟨e, he, y, hy, rfl⟩ := hhit c hc
    exact ⟨⟨y, (hsub c hc).2.1 y he⟩, by simpa using hy, he⟩

/-- The certificate of a hitting set `T`: the entries of the subsets in `C` that lie in `T`,
without repetition. -/
private def certificateOf (C : List (List ℕ)) (T : Finset ℕ) : List ℕ :=
  (C.flatten.filter (· ∈ T)).dedup

private theorem mem_certificateOf {C : List (List ℕ)} {T : Finset ℕ} {y : ℕ} :
    y ∈ certificateOf C T ↔ y ∈ C.flatten ∧ y ∈ T := by
  simp only [certificateOf, List.mem_dedup, List.mem_filter, decide_eq_true_eq]

/-- **Completeness.** A well-formed instance with a hitting set of at most `K` elements passes the
certificate of that hitting set. -/
private theorem check_complete {i : HittingSetInstance} (hw : WellFormed i)
    {S : Finset (Fin i.1)} (hS : S.card ≤ i.2.2) (hhit : ∀ c ∈ i.2.1, ∃ x ∈ S, (x : ℕ) ∈ c) :
    check i (certificateOf i.2.1 (S.map Fin.valEmbedding)) = true := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨⟨hC, hK, hKn⟩, h2⟩ := hw
  dsimp only at S hS hhit hC hK hKn h2 ⊢
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, not_lt]
  refine ⟨⟨⟨⟨hK, hKn⟩, fun c hc => (subsetOk_iff n c).mpr ⟨h2 c hc, (hC c hc).2, (hC c hc).1⟩⟩,
    ?_⟩, ?_⟩
  · calc (certificateOf C (S.map Fin.valEmbedding)).length
        = (certificateOf C (S.map Fin.valEmbedding)).toFinset.card :=
          (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
      _ ≤ (S.map Fin.valEmbedding).card :=
          Finset.card_le_card fun y hy => (mem_certificateOf.mp (List.mem_toFinset.mp hy)).2
      _ = S.card := Finset.card_map _
      _ ≤ K := hS
  · intro c hc
    obtain ⟨x, hx, hxc⟩ := hhit c hc
    exact ⟨x, hxc, x, mem_certificateOf.mpr ⟨List.mem_flatten.mpr ⟨c, hc, hxc⟩,
      Finset.mem_map_of_mem _ hx⟩, rfl⟩

/-! ### Polynomial-time check -/

private theorem checkPoly :
    Checks (fun z : HittingSetInstance × List ℕ => check z.1 z.2 = true) := by
  have h : Reads (fun z : HittingSetInstance × List ℕ => z) := Reads.self
  have hn := h.fst.fst
  have hC := h.fst.snd.fst
  have hK := h.fst.snd.snd
  simp only [check, subsetOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, not_lt,
    and_assoc]
  apply Checks.and (Checks.lt (Reads.const 0) hK)
  apply Checks.and (Decoded.Reads.le hK hn)
  apply Checks.and
  · apply Checks.all hC
    apply Checks.and (Checks.lengthLe Reads.self.snd (Reads.const 2))
    apply Checks.and
    · apply Checks.all Reads.self.snd
      exact Checks.lt Reads.self.snd hn.lift.lift
    · apply Checks.or (Checks.lengthLe Reads.self.snd (Reads.const 1))
      exact (Checks.eq (Decoded.source.right.getD (Decoded.fixed 0) 0)
        (Decoded.source.right.getD (Decoded.fixed 1) 0)).not
  apply Checks.and (Checks.lengthLe h.snd hK)
  apply Checks.all hC
  apply Checks.any Reads.self.snd
  simp only [exists_eq_right]
  exact Checks.mem Reads.self.snd h.snd.lift.lift

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of a set `T` against a well-formed instance is
at most `(|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool} {i : HittingSetInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (T : Finset ℕ) :
    (bitEncode (certificateOf i.2.1 T)).length ≤ (x.length + 1) ^ 2 := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨Np, r, rfl, hNp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Cp, Kp, rfl, hCp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hw ⊢
  have hcount : (certificateOf C T).length ≤ Cp.length :=
    calc (certificateOf C T).length ≤ C.flatten.length :=
          ((List.dedup_sublist _).trans List.filter_sublist).length_le
      _ = (C.map List.length).sum := List.length_flatten
      _ ≤ Cp.length := sum_le_of_decode List.length
          (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hCp
  have hl := Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le
    (l := certificateOf C T) (m := n.size) fun y hy => by
      obtain ⟨c, hc, hyc⟩ := List.mem_flatten.mp (mem_certificateOf.mp hy).1
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le_size ((hw.1.1 c hc).2 y hyc).le
  have hsn : n.size ≤ Np.length + 1 := by
    rw [← en, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  refine hl.trans ?_
  simp only [List.length_append, length_delimit, sq]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **HITTING SET with subsets of size at most 2 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hittingSetSizeTwo_mem_NP :
    hittingSetSizeTwoDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hc := polyDecodable_list hn
  have hi : PolyDecodable HittingSetInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hc) hn)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ HittingSetFeasible i)
    (check := fun i c => check i c = true) hi hc ((Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) ?_
  · cases hx : bitDecode (α := HittingSetInstance) x <;> simp [hittingSetSizeTwoDec, hx]
  · rintro x i hx ⟨hw, S, hS, hhit⟩
    refine ⟨_, check_complete hw hS hhit, ?_⟩
    simpa using length_certificateOf_le_of_decode hx hw (S.map Fin.valEmbedding)

end MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo
