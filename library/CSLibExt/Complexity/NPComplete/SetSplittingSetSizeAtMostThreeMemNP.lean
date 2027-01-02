/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SetSplittingSetSizeAtMostThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# SET SPLITTING with sets of size at most 3 belongs to NP

A certificate is a list `L` of natural numbers, read as the part `S₁ = {e : e ∈ L}`. The check
`check i L` asks that every set of the instance has at most three entries, no repeated entry and
only entries below `n`, that every entry of `L` is below `n`, and that every set has an entry in
`L` and an entry outside `L`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with the
  splitting part `{e : e ∈ L}`, and a well-formed instance with a splitting part `S₁` passes the
  certificate that lists, set by set, the entries lying in `S₁`, which has at most `(|x| + 1)²`
  bits on an encoding `x` (`length_certificateOf_le`).
* `checkPoly` uses `DecodedInputTests` to check the certificate in polynomial time on every
  encoding of the instance and certificate.
* `setSplittingSetSizeAtMostThree_mem_NP`: SET SPLITTING with sets of size at most 3 belongs to
  NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetSplittingSetSizeAtMostThree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open DecodedInputTests
open SetSplitting (SetSplittingInstance SetSplittingFeasible)

/-! ### The check on decoded instances -/

/-- The certificate: the entries of the part `S₁`. -/
private abbrev Certificate := List ℕ

/-- A set `s` has at most three entries, no repeated entry and only entries below `n`, and it has
an entry in the certificate `L` and an entry outside it. -/
private def setOk (n : ℕ) (L : Certificate) (s : List ℕ) : Bool :=
  !decide (3 < s.length) && decide s.Nodup && s.all (fun e => decide (e < n)) &&
    s.any L.contains && s.any fun e => !L.contains e

/-- The check of a certificate against a decoded instance. -/
private def check (i : SetSplittingInstance) (L : Certificate) : Bool :=
  i.2.all (setOk i.1 L) && L.all fun e => decide (e < i.1)

/-- **Soundness.** A passing certificate gives a well-formed instance with a splitting part. -/
private theorem check_sound {i : SetSplittingInstance} {L : Certificate}
    (h : check i L = true) : WellFormed i ∧ SetSplittingFeasible i := by
  obtain ⟨n, C⟩ := i
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hC, hL⟩ := h
  have hs : ∀ s ∈ C, s.length ≤ 3 ∧ s.Nodup ∧ (∀ e ∈ s, e < n) ∧ (∃ e ∈ s, e ∈ L) ∧
      ∃ e ∈ s, e ∉ L := by
    intro s hsC
    have h := hC s hsC
    simp only [setOk, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      decide_eq_true_eq, not_lt, List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨hlen, hd⟩, hlt⟩, x, hx, hxL⟩, z, hz, hzL⟩ := h
    exact ⟨hlen, hd, hlt, ⟨x, hx, hxL⟩, z, hz, hzL⟩
  refine ⟨⟨fun s hsC => ⟨(hs s hsC).2.1, (hs s hsC).2.2.1⟩, fun s hsC => (hs s hsC).1⟩,
    L.toFinset, fun v hv => hL v (List.mem_toFinset.mp hv), fun s hsC => ?_⟩
  obtain ⟨-, -, -, ⟨x, hx, hxL⟩, y, hy, hyL⟩ := hs s hsC
  exact ⟨⟨x, hx, List.mem_toFinset.mpr hxL⟩, y, hy, fun h => hyL (List.mem_toFinset.mp h)⟩

/-- The certificate of a part `S`: the entries of the sets `C` that lie in `S`, set by set. -/
private def certificateOf (C : List (List ℕ)) (S : Finset ℕ) : Certificate :=
  C.flatten.filter fun e => decide (e ∈ S)

private theorem mem_certificateOf {C : List (List ℕ)} {S : Finset ℕ} {e : ℕ} :
    e ∈ certificateOf C S ↔ (∃ s ∈ C, e ∈ s) ∧ e ∈ S := by
  simp only [certificateOf, List.mem_filter, List.mem_flatten, decide_eq_true_eq]

/-- **Completeness.** A well-formed instance with a splitting part `S` passes the certificate of
`S`. -/
private theorem check_complete {i : SetSplittingInstance} (hw : WellFormed i) {S : Finset ℕ}
    (hS : ∀ v ∈ S, v < i.1) (hsplit : ∀ s ∈ i.2, (∃ x ∈ s, x ∈ S) ∧ ∃ y ∈ s, y ∉ S) :
    check i (certificateOf i.2 S) = true := by
  obtain ⟨n, C⟩ := i
  obtain ⟨hwf, hlen⟩ := hw
  dsimp only at hS hsplit hwf hlen ⊢
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun s hsC => ?_, fun e he => hS e (mem_certificateOf.1 he).2⟩
  obtain ⟨hnd, hlt⟩ := hwf s hsC
  obtain ⟨⟨x, hx, hxS⟩, y, hy, hyS⟩ := hsplit s hsC
  have hl := hlen s hsC
  simp only [setOk, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    decide_eq_true_eq, not_lt, List.all_eq_true, List.any_eq_true, List.contains_iff_mem]
  exact ⟨⟨⟨⟨hl, hnd⟩, hlt⟩, x, hx, mem_certificateOf.2 ⟨⟨s, hsC, hx⟩, hxS⟩⟩, y, hy,
    fun h => hyS (mem_certificateOf.1 h).2⟩

private theorem checkPoly : Checks (fun z : SetSplittingInstance × Certificate =>
    check z.1 z.2 = true) := by
  have h : Reads (fun z : SetSplittingInstance × Certificate => z) := Reads.self
  simp only [check, setOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, not_lt, List.contains_iff_mem,
    and_assoc]
  apply Checks.and
  · apply Checks.all h.fst.snd
    have hs := (Reads.self (α := (SetSplittingInstance × Certificate) × List ℕ)).snd
    apply Checks.and (Checks.lengthLe hs (Reads.const 3))
    apply Checks.and
    · obtain ⟨_, hp, hd⟩ := hs
      exact ⟨_, BanksWinner.polyNodupNat hp, fun hx => by simp [hd hx]⟩
    apply Checks.and
    · apply Checks.all hs
      exact Checks.lt Reads.self.snd h.fst.fst.lift.lift
    apply Checks.and
    · apply Checks.any hs
      exact Checks.mem Reads.self.snd h.snd.lift.lift
    · apply Checks.any hs
      exact (Checks.mem Reads.self.snd h.snd.lift.lift).not
  · apply Checks.all h.snd
    exact Checks.lt Reads.self.snd h.fst.fst.lift

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of a part whose elements lie below `n` is at
most `(|x| + 1)²` bits long on an encoding `x` of the instance. -/
private theorem length_certificateOf_le {x : List Bool} {i : SetSplittingInstance}
    (hx : bitDecode x = some i) {S : Finset ℕ} (hS : ∀ v ∈ S, v < i.1) :
    (bitEncode (certificateOf i.2 S)).length ≤ (x.length + 1) ^ 2 := by
  obtain ⟨n, C⟩ := i
  obtain ⟨Np, Cp, rfl, hNp, hCp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hS ⊢
  have hcount : (certificateOf C S).length ≤ Cp.length :=
    calc (certificateOf C S).length ≤ C.flatten.length := List.length_filter_le _ _
      _ = (C.map List.length).sum := List.length_flatten
      _ ≤ Cp.length := sum_le_of_decode List.length
          (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hCp
  have hsn := Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, en] at hsn
  have hsize : ∀ e ∈ certificateOf C S, e.size ≤ n.size := fun e he =>
    Nat.size_le_size (hS e (mem_certificateOf.1 he).2).le
  have hl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ _ hsize
  have h₁ : (certificateOf C S).length * (2 * n.size + 1) ≤ Cp.length * (2 * Np.length + 3) :=
    Nat.mul_le_mul hcount (by omega)
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **SET SPLITTING belongs to NP for sets of size at most 3.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem setSplittingSetSizeAtMostThree_mem_NP :
    setSplittingSetSizeAtMostThreeDec ∈ Cslib.Complexity.NP := by
  have hc := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable SetSplittingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list hc)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ SetSplittingFeasible i)
    (check := fun i c => check i c = true) hi hc ((Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ => check_sound) ?_
  · cases hx : bitDecode (α := SetSplittingInstance) x <;>
      simp [setSplittingSetSizeAtMostThreeDec, hx]
  · rintro x i hx ⟨hw, S, hS, hsplit⟩
    exact ⟨certificateOf i.2 S, check_complete hw hS hsplit,
      by simpa using length_certificateOf_le hx hS⟩

end MetaMathlibExt.Complexity.NPComplete.SetSplittingSetSizeAtMostThree
