/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LatinSquareCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Perm.Subperm

/-!
# Latin square completion belongs to NP

The witness consists of a list of indices and the completed grid. Rather than loop up to a
binary input `n`, the verifier scans the supplied list, checking that it contains zero and is
closed under successor below `n`. This covers every index even if the list is unordered or
contains duplicates. For each `j < n` the symbol `j + 1` must occur in every row and column;
since each line has length `n`, these tests suffice for permutation. The same loops check that
the completion preserves the given entries.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

private abbrev Grid := List (List ℕ)
private abbrev Bits := List Bool

/-! ### What the verifier checks -/

private def Valid (i : LatinSquareCompletionInstance) (J : List ℕ) (C : Grid) : Prop :=
  WellFormed i ∧ C.length = i.1 ∧ (∀ row ∈ C, row.length = i.1) ∧ 0 ∈ J ∧
    ∀ j ∈ J, j < i.1 → j + 1 ∈ J ∧ (∀ row ∈ C, j + 1 ∈ row) ∧
      ∀ c ∈ J, c < i.1 → (∃ row ∈ C, j + 1 = row.getD c 0) ∧
        ((i.2.getD j []).getD c 0 = 0 ∨ (i.2.getD j []).getD c 0 = (C.getD j []).getD c 0)

private theorem perm_symbols {n : ℕ} {line : List ℕ} (hl : line.length = n)
    (h : ∀ j < n, j + 1 ∈ line) : line.Perm ((List.range n).map (· + 1)) := by
  have hd : ((List.range n).map (· + 1)).Nodup := List.nodup_range.map Nat.succ_injective
  refine ((hd.subperm fun a ha => ?_).perm_of_length_le (by simp [hl])).symm
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  exact h j (List.mem_range.mp hj)

private theorem valid_sound {i : LatinSquareCompletionInstance} {J : List ℕ} {C : Grid}
    (h : Valid i J C) : WellFormed i ∧ LatinSquareCompletionFeasible i := by
  obtain ⟨hw, hl, hr, h0, hstep⟩ := h
  have cover (j : ℕ) (hj : j < i.1) : j ∈ J := by
    induction j with
    | zero => exact h0
    | succ j ih => exact (hstep j (ih (by omega)) (by omega)).1
  refine ⟨hw, C, hl, hr, ?_, ?_, ?_⟩
  · intro r hrc c hc
    exact ((hstep r (cover r hrc) hrc).2.2 c (cover c hc) hc).2
  · intro r hrc
    have hm : C.getD r [] ∈ C := by
      rw [List.getD_eq_getElem _ _ (show r < C.length by omega)]
      exact List.getElem_mem _
    exact perm_symbols (hr _ hm) fun j hj => (hstep j (cover j hj) hj).2.1 _ hm
  · intro c hc
    refine perm_symbols (by simp) fun j hj => ?_
    obtain ⟨row, hrow, he⟩ := ((hstep j (cover j hj) hj).2.2 c (cover c hc) hc).1
    obtain ⟨r, hrc, rfl⟩ := List.mem_iff_getElem.mp hrow
    refine List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), ?_⟩
    rw [List.getD_eq_getElem _ _ hrc]
    exact he.symm

private theorem valid_complete {i : LatinSquareCompletionInstance} (hw : WellFormed i)
    (hf : LatinSquareCompletionFeasible i) : ∃ C, Valid i (List.range (i.1 + 1)) C := by
  obtain ⟨C, hl, hr, hagree, hrows, hcols⟩ := hf
  refine ⟨C, hw, hl, hr, List.mem_range.mpr (by omega), fun j _ hj =>
    ⟨List.mem_range.mpr (by omega), ?_, fun c _ hc => ⟨?_, hagree j hj c hc⟩⟩⟩
  · intro row hm
    obtain ⟨r, hrc, rfl⟩ := List.mem_iff_getElem.mp hm
    have hp := hrows r (by omega)
    rw [List.getD_eq_getElem _ _ hrc] at hp
    exact hp.mem_iff.mpr (List.mem_map_of_mem (List.mem_range.mpr hj))
  · have hm := (hcols c hc).mem_iff.mpr (List.mem_map_of_mem (List.mem_range.mpr hj))
    obtain ⟨r, hrc, he⟩ := List.mem_map.mp hm
    refine ⟨C.getD r [], ?_, he.symm⟩
    rw [List.getD_eq_getElem _ _ (show r < C.length by simpa [hl] using List.mem_range.mp hrc)]
    exact List.getElem_mem _

/-! ### Polynomial-time checks on decoded grids -/

-- The executable test cases use the same predicate as the membership proof.
private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := LatinSquareCompletionInstance) q.1, bitDecode (α := List ℕ × Grid) q.2 with
  | some i, some (J, C) => @decide (Valid i J C) (by unfold Valid WellFormed; infer_instance)
  | _, _ => false

private theorem testValid : Test fun z : LatinSquareCompletionInstance × List ℕ × Grid =>
    Valid z.1 z.2.1 z.2.2 := by
  have z := Readable.input (Γ := LatinSquareCompletionInstance × List ℕ × Grid)
  have n := z.fst.fst
  have G := z.fst.snd
  have J := z.snd.fst
  have C := z.snd.snd
  unfold Valid WellFormed
  refine Test.and ?_ ((Test.eq C.len n).and ?_)
  · refine (Test.lt (.const 0) n).and ((Test.eq G.len n).and (Test.and (Test.all G ?_) ?_))
    · exact Test.eq Readable.input.snd.len n.lift
    · exact Test.all G (Test.all Readable.input.snd (Test.le Readable.input.snd n.lift.lift))
  refine Test.and (Test.all C (Test.eq Readable.input.snd.len n.lift))
    ((Test.mem (.const 0) J).and (Test.all J ?_))
  have j : Readable (fun p : (LatinSquareCompletionInstance × List ℕ × Grid) × ℕ => p.2) :=
    Readable.input.snd
  have symbol := j.add (.const 1)
  refine (Test.lt j n.lift).imp ((Test.mem symbol J.lift).and ?_)
  refine Test.and (Test.all C.lift (Test.mem symbol.lift Readable.input.snd))
    (Test.all J.lift ?_)
  have c : Readable (fun p : ((LatinSquareCompletionInstance × List ℕ × Grid) × ℕ) × ℕ => p.2) :=
    Readable.input.snd
  refine (Test.lt c n.lift.lift).imp (Test.and (Test.ex C.lift.lift ?_) ?_)
  · exact Test.eq symbol.lift.lift (Readable.input.snd.get c.lift 0)
  · have given := (G.lift.get j []).lift.get c 0
    have filled := (C.lift.get j []).lift.get c 0
    exact (Test.eq given (.const 0)).or (Test.eq given filled)

/-! ### The canonical certificate has cubic length -/

private theorem certificate_length {x : Bits} {i : LatinSquareCompletionInstance} {C : Grid}
    (hx : bitDecode x = some i) (h : Valid i (List.range (i.1 + 1)) C) :
    (bitEncode (List.range (i.1 + 1), C)).length ≤ 14 * (x.length + 1) ^ 3 := by
  obtain ⟨hw, hl, hr, -, hstep⟩ := h
  have hn : i.1 ≤ x.length := hw.2.1 ▸ decoded_snd_list_length_le hx
  have hJ := bounded_nat_list_encode_length_le (List.range (i.1 + 1)) (i.1 + 1)
    (by simp) (fun a ha => List.mem_range.mp ha)
  have hC := length_bitEncode_list_le (l := C) (m := (i.1 + 1) * (2 * (i.1 + 1) + 1)) (by
    intro row hm
    apply bounded_nat_list_encode_length_le _ _ (by rw [hr _ hm]; omega)
    have hp := perm_symbols (hr _ hm) fun j hj =>
      (hstep j (List.mem_range.mpr (by omega)) hj).2.1 row hm
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp ha)
    exact Nat.succ_lt_succ (List.mem_range.mp hj))
  rw [hl] at hC
  rw [length_bitEncode_prod]
  calc
    _ ≤ 14 * (i.1 + 1) ^ 3 := by nlinarith [Nat.zero_le (i.1 ^ 3)]
    _ ≤ _ := by gcongr

/-- **LATIN SQUARE COMPLETION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem latinSquareCompletion_mem_NP :
    latinSquareCompletionDec ∈ Cslib.Complexity.NP := by
  have l := polyDecodable_list polyDecodable_nat
  have grid := polyDecodable_list l
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ LatinSquareCompletionFeasible i)
    (check := fun i c => Valid i c.1 c.2)
    (polyDecodable_prod polyDecodable_nat grid) (polyDecodable_prod l grid)
    (Polynomial.C 14 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    testValid (fun _ _ h => valid_sound h) (fun x i hx hg => ?_)
  · cases hd : bitDecode (α := LatinSquareCompletionInstance) x <;>
      simp [latinSquareCompletionDec, hd]
  · obtain ⟨C, hv⟩ := valid_complete hg.1 hg.2
    exact ⟨(List.range (i.1 + 1), C), hv, by simpa using certificate_length hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion
