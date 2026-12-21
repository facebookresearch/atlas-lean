/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SetPackingDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# SET PACKING belongs to NP

This module proves `setPacking_mem_NP`: the decision problem `setPackingDec` belongs to
`Cslib.Complexity.NP`.

A certificate is a list `c` of indices into the list `C` of subsets. The check asks that the
instance is well formed, that the indices are distinct and below the length of `C`, that there
are at least `K` of them, and that for any two different indices `a` and `b` the subsets `C[a]`
and `C[b]` are disjoint and not both empty. A passing certificate gives the packing that lists,
in order, the subsets of `C` at the chosen indices. Conversely, a packing is a sublist of `C`, so
it is read off `C` at a strictly increasing list of indices, which is a certificate no longer than
`C`.

The verifier reads the check on raw bit strings with the polynomial-time loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`; distinctness of entries is the frame-multiplicity
test `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on normalized entries, and the
bound `K` is compared with the number of indices by `frameLt`.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), p. 221, problem [SP3] SET PACKING.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SetPacking

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyPair polyBlocks)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- Two indices `a` and `b` of `C` are equal, or the subsets at them are disjoint and not both
empty. -/
private def pairOk (C : List (List ℕ)) (a b : ℕ) : Bool :=
  decide (a = b ∨ ((∀ e ∈ C.getD a [], e ∉ C.getD b []) ∧ (C.getD a [] ≠ [] ∨ C.getD b [] ≠ [])))

/-- The check of a certificate `c` against a decoded instance. -/
private def check (i : SetPackingInstance) (c : List ℕ) : Bool :=
  i.2.1.all (fun s => decide s.Nodup) && i.2.1.all (fun s => s.all fun e => decide (e < i.1)) &&
    decide c.Nodup && c.all (fun a => decide (a < i.2.1.length)) &&
      decide (i.2.2 < c.length + 1) && c.all fun a => c.all fun b => pairOk i.2.1 a b

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : SetPackingInstance} {c : List ℕ} (h : check i c = true) :
    WellFormed i ∧ SetPackingFeasible i := by
  obtain ⟨n, C, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hnd, hlt⟩, hcn⟩, hcl⟩, hK⟩, hp⟩ := h
  dsimp only [WellFormed, SetPackingFeasible]
  refine ⟨fun s hs => ⟨hnd s hs, hlt s hs⟩, ?_⟩
  have hLlt : ((List.finRange C.length).filter fun j => decide (j.val ∈ c)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hmemL : ∀ j, j ∈ (List.finRange C.length).filter (fun j => decide (j.val ∈ c)) ↔
      j.val ∈ c := by
    simp [List.mem_filter, List.mem_finRange]
  have hg : ∀ j : Fin C.length, C[j] = C.getD j.val [] := fun j =>
    (List.getD_eq_getElem _ _ j.isLt).symm
  refine ⟨((List.finRange C.length).filter fun j => decide (j.val ∈ c)).map (C[·]),
    List.map_getElem_sublist hLlt, ?_, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (hLlt.imp ne_of_lt)
    intro x hx y hy hxy
    by_contra hne
    have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
    rw [hg, hg] at hxy
    rcases of_decide_eq_true (hp _ ((hmemL x).1 hx) _ ((hmemL y).1 hy)) with h | ⟨hd, hne'⟩
    · exact hv h
    · rcases hne' with h | h
      · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
        exact hd e he (hxy ▸ he)
      · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
        exact hd e (hxy ▸ he) he
  · have hnL : (((List.finRange C.length).filter fun j => decide (j.val ∈ c)).map
        Fin.val).Nodup :=
      List.Nodup.map Fin.val_injective (hLlt.imp ne_of_lt)
    have hperm : (((List.finRange C.length).filter fun j => decide (j.val ∈ c)).map
        Fin.val).Perm c := by
      refine (List.perm_ext_iff_of_nodup hnL hcn).mpr fun a => ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
        exact (hmemL j).1 hj
      · exact List.mem_map.mpr ⟨⟨a, hcl a h⟩, (hmemL _).2 h, rfl⟩
    have hl := hperm.length_eq
    simp only [List.length_map] at hl ⊢
    omega
  · intro s1 hs1 s2 hs2 hne x hx1 hx2
    obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hs1
    obtain ⟨y2, hy2, rfl⟩ := List.mem_map.mp hs2
    rcases of_decide_eq_true (hp _ ((hmemL y1).1 hy1) _ ((hmemL y2).1 hy2)) with h | ⟨hd, -⟩
    · exact hne (by rw [Fin.ext h])
    · rw [hg] at hx1 hx2
      exact hd x hx1 hx2

/-- **Completeness.** A well-formed instance whose packing is read off `C` at a strictly
increasing list `is` of indices passes the certificate listing these indices. -/
private theorem check_complete {i : SetPackingInstance} (hw : WellFormed i)
    {is : List (Fin i.2.1.length)} (hlt : is.Pairwise (· < ·))
    (hnd : (is.map (i.2.1[·])).Nodup) (hK : i.2.2 ≤ (is.map (i.2.1[·])).length)
    (hd : ∀ s1 ∈ is.map (i.2.1[·]), ∀ s2 ∈ is.map (i.2.1[·]), s1 ≠ s2 → ∀ x, x ∈ s1 → x ∉ s2) :
    check i (is.map Fin.val) = true := by
  obtain ⟨n, C, K⟩ := i
  dsimp only [WellFormed] at hw hnd hK hd
  have hg : ∀ j : Fin C.length, C[j] = C.getD j.val [] := fun j =>
    (List.getD_eq_getElem _ _ j.isLt).symm
  have hmap : is.map (C[·]) = (is.map Fin.val).map (fun a => C.getD a []) := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => hg j
  rw [hmap] at hnd hd
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨fun s hs => (hw s hs).1, fun s hs => (hw s hs).2⟩,
    List.Nodup.map Fin.val_injective (hlt.imp ne_of_lt)⟩, ?_⟩, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    exact j.isLt
  · simp only [List.length_map] at hK ⊢
    omega
  · intro a ha b hb
    refine decide_eq_true ?_
    by_cases hab : a = b
    · exact Or.inl hab
    · have hne : C.getD a [] ≠ C.getD b [] := fun h => hab (List.inj_on_of_nodup_map hnd ha hb h)
      refine Or.inr ⟨hd _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) hne, ?_⟩
      by_contra h
      obtain ⟨h1, h2⟩ := not_or.mp h
      exact hne ((not_not.mp h1).trans (not_not.mp h2).symm)

/-! ### Raw decoding helpers -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_nat (p : List Bool) :
    scan natStep natFinish none p = Cslib.Complexity.FramedCNF.normalizeNat p := by
  rw [scan_nat_aux, Cslib.Complexity.FramedCNF.normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

private theorem decode_list_blocks {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem frameMap_norm {F : List Bool} {l : List ℕ}
    (h : bitDecode (α := List ℕ) F = some l) :
    frameMap natStep natFinish none F = ((l.map encodeNat).map delimit).flatten := by
  obtain ⟨bs, rfl, hf⟩ := decode_list_blocks h
  clear h
  rw [frameMap_frames]
  induction hf with
  | nil => rfl
  | cons hb _ ih =>
    rw [List.map_cons, List.flatten_cons, ih, scan_nat,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hb]
    rfl

private theorem countCheck_nodup (ss : List (List Bool)) :
    countCheck false (ss.map delimit).flatten [true, true] = decide ss.Nodup := by
  simp only [countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ ss
    · have := h a ha
      simp only [List.length_cons, List.length_nil, beq_false, Bool.not_eq_true',
        decide_eq_false_iff_not, not_le] at this
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro h a _
    have := h a
    simp only [List.length_cons, List.length_nil, beq_false, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le]
    omega

/-- Normalized entries of a decoded list of naturals have no repeats exactly when the list has
none. -/
private theorem nodup_norm {F : List Bool} {l : List ℕ} (h : bitDecode (α := List ℕ) F = some l) :
    countCheck false (frameMap natStep natFinish none F) [true, true] = decide l.Nodup := by
  rw [frameMap_norm h, countCheck_nodup]
  exact decide_eq_decide.mpr (List.nodup_map_iff
    (Function.LeftInverse.injective decode_encodeNat))

private theorem any_eq_decide_mem (W : List ℕ) (a : ℕ) :
    (W.any fun e => decide (a = e)) = decide (a ∈ W) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, hae⟩
    rw [decide_eq_true_eq] at hae
    exact hae ▸ he
  · intro h
    exact ⟨a, h, decide_eq_true rfl⟩

private theorem frameAt_getD {x j : List Bool} {C : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) x = some C) :
    bitDecode (α := List ℕ) (frameAt j x) = some (C.getD (decodeNat j) []) := by
  by_cases hj : decodeNat j < C.length
  · rw [frameAt_decode h hj, List.getD_eq_getElem _ _ hj]
  · obtain ⟨bs, rfl, hf⟩ := decode_list_blocks h
    have hl := hf.length_eq
    simp only [frameAt, undelimitBlocks_flatten_delimit]
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem isEmpty_of_decode {p : List Bool} {l : List ℕ}
    (h : bitDecode (α := List ℕ) p = some l) : p.isEmpty = l.isEmpty := by
  obtain ⟨bs, rfl, hf⟩ := decode_list_blocks h
  cases hf with
  | nil => rfl
  | cons _ _ =>
    simp only [List.map_cons, List.flatten_cons, List.isEmpty_cons]
    rw [List.isEmpty_eq_false_iff]
    intro he
    have := congrArg List.length he
    simp [length_delimit] at this

private theorem frameLt_cons {w : List Bool} {c : List ℕ} (hw : bitDecode (α := List ℕ) w = some c)
    (k : List Bool) : frameLt k (delimit [] ++ w) = decide (decodeNat k < c.length + 1) := by
  obtain ⟨bs, rfl, hf⟩ := decode_list_blocks hw
  have e : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := rfl
  rw [e, frameLt, undelimitBlocks_flatten_delimit]
  simp [hf.length_eq]

/-! ### The check on raw bit strings -/

/-- A binary natural `e` below the binary natural `s`, read on `delimit s ++ e`. -/
private def ltRaw (s e : List Bool) : Bool := decide (decodeNat e < decodeNat s)

/-- The entry `e` occurs in the list `W`, read on `delimit W ++ e`. -/
private def memRaw (W e : List Bool) : Bool :=
  anyF (fun e e' => decide (decodeNat e = decodeNat e')) e W

/-- The entries of `s` are distinct, read on `delimit c ++ s`. -/
private def nodupRaw (_ s : List Bool) : Bool :=
  countCheck false (frameMap natStep natFinish none s) [true, true]

/-- The entries of `s` are below `n`, read on `delimit n ++ s`. -/
private def subsetLtRaw (n s : List Bool) : Bool := allF ltRaw n s

/-- The index `a` is below the number of subsets, read on `delimit C ++ a`. -/
private def idxLtRaw (C a : List Bool) : Bool := frameLt a C

/-- No entry of `s` occurs in `t`. -/
private def disjRaw (s t : List Bool) : Bool := allF (fun t e => !memRaw t e) t s

/-- The pair test on indices `a` and `b`, read on `delimit (delimit C ++ a) ++ b`. -/
private def pairInner (ctx b : List Bool) : Bool :=
  decide (decodeNat (afterFrame ctx) = decodeNat b) ||
    (disjRaw (frameAt (afterFrame ctx) (firstFrame ctx)) (frameAt b (firstFrame ctx)) &&
      !((frameAt (afterFrame ctx) (firstFrame ctx)).isEmpty &&
        (frameAt b (firstFrame ctx)).isEmpty))

/-- The pair test of the index `a` against every index of `w`, read on
`delimit (delimit C ++ w) ++ a`. -/
private def pairOuter (ctx a : List Bool) : Bool :=
  allF pairInner (delimit (firstFrame ctx) ++ a) (afterFrame ctx)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF nodupRaw [] (firstFrame (afterFrame x)) &&
    allF subsetLtRaw (firstFrame x) (firstFrame (afterFrame x)) &&
      countCheck false (frameMap natStep natFinish none w) [true, true] &&
        allF idxLtRaw (firstFrame (afterFrame x)) w &&
          frameLt (afterFrame (afterFrame x)) (delimit [] ++ w) &&
            allF pairOuter (delimit (firstFrame (afterFrame x)) ++ w) w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SetPackingInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem memRaw_eq {W e : List Bool} {c : List ℕ} {a : ℕ} (hW : bitDecode W = some c)
    (he : bitDecode e = some a) : memRaw W e = decide (a ∈ c) := by
  have h : memRaw W e = c.any fun e' => decide (a = e') :=
    anyF_decode hW fun er' e' he' => by
      rw [decodeNat_eq_of_decode he, decodeNat_eq_of_decode he']
  rw [h, any_eq_decide_mem]

private theorem disjRaw_eq {s t : List Bool} {l m : List ℕ} (hs : bitDecode s = some l)
    (ht : bitDecode t = some m) : disjRaw s t = l.all fun e => !decide (e ∈ m) :=
  allF_decode hs fun _ _ he => congrArg (fun b => !b) (memRaw_eq ht he)

private theorem pairInner_eq {Cr ar br : List Bool} {C : List (List ℕ)} {a b : ℕ}
    (hC : bitDecode Cr = some C) (ha : bitDecode ar = some a) (hb : bitDecode br = some b) :
    pairInner (delimit Cr ++ ar) br = pairOk C a b := by
  have hfa := frameAt_getD (j := ar) hC
  have hfb := frameAt_getD (j := br) hC
  rw [decodeNat_eq_of_decode ha] at hfa
  rw [decodeNat_eq_of_decode hb] at hfb
  simp only [pairInner, firstFrame_delimit, afterFrame_delimit, disjRaw_eq hfa hfb,
    isEmpty_of_decode hfa, isEmpty_of_decode hfb, decodeNat_eq_of_decode ha,
    decodeNat_eq_of_decode hb, pairOk]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_false_iff, List.isEmpty_eq_false_iff]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : SetPackingInstance} {c : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨hn, hCK⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hCK
  have en := decodeNat_eq_of_decode hn
  have eK := decodeNat_eq_of_decode hK
  have h₁ : allF nodupRaw [] (firstFrame (afterFrame x)) = C.all fun s => decide s.Nodup :=
    allF_decode hC fun _ _ hs => nodup_norm hs
  have h₂ : allF subsetLtRaw (firstFrame x) (firstFrame (afterFrame x)) =
      C.all fun s => s.all fun e => decide (e < n) :=
    allF_decode hC fun _ _ hs => allF_decode hs fun _ _ he => by
      rw [ltRaw, decodeNat_eq_of_decode he, en]
  have h₄ : allF idxLtRaw (firstFrame (afterFrame x)) w = c.all fun a => decide (a < C.length) :=
    allF_decode hw fun _ _ ha => by
      rw [idxLtRaw, frameLt_decode hC, decodeNat_eq_of_decode ha]
  have h₅ : frameLt (afterFrame (afterFrame x)) (delimit [] ++ w) =
      decide (K < c.length + 1) := by
    rw [frameLt_cons hw, eK]
  have h₆ : allF pairOuter (delimit (firstFrame (afterFrame x)) ++ w) w =
      c.all fun a => c.all fun b => pairOk C a b :=
    allF_decode hw fun ar a ha => by
      simp only [pairOuter, firstFrame_delimit, afterFrame_delimit]
      exact allF_decode hw fun _ _ hb => pairInner_eq hC ha hb
  simp only [checkRaw, check]
  rw [h₁, h₂, nodup_norm hw, h₄, h₅, h₆]

private theorem verify_of_decode {x w : List Bool} {i : SetPackingInstance} {c : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := SetPackingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := List ℕ) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyMemRaw : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) :=
  polyAnyF (P := fun e e' => decide (decodeNat e = decodeNat e'))
    (polyNatEq polyFirstFrame polyAfterFrame) polyAfterFrame polyFirstFrame

private theorem polyPairInner : IsPolyTime fun s => pairInner (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hCr := hF.comp hF
  have ha := hF.comp hA
  have hfa := polyFrameAt ha hCr
  have hfb := polyFrameAt hA hCr
  have heq := polyNatEq ha hA
  have hdisj := polyAllF (P := fun t e => !memRaw t e) (polyNotB polyMemRaw) hfb hfa
  have hea := hfa.comp polyIsEmpty
  have heb := hfb.comp polyIsEmpty
  exact combine Bool.or heq (combine Bool.and hdisj (polyNotB (combine Bool.and hea heb)))

private theorem polyPairOuter : IsPolyTime fun s => pairOuter (firstFrame s) (afterFrame s) :=
  polyAllF polyPairInner (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
    (polyFirstFrame.comp polyAfterFrame)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (afterFrame s) := polyNatLt hA hF
  have hNodup : IsPolyTime fun s => nodupRaw (firstFrame s) (afterFrame s) :=
    (polyPair (hA.comp (polyFrameMap natStep natFinish none))
      (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have hSub : IsPolyTime fun s => subsetLtRaw (firstFrame s) (afterFrame s) :=
    polyAllF hLt hF hA
  have hIdx : IsPolyTime fun s => idxLtRaw (firstFrame s) (afterFrame s) := polyFrameLt hA hF
  have hn := hX.comp hF
  have hCK := hX.comp hA
  have hC := hCK.comp hF
  have hK := hCK.comp hA
  have c1 := polyAllF hNodup (polyConst []) hC
  have c2 := polyAllF hSub hn hC
  have c3 : IsPolyTime fun s => countCheck false (frameMap natStep natFinish none (W s))
      [true, true] :=
    (polyPair (hW.comp (polyFrameMap natStep natFinish none))
      (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have c4 := polyAllF hIdx hC hW
  have c5 : IsPolyTime fun s => frameLt (afterFrame (afterFrame (X s))) (delimit [] ++ W s) :=
    polyFrameLt hK (polyPack (polyConst []) hW)
  have c6 := polyAllF polyPairOuter (polyPack hC hW) hW
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and c1 c2) c3) c4) c5) c6

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable SetPackingInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)
  have hcert : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- **The certificate is short** on an encoding `x` of the instance: a list of at most `|C|`
indices below `|C|` is at most `3 (|x| + 1)²` bits long. -/
private theorem length_cert_of_decode {x : List Bool} {i : SetPackingInstance}
    (hx : bitDecode x = some i) {c : List ℕ} (hcl : c.length ≤ i.2.1.length)
    (hc : ∀ e ∈ c, e < i.2.1.length) : (bitEncode c).length ≤ 3 * (x.length + 1) ^ 2 := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨Np, Rp, rfl, -, hRp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Cp, Kp, rfl, hCp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hRp
  dsimp only at hcl hc ⊢
  have hL : C.length ≤ Cp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hCp
  have hs : C.length.size ≤ C.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have h := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le c C.length
    fun e he => (Nat.size_le_size (hc e he).le).trans hs
  simp only [List.length_append, length_delimit]
  have h₁ : c.length * (2 * C.length + 1) ≤
      (2 * Np.length + 1 + (2 * Cp.length + 1 + Kp.length) + 1) *
        (3 * (2 * Np.length + 1 + (2 * Cp.length + 1 + Kp.length) + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 3 * (2 * Np.length + 1 + (2 * Cp.length + 1 + Kp.length) + 1) ^ 2 =
      (2 * Np.length + 1 + (2 * Cp.length + 1 + Kp.length) + 1) *
        (3 * (2 * Np.length + 1 + (2 * Cp.length + 1 + Kp.length) + 1)) := by ring
  omega

end Helpers

/-- **SET PACKING belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem setPacking_mem_NP :
    setPackingDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode (α := SetPackingInstance) x with
  | none =>
    simp [setPackingDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [setPackingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, sub, hsub, hnd, hK, hd⟩
      obtain ⟨is, rfl, hlt⟩ := List.sublist_eq_map_getElem hsub
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode (is.map Fin.val), ?_, ?_⟩
      · have hb := length_cert_of_decode hx (c := is.map Fin.val)
          (by simpa using hsub.length_le)
          (fun e he => by
            obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
            exact j.isLt)
        simpa using hb
      · rw [verify_of_decode hx (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _)]
        exact check_complete hw hlt hnd hK hd
    · rintro ⟨w, -, hv⟩
      cases hw : MetaMathlibExt.BitstringEncoding.bitDecode (α := List ℕ) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.SetPacking
