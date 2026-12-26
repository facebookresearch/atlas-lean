/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# EXACT COVER belongs to NP

A certificate for an instance `(n, C)` is a pair `(U, J)` of lists of natural numbers: `U` lists
the elements `0, …, n - 1` of the universe, in any order, and `J` lists positions in `C` of chosen
subsets. The check `check i (U, J)` asks that the instance is well formed, that `U` has `n` entries
and no repeated entry, that each entry of `U` lies in the subset at some position in `J`, and that
the subsets at two different positions in `J` are disjoint. The entries of `U` then lie in subsets
of the instance, so they are below `n`, and `n` distinct numbers below `n` are all the numbers
below `n`: the check reaches every element of the universe through `U`, without counting up to the
binary number `n`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance
  (the chosen subcollection keeps the entries of `C` that equal a subset at a position in `J`), and
  a well-formed instance with an exact cover passes the certificate made of `0, …, n - 1` and the
  first positions of the chosen subsets, which has at most `9 (|x| + 1)²` bits on an encoding `x`
  (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`). Repeated entries are
  found by the frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`
  after every binary payload is made canonical, so that equal numbers give equal frames;
  `checkRaw_eq` relates the raw check to `check`.
* `exactCover_mem_NP`: EXACT COVER belongs to NP.
-/

-- The layout of the proof (a check on decoded instances, its reading on raw bit strings with the
-- loops of `FrameLoop`, `checkRaw_eq`, `polyVerify` and the final assembly) follows
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`, and
-- `decodeNat_eq_of_decode`, `verify_of_decode`, `verify_of_decode_none_left`,
-- `verify_of_decode_none_right` and `polyVerify` are adapted from its private declarations of the
-- same names.

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCover

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyPair unframeBits unframeBits_encode
  polyBlocks)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a list `U` of elements of the universe and a list `J` of positions of
subsets. -/
private abbrev Certificate := List ℕ × List ℕ

/-- The check of a certificate `(U, J)` against a decoded instance `(n, C)`, where the subset at a
position `j` is `C.getD j []`, empty when `j` is no position of `C`. -/
private def check (i : ExactCoverInstance) (T : Certificate) : Bool :=
  i.2.all (fun s => decide s.Nodup && s.all fun x => decide (x < i.1)) &&
    decide (T.1.length = i.1) && decide T.1.Nodup &&
    T.1.all (fun u => T.2.any fun j => decide (u ∈ i.2.getD j [])) &&
    T.2.all fun j₁ => T.2.all fun j₂ =>
      decide (j₂ = j₁) || (i.2.getD j₁ []).all fun x => !decide (x ∈ i.2.getD j₂ [])

-- Generic glue, private to this proof: other membership proofs whose certificate lists a range of
-- numbers need the same pigeonhole step, so one shared lemma can replace it. A list of `n`
-- distinct numbers below `n` contains every number below `n`.
private theorem mem_of_nodup_of_length {U : List ℕ} {n : ℕ} (hnd : U.Nodup) (hlen : U.length = n)
    (hlt : ∀ u ∈ U, u < n) {x : ℕ} (hx : x < n) : x ∈ U := by
  classical
  have hsub : U.toFinset ⊆ Finset.range n := fun u hu =>
    Finset.mem_range.mpr (hlt u (List.mem_toFinset.mp hu))
  have hcard : (Finset.range n).card ≤ U.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hx' : x ∈ U.toFinset := heq ▸ Finset.mem_range.mpr hx
  exact List.mem_toFinset.mp hx'

-- A subset at a position that holds an element is an entry of the list.
private theorem getD_mem_of_mem {C : List (List ℕ)} {j x : ℕ} (hx : x ∈ C.getD j []) :
    C.getD j [] ∈ C := by
  by_cases hj : j < C.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)] at hx
    simp at hx

-- The subset at the first position of an entry is that entry.
private theorem getD_idxOf {C : List (List ℕ)} {s : List ℕ} (hs : s ∈ C) :
    C.getD (C.idxOf s) [] = s := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hs)]
  exact List.getElem_idxOf _

/-- **Soundness.** A passing certificate gives a well-formed instance with an exact cover. -/
private theorem check_sound {i : ExactCoverInstance} {T : Certificate} (h : check i T = true) :
    WellFormed i ∧ ExactCoverFeasible i := by
  obtain ⟨n, C⟩ := i
  obtain ⟨U, J⟩ := T
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨hwf, hlen⟩, hnd⟩, hcov⟩, hdisj⟩ := h
  have hW : WellFormed (n, C) := fun s hs => hwf s hs
  refine ⟨hW, C.filter fun s => J.any fun j => C.getD j [] == s, List.filter_sublist,
    fun x hx => ?_⟩
  have hU : ∀ u ∈ U, u < n := fun u hu => by
    obtain ⟨j, -, huj⟩ := hcov u hu
    exact (hW _ (getD_mem_of_mem huj)).2 u huj
  obtain ⟨j, hj, hxj⟩ := hcov x (mem_of_nodup_of_length hnd hlen hU hx)
  refine ⟨C.getD j [], ⟨?_, hxj⟩, ?_⟩
  · rw [List.mem_filter]
    exact ⟨getD_mem_of_mem hxj, List.any_eq_true.mpr ⟨j, hj, beq_self_eq_true _⟩⟩
  · rintro s ⟨hs, hxs⟩
    obtain ⟨-, hs⟩ := List.mem_filter.mp hs
    obtain ⟨k, hk, hks⟩ := List.any_eq_true.mp hs
    rw [beq_iff_eq] at hks
    subst hks
    rcases hdisj j hj k hk with hkj | hout
    · rw [hkj]
    · exact absurd hxs (hout x hxj)

/-- **Completeness.** A well-formed instance with an exact cover `sub` passes the certificate made
of `0, …, n - 1` and the first positions of the subsets in `sub`. -/
private theorem check_complete {i : ExactCoverInstance} (hw : WellFormed i)
    {sub : List (List ℕ)} (hsub : sub.Sublist i.2) (hu : ∀ x < i.1, ∃! s ∈ sub, x ∈ s) :
    check i (List.range i.1, sub.map i.2.idxOf) = true := by
  obtain ⟨n, C⟩ := i
  dsimp only at hsub hu
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.length_range,
    List.nodup_range, List.mem_range, List.mem_map, and_true]
  refine ⟨⟨fun s hs => hw s hs, fun u hu' => ?_⟩, ?_⟩
  · obtain ⟨s, ⟨hs, hus⟩, -⟩ := hu u hu'
    exact ⟨C.idxOf s, ⟨s, hs, rfl⟩, by rw [getD_idxOf (hsub.subset hs)]; exact hus⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    by_cases h : s₂ = s₁
    · exact Or.inl (by rw [h])
    · refine Or.inr fun x hx hx₂ => ?_
      rw [getD_idxOf (hsub.subset hs₁)] at hx
      rw [getD_idxOf (hsub.subset hs₂)] at hx₂
      obtain ⟨s, -, huniq⟩ := hu x ((hw s₁ (hsub.subset hs₁)).2 x hx)
      exact h ((huniq s₂ ⟨hs₂, hx₂⟩).trans (huniq s₁ ⟨hs₁, hx⟩).symm)

/-! ### The check on raw bit strings -/

-- The scan that makes a binary payload canonical: it copies each bit and remembers the last one,
-- and appends `true` when that bit is `false`. Adapted from the private `natStep`, `natFinish`,
-- `scan_nat_aux` and `scan_nat` of `CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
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

/-- The frames of a raw bit string with each payload made canonical. -/
private def normFrames : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap natStep natFinish none

-- The counter of the multiplicity check: each frame may occur at most once.
private def two : List Bool := [true, true]

/-- A raw list of natural numbers has no repeated value. -/
private def nodupRaw (s : List Bool) : Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (normFrames s) two

/-- An element `e` below the bound `N`, read on `delimit N ++ e`. -/
private def natLtRaw (N e : List Bool) : Bool := decide (decodeNat e < decodeNat N)

/-- An element `e` equal to `u`, read on `delimit u ++ e`. -/
private def natEqRaw (u e : List Bool) : Bool := decide (decodeNat e = decodeNat u)

/-- A subset `s` with distinct elements below `N`, read on `delimit N ++ s`. -/
private def setOkRaw (N s : List Bool) : Bool := nodupRaw s && allF natLtRaw N s

/-- An element `u` in the subset at position `j` of `C`, read on `delimit (delimit C ++ u) ++ j`. -/
private def hitRaw (d j : List Bool) : Bool :=
  anyF natEqRaw (afterFrame d) (frameAt j (firstFrame d))

/-- An element `u` in the subset at some position in `J`, read on
`delimit (delimit C ++ J) ++ u`. -/
private def coverRaw (c u : List Bool) : Bool :=
  anyF hitRaw (delimit (firstFrame c) ++ u) (afterFrame c)

/-- An element `x` outside the subset `s`, read on `delimit s ++ x`. -/
private def outRaw (s x : List Bool) : Bool := !anyF natEqRaw x s

/-- Equal positions `j₁` and `j₂`, or disjoint subsets at these positions of `C`, read on
`delimit (delimit C ++ j₁) ++ j₂`. -/
private def disjRaw (d j₂ : List Bool) : Bool :=
  decide (decodeNat j₂ = decodeNat (afterFrame d)) ||
    allF outRaw (frameAt j₂ (firstFrame d)) (frameAt (afterFrame d) (firstFrame d))

/-- The test `disjRaw` against every position in `J`, read on `delimit (delimit C ++ J) ++ j₁`. -/
private def disjRowRaw (c j₁ : List Bool) : Bool :=
  allF disjRaw (delimit (firstFrame c) ++ j₁) (afterFrame c)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF setOkRaw (firstFrame x) (afterFrame x) && frameCountEq (firstFrame x) (firstFrame w) &&
    nodupRaw (firstFrame w) &&
    allF coverRaw (delimit (afterFrame x) ++ afterFrame w) (firstFrame w) &&
    allF disjRowRaw (delimit (afterFrame x) ++ afterFrame w) (afterFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ExactCoverInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- Generic glue, private to this proof: the private `canon_iff` of
-- `CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean` proves the same fact on its way, so one
-- shared lemma can replace both. The multiplicity check with a counter of length two accepts a
-- sequence of frames exactly when no payload repeats.
private theorem countCheck_two (L : List (List Bool)) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (L.map delimit).flatten two =
      decide L.Nodup := by
  rw [Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ L
    · have := h a ha
      simp [two] at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    simp [two]
    omega

private theorem nodupRaw_eq {s : List Bool} {sl : List ℕ}
    (h : bitDecode (α := List ℕ) s = some sl) : nodupRaw s = decide sl.Nodup := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  have hs := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
  have hn : normFrames s = (((ps.map decodeNat).map encodeNat).map delimit).flatten := by
    rw [normFrames, hs, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
    simp only [List.map_map, Function.comp_def, scan_nat,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [nodupRaw, hn, countCheck_two]
  simp only [List.nodup_map_iff hinj]

private theorem setOkRaw_eq (N : List Bool) {s : List Bool} {sl : List ℕ}
    (h : bitDecode (α := List ℕ) s = some sl) :
    setOkRaw N s = (decide sl.Nodup && sl.all fun x => decide (x < decodeNat N)) := by
  rw [setOkRaw, nodupRaw_eq h, allF_decode h]
  intro e v he
  rw [natLtRaw, decodeNat_eq_of_decode he]

-- A decoded list of subsets: the payload at any binary position decodes to the subset at that
-- position, which is empty when the position is out of range.
private theorem frameAt_getD {x : List Bool} {C : List (List ℕ)} (h : bitDecode x = some C)
    (j : List Bool) : bitDecode (α := List ℕ) (frameAt j x) = some (C.getD (decodeNat j) []) := by
  by_cases hj : decodeNat j < C.length
  · rw [frameAt_decode h hj, List.getD_eq_getElem _ _ hj]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some C at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    have he : frameAt j x = [] := by
      simp only [frameAt, hb]
      exact List.getD_eq_default _ _ (by omega)
    rw [he]
    rfl

-- Membership of a decoded element in a decoded list of natural numbers.
private theorem anyF_natEq_eq {u s : List Bool} {sl : List ℕ}
    (h : bitDecode (α := List ℕ) s = some sl) :
    anyF natEqRaw u s = decide (decodeNat u ∈ sl) := by
  rw [anyF_decode h (Q := fun v => decide (v = decodeNat u)) fun e v he => by
    rw [natEqRaw, decodeNat_eq_of_decode he]]
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp

private theorem coverRaw_eq {Cr Jr u : List Bool} {C : List (List ℕ)} {J : List ℕ}
    (hC : bitDecode Cr = some C) (hJ : bitDecode Jr = some J) :
    coverRaw (delimit Cr ++ Jr) u = J.any fun j => decide (decodeNat u ∈ C.getD j []) := by
  rw [coverRaw, firstFrame_delimit, afterFrame_delimit, anyF_decode hJ]
  intro j v hj
  rw [hitRaw, firstFrame_delimit, afterFrame_delimit, anyF_natEq_eq (frameAt_getD hC j),
    decodeNat_eq_of_decode hj]

private theorem disjRowRaw_eq {Cr Jr j₁ : List Bool} {C : List (List ℕ)} {J : List ℕ}
    (hC : bitDecode Cr = some C) (hJ : bitDecode Jr = some J) :
    disjRowRaw (delimit Cr ++ Jr) j₁ = J.all fun j₂ => decide (j₂ = decodeNat j₁) ||
      (C.getD (decodeNat j₁) []).all fun x => !decide (x ∈ C.getD j₂ []) := by
  rw [disjRowRaw, firstFrame_delimit, afterFrame_delimit, allF_decode hJ]
  intro j v hj
  rw [disjRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hj,
    allF_decode (frameAt_getD hC j₁)]
  intro x y hx
  rw [outRaw, anyF_natEq_eq (frameAt_getD hC j), decodeNat_eq_of_decode hj,
    decodeNat_eq_of_decode hx]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ExactCoverInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨n, C⟩ := i
  obtain ⟨U, J⟩ := T
  obtain ⟨hN, hC⟩ := decode_pair_fields hx
  obtain ⟨hU, hJ⟩ := decode_pair_fields hw
  have en := decodeNat_eq_of_decode hN
  rw [checkRaw, check, allF_decode hC (fun s sl hs => setOkRaw_eq _ hs), frameCountEq_decode hU,
    nodupRaw_eq hU, allF_decode hU (fun u v hu => by rw [coverRaw_eq hC hJ,
      decodeNat_eq_of_decode hu]),
    allF_decode hJ (fun j v hj => by rw [disjRowRaw_eq hC hJ, decodeNat_eq_of_decode hj]), en]

private theorem verify_of_decode {x w : List Bool} {i : ExactCoverInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ExactCoverInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hNorm : IsPolyTime normFrames :=
    Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _
  have hNodup {Y : List Bool → List Bool} (hY : IsPolyTime Y) :
      IsPolyTime fun s => nodupRaw (Y s) :=
    (polyPair (hY.comp hNorm) (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst two)).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  have hLt : IsPolyTime fun s => natLtRaw (firstFrame s) (afterFrame s) := polyNatLt hA hF
  have hEq : IsPolyTime fun s => natEqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hSet : IsPolyTime fun s => setOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (hNodup hA) (polyAllF hLt hF hA)
  have hHit : IsPolyTime fun s => hitRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hEq (hF.comp hA) (polyFrameAt hA (hF.comp hF))
  have hCover : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hHit (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hOut : IsPolyTime fun s => outRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyAnyF hEq hA hF)
  have hDisj : IsPolyTime fun s => disjRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq hA (hF.comp hA))
      (polyAllF hOut (polyFrameAt hA (hF.comp hF)) (polyFrameAt (hF.comp hA) (hF.comp hF)))
  have hRow : IsPolyTime fun s => disjRowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hDisj (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hN := hX.comp hF
  have hC := hX.comp hA
  have hU := hW.comp hF
  have hJ := hW.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hSet hN hC) (polyFrameCountEq hN hU)) (hNodup hU))
    (polyAllF hCover (polyPack hC hJ) hU)) (polyAllF hRow (polyPack hC hJ) hJ)

/-- **The verifier is polynomial-time.** -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ExactCoverInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of a well-formed instance with an exact cover
`sub`, the certificate made of `0, …, n - 1` and the first positions of the subsets in `sub` has at
most `9 (|x| + 1)²` bits. -/
private theorem length_certificate_le {x : List Bool} {i : ExactCoverInstance}
    (hx : bitDecode x = some i) {sub : List (List ℕ)} (hsub : sub.Sublist i.2)
    (hu : ∀ y < i.1, ∃! s ∈ sub, y ∈ s) :
    (bitEncode ((List.range i.1, sub.map i.2.idxOf) : Certificate)).length ≤
      9 * (x.length + 1) ^ 2 := by
  obtain ⟨n, C⟩ := i
  dsimp only at hsub hu ⊢
  obtain ⟨Np, Cp, rfl, -, hCp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hCl : C.length ≤ Cp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hCp
  have hsum : (C.map List.length).sum ≤ Cp.length :=
    sum_le_of_decode List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hCp
  have hn : n ≤ (C.map List.length).sum := by
    rw [← List.length_flatten]
    have hsubset : List.range n ⊆ C.flatten := fun y hy => by
      obtain ⟨s, ⟨hs, hys⟩, -⟩ := hu y (List.mem_range.mp hy)
      exact List.mem_flatten.mpr ⟨s, hsub.subset hs, hys⟩
    simpa using (List.nodup_range.subperm hsubset).length_le
  have hU := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le (List.range n) n
    (by simp) fun a ha => List.mem_range.mp ha
  have hJ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (sub.map C.idxOf) C.length (by simpa using hsub.length_le) fun a ha => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact List.idxOf_lt_length_iff.mpr (hsub.subset hs)
  have he : bitEncode ((List.range n, sub.map C.idxOf) : Certificate) =
      delimit (bitEncode (List.range n)) ++ bitEncode (sub.map C.idxOf) := rfl
  rw [he]
  simp only [List.length_append, length_delimit] at hU hJ ⊢
  set X := 2 * Np.length + 1 + Cp.length
  have hnX : n ≤ X := by omega
  have hCX : C.length ≤ X := by omega
  have h₁ : n * (2 * n + 1) ≤ X * (2 * X + 1) := Nat.mul_le_mul hnX (by omega)
  have h₂ : C.length * (2 * C.length + 1) ≤ X * (2 * X + 1) := Nat.mul_le_mul hCX (by omega)
  nlinarith

/-- **EXACT COVER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem exactCover_mem_NP :
    exactCoverDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ExactCoverInstance) x with
  | none =>
    simp [exactCoverDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [exactCoverDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, sub, hsub, hu⟩
      refine ⟨bitEncode ((List.range i.1, sub.map i.2.idxOf) : Certificate), ?_, ?_⟩
      · simpa using length_certificate_le hx hsub hu
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hsub hu
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ExactCover
