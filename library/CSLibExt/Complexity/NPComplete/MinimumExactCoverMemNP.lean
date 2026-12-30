/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumExactCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# MINIMUM EXACT COVER belongs to NP

An instance `(n, C, K)` lists the members of `C` as lists of numbers. For a well-formed instance
and a set `C'` of positions in `C` such that the members at those positions cover `0, …, n - 1`
and have total length at most `K`, the certificate (`certificateOf`) has four parts:

* the list `0, 1, …, n - 1`;
* the mask of `C'`: one bit per member of `C`, telling whether its position is in `C'`;
* the lengths of the members of `C`;
* the difference `s` between `K` and the total length of the members at the positions in `C'`.

The check compares each entry of the third part with the length of its member, asks that every
entry of the first part lie in some member whose mask bit is true, and turns the bound on the
total length into an equality: the lengths that the mask picks, together with `s`, sum to `K`.
The SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` decides that equality. The first
part has `n` entries, which increase and stay below `n`, so it lists every number below `n`.
Well-formedness is checked member by member: after the entries of a member are normalized, the
frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` tells whether
the member repeats a number, and each entry is compared with `n`.

* `check_sound`, `check_complete`: a certificate that passes the check gives a well-formed,
  feasible instance; a well-formed instance with a set `C'` as above passes the certificate of
  `C'`, which has at most `32 (|x| + 1)²` bits on a bit string `x` that decodes to the instance
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, finite-state scans, the
  frame-multiplicity check and the SUBSET-SUM verifier (`polyVerify`); `checkRaw_eq` relates it
  to `check`.
* `minimumExactCover_mem_NP`: MINIMUM EXACT COVER belongs to NP.

The module follows the layout of `ConjunctiveBooleanQueryMemNP.lean`: a check on decoded data
(`check`), the same check on raw bit strings (`checkRaw`, related to `check` by `checkRaw_eq`), a
polynomial-time proof of the raw check (`polyCheckRaw`) and a bound on the certificate read off the
raw parts of the instance (`length_certificateOf_le`). The verifier on pairs of bit strings
(`verify` and its three decoding lemmas), its polynomial-time proof (`polyVerify`) and the final
assembly of the membership proof are adapted from that module. The helpers copied or adapted from
other modules are credited where they are stated.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumExactCover

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan unframeBits polyAppend polyPair)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate `(U, M, L, s)`: a list `U` of numbers, read as the elements `0, …, n - 1`; a
list `M` of bits, read as one bit per member of `C`; a list `L` of numbers, read as the lengths of
the members of `C`; and a number `s`, read as the difference between the bound `K` and the total
length of the members whose bit in `M` is true. -/
private abbrev Certificate := List ℕ × List Bool × List ℕ × ℕ

/-- `memberOk n c` holds when the list `c` repeats no number and has its entries below `n`. -/
private def memberOk (n : ℕ) (c : List ℕ) : Bool :=
  decide c.Nodup && c.all fun e => decide (e < n)

/-- `increasing n U` holds when the entries of `U`, followed by `n`, increase: each entry is below
the next one. -/
private def increasing (n : ℕ) (U : List ℕ) : Bool :=
  decide (U.length = (U ++ [n]).tail.length) &&
    (U.zip (U ++ [n]).tail).all fun p => decide (p.1 < p.2)

/-- `covered C M u` is `false` exactly when `C` and `M` have equal lengths and every member of
`C` whose bit in `M` is true misses `u`. -/
private def covered (C : List (List ℕ)) (M : List Bool) (u : ℕ) : Bool :=
  !(decide (C.length = M.length) &&
    (C.zip M).all fun p => !p.2 || !p.1.any fun e => decide (e = u))

/-- The check of a certificate `(U, M, L, s)` against a decoded instance `(n, C, K)`: every member
of `C` passes `memberOk`; `U` has `n` entries and passes `increasing`; `M` and `L` have one entry
per member of `C`, the entry of `L` being the length of the member; every entry of `U` passes
`covered`; and the entries of `L ++ [s]` that `M ++ [true]` picks sum to `K`. -/
private def check (i : MinimumExactCoverInstance) (T : Certificate) : Bool :=
  i.2.1.all (memberOk i.1) && decide (T.1.length = i.1) && increasing i.1 T.1 &&
    decide (i.2.1.length = T.2.1.length) &&
    (decide (i.2.1.length = T.2.2.1.length) &&
      (i.2.1.zip T.2.2.1).all fun p => decide (p.1.length = p.2)) &&
    T.1.all (covered i.2.1 T.2.1) &&
    decide ((pick (T.2.2.1 ++ [T.2.2.2]) (T.2.1 ++ [true])).sum = i.2.2)

/-! ### The check on raw bit strings -/

-- The normalizing scan: it copies the bits and appends `true` after a final `false`
-- (`Cslib.Complexity.FramedCNF.normalizeNat`). `natStep`, `natFinish`, `scan_nat_aux` and
-- `scan_nat` are copies of the private declarations of the same names in `KAnonymityMemNP.lean`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

/-- Normalize the payload of every frame of a sequence of frames (`normFrames_frames`). -/
private def normFrames : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap natStep natFinish none

/-- A raw member `c`, read on `delimit N ++ c`: its normalized entries are pairwise distinct
frames, and each entry is below `N`. -/
private def memberOkRaw (N c : List Bool) : Bool :=
  countCheck false (normFrames c) [true, true] &&
    allF (fun N e => decide (decodeNat e < decodeNat N)) N c

/-- Two consecutive entries `a` and `b` increase. -/
private def ltRaw (_ a b : List Bool) : Bool :=
  decide (decodeNat a < decodeNat b)

/-- A member `c` whose mask bit `m` is false or that misses the element `u`, read on
`delimit u ++ delimit c ++ m`. -/
private def missRaw (u c m : List Bool) : Bool :=
  !m.headD false || !anyF (fun u e => decide (decodeNat e = decodeNat u)) u c

/-- Not every member misses the element `u` or has a false mask bit, read on
`delimit (delimit C ++ M) ++ u` for the members `C` and the mask `M`. -/
private def coveredRaw (ctx u : List Bool) : Bool :=
  !all2 missRaw u (firstFrame ctx) (afterFrame ctx)

-- Built like the private `guardSS` of `KAnonymityMemNP.lean` (read by its `guard_iff`): the
-- target, the numbers to add and the difference, each normalized, for the SUBSET-SUM verifier.
/-- The SUBSET-SUM instance of the total length, read on a raw bound `K`, raw lengths `L` and a
raw difference `s`: when `L` decodes as the list `l₁, …, lₖ`, the target `K` and the numbers
`l₁, …, lₖ, s` (`sumCheck_eq`). -/
private def sumSS (K L s : List Bool) : List Bool :=
  delimit (normalizeNat K) ++ normFrames L ++ delimit (normalizeNat s)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF memberOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    frameCountEq (firstFrame x) (firstFrame w) &&
    all2 ltRaw [] (firstFrame w) (afterFrame (firstFrame w ++ delimit (firstFrame x))) &&
    all2 (fun _ _ _ => true) [] (firstFrame (afterFrame x)) (firstFrame (afterFrame w)) &&
    all2 (fun _ c l => frameCountEq l c) [] (firstFrame (afterFrame x))
      (firstFrame (afterFrame (afterFrame w))) &&
    allF coveredRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame w))
      (firstFrame w) &&
    ssCheck (sumSS (afterFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame w)))) (unframeBits (firstFrame (afterFrame w)) ++ [true])

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumExactCoverInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- Copy of the private lemma `decodeNat_eq_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- A decoded list is a sequence of frames whose payloads decode to its entries. Adapted from the
-- private lemma `blocks_of_decode` of `FrameLoop.lean`, which states the frames with
-- `undelimitBlocks`.
private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem normFrames_frames (ps : List (List Bool)) :
    normFrames (ps.map delimit).flatten = (ps.map fun p => delimit (normalizeNat p)).flatten := by
  simp only [normFrames, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames, scan_nat]

private theorem normFrames_of_decode {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) :
    normFrames x = (as.map fun a => delimit (encodeNat a)).flatten := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode h
  clear h
  rw [normFrames_frames]
  induction hf with
  | nil => rfl
  | cons hb _ ih =>
    simp only [List.map_cons, List.flatten_cons, normalizeNat_eq_encode_decode,
      decodeNat_eq_of_decode hb]
    rw [← ih]
    simp only [normalizeNat_eq_encode_decode]

-- Copy of the private lemma `unframeBits_frames` of `KAnonymityMemNP.lean`.
private theorem unframeBits_frames (zs : List (List Bool)) :
    unframeBits (zs.map delimit).flatten = zs.flatten := by
  induction zs with
  | nil => simp [unframeBits]
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [Cslib.Complexity.PolynomialEncoding.StreamScan.blocks_frame, ih]
    simp

private theorem unframeBits_of_decode {x M : List Bool}
    (h : bitDecode (α := List Bool) x = some M) : unframeBits x = M := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode h
  clear h
  rw [unframeBits_frames]
  induction hf with
  | nil => rfl
  | cons hb _ ih => rw [List.flatten_cons, bool_eq_of_decode hb, ih]; rfl

private theorem ssCheck_encodeSS (as : List ℕ) (t : ℕ) (w : List Bool) :
    ssCheck (encodeSS as t) w = decide ((pick as w).sum = t) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact Cslib.Complexity.Karp.SSVerify.ssCheck_encode as t w

private theorem encodeSS_eq (as : List ℕ) (s t : ℕ) :
    encodeSS (as ++ [s]) t =
      delimit (encodeNat t) ++ (as.map fun a => delimit (encodeNat a)).flatten ++
        delimit (encodeNat s) := by
  simp [encodeSS, List.flatMap_def]

private theorem sumCheck_eq {Kr Lr sr Mr : List Bool} {K s : ℕ} {L : List ℕ} {M : List Bool}
    (hK : bitDecode (α := ℕ) Kr = some K) (hL : bitDecode (α := List ℕ) Lr = some L)
    (hs : bitDecode (α := ℕ) sr = some s) (hM : bitDecode (α := List Bool) Mr = some M) :
    ssCheck (sumSS Kr Lr sr) (unframeBits Mr ++ [true]) =
      decide ((pick (L ++ [s]) (M ++ [true])).sum = K) := by
  have hS : sumSS Kr Lr sr = encodeSS (L ++ [s]) K := by
    rw [encodeSS_eq, sumSS, normFrames_of_decode hL, normalizeNat_eq_encode_decode,
      normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hK, decodeNat_eq_of_decode hs]
  rw [hS, unframeBits_of_decode hM, ssCheck_encodeSS]

-- `countCheck false x [true, true]` accepts exactly when the frames of `x` are pairwise distinct.
-- Adapted from the private lemma `canon_iff` (with `countCheck_frames`) of `KAnonymityMemNP.lean`,
-- stated for the canonical encoding of a list of natural numbers.
private theorem countCheck_nodup (l : List ℕ) :
    countCheck false (l.map fun a => delimit (encodeNat a)).flatten [true, true] =
      decide l.Nodup := by
  have hinj : Function.Injective encodeNat := Computability.encodingNatBool.encode_injective
  have he : (l.map fun a => delimit (encodeNat a)) = (l.map encodeNat).map delimit := by simp
  rw [Bool.eq_iff_iff, he]
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, List.length_cons,
    List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le, decide_eq_true_eq]
  rw [← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ l.map encodeNat
    · have := h a ha
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro h a _
    have := h a
    omega

private theorem memberOkRaw_eq (N c : List Bool) {l : List ℕ}
    (hc : bitDecode (α := List ℕ) c = some l) : memberOkRaw N c = memberOk (decodeNat N) l := by
  rw [memberOkRaw, memberOk, normFrames_of_decode hc, countCheck_nodup,
    allF_decode (Q := fun e => decide (e < decodeNat N)) hc fun e v he => by
      rw [decodeNat_eq_of_decode he]]

-- The bits after the first frame of a sequence of frames are the remaining frames.
private theorem afterFrame_frames (cs : List (List Bool)) :
    afterFrame (cs.map delimit).flatten = (cs.tail.map delimit).flatten := by
  cases cs with
  | nil => rfl
  | cons c cs => simp

-- A raw list `U` with a raw number `N` appended, without its first frame, decodes as `U` with the
-- value of `N` appended, without its first entry.
private theorem decode_shift {Ur : List Bool} {U : List ℕ}
    (hU : bitDecode (α := List ℕ) Ur = some U) (Nr : List Bool) :
    bitDecode (α := List ℕ) (afterFrame (Ur ++ delimit Nr)) =
      some (U ++ [decodeNat Nr]).tail := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hU ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hU
  have he : Ur ++ delimit Nr = ((bs ++ [Nr]).map delimit).flatten := by
    rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
    simp
  rw [he, afterFrame_frames, undelimitBlocks_flatten_delimit]
  cases bs <;> simp

private theorem increasing_eq {Ur : List Bool} {U : List ℕ}
    (hU : bitDecode (α := List ℕ) Ur = some U) (Nr : List Bool) :
    all2 ltRaw [] Ur (afterFrame (Ur ++ delimit Nr)) = increasing (decodeNat Nr) U := by
  rw [all2_decode (Q := fun a b => decide (a < b)) hU (decode_shift hU Nr)
    fun a b a' b' ha hb => by
      simp only [ltRaw, decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hb]]
  rfl

private theorem lengthsRaw_eq {Cr Lr : List Bool} {C : List (List ℕ)} {L : List ℕ}
    (hC : bitDecode Cr = some C) (hL : bitDecode Lr = some L) :
    all2 (fun _ c l => frameCountEq l c) [] Cr Lr =
      (decide (C.length = L.length) && (C.zip L).all fun p => decide (p.1.length = p.2)) :=
  all2_decode (P := fun _ c l => frameCountEq l c)
    (Q := fun (c : List ℕ) (l : ℕ) => decide (c.length = l)) hC hL fun c l c' l' hc hl => by
      rw [frameCountEq_decode hc, decodeNat_eq_of_decode hl]

private theorem coveredRaw_eq {Cr Mr u : List Bool} {C : List (List ℕ)} {M : List Bool}
    {v : ℕ} (hC : bitDecode Cr = some C) (hM : bitDecode Mr = some M)
    (hu : bitDecode (α := ℕ) u = some v) :
    coveredRaw (delimit Cr ++ Mr) u = covered C M v := by
  have hmiss : ∀ c m (c' : List ℕ) (b : Bool), bitDecode c = some c' → bitDecode m = some b →
      missRaw u c m = (!b || !c'.any fun e => decide (e = v)) := by
    intro c m c' b hc hm
    rw [missRaw, bool_eq_of_decode hm, List.headD_cons,
      anyF_decode (Q := fun e => decide (e = v)) hc fun e k he => by
        rw [decodeNat_eq_of_decode he, decodeNat_eq_of_decode hu]]
  rw [coveredRaw, covered, firstFrame_delimit, afterFrame_delimit,
    all2_decode (Q := fun (c : List ℕ) (b : Bool) => !b || !c.any fun e => decide (e = v))
      hC hM hmiss]

private theorem all_true {α : Type} (l : List α) : (l.all fun _ => true) = true :=
  List.all_eq_true.mpr fun _ _ => rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MinimumExactCoverInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨U, M, L, s⟩ := T
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hU, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hM, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hL, hs⟩ := decode_pair_fields hw₂
  have en := decodeNat_eq_of_decode hN
  simp only [checkRaw, check, sumCheck_eq hK hL hs hM, increasing_eq hU, lengthsRaw_eq hC hL]
  rw [allF_decode hC (fun c l hc => memberOkRaw_eq _ c hc), frameCountEq_decode hU,
    all2_decode (Q := fun _ _ => true) hC hM (fun _ _ _ _ _ _ => rfl),
    allF_decode hU (fun u v hu => coveredRaw_eq hC hM hu), all_true, Bool.and_true, en]

private theorem verify_of_decode {x w : List Bool} {i : MinimumExactCoverInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MinimumExactCoverInstance) x = none) (w : List Bool) :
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
  have polyNorm : IsPolyTime normalizeNat :=
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have polyNormFrames : IsPolyTime normFrames :=
    Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _
  have polyUnframe : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hD := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hK0 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hMember : IsPolyTime fun s => memberOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      ((polyPair (hA.comp polyNormFrames) (hK0 [true, true])).comp (isPolyTime_countCheck false))
      (polyAllF (P := fun N e => decide (decodeNat e < decodeNat N)) (polyNatLt hA hF) hF hA)
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hT : IsPolyTime fun s : List Bool =>
      (fun _ _ _ => true : List Bool → List Bool → List Bool → Bool) (firstFrame s)
        (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    Cslib.Complexity.isPolyTime_const (α := List Bool) true
  have hLen : IsPolyTime fun s =>
      (fun _ c l => frameCountEq l c : List Bool → List Bool → List Bool → Bool) (firstFrame s)
        (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyFrameCountEq (hA.comp hA) (hA.comp hF)
  have hEq : IsPolyTime fun s =>
      (fun u e => decide (decodeNat e = decodeNat u) : List Bool → List Bool → Bool)
        (firstFrame s) (afterFrame s) :=
    polyNatEq hA hF
  have hMiss : IsPolyTime fun s => missRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyHead (hA.comp hA))) (polyNotB (polyAnyF hEq hF (hA.comp hF)))
  have hCovered : IsPolyTime fun s => coveredRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyAll2 hMiss hA (hF.comp hF) (hF.comp hA))
  have hN := hX.comp hF
  have hC := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hU := hW.comp hF
  have hM := (hW.comp hA).comp hF
  have hL := ((hW.comp hA).comp hA).comp hF
  have hs := ((hW.comp hA).comp hA).comp hA
  have hSS : IsPolyTime fun s => sumSS (afterFrame (afterFrame (X s)))
      (firstFrame (afterFrame (afterFrame (W s)))) (afterFrame (afterFrame (afterFrame (W s)))) :=
    polyAppend (polyAppend ((hK.comp polyNorm).comp hD) (hL.comp polyNormFrames))
      ((hs.comp polyNorm).comp hD)
  have hMask : IsPolyTime fun s => unframeBits (firstFrame (afterFrame (W s))) ++ [true] :=
    polyAppend (hM.comp polyUnframe) (hK0 [true])
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyAllF hMember hN hC) (polyFrameCountEq hN hU))
      (polyAll2 hLt (hK0 []) hU ((polyAppend hU (hN.comp hD)).comp hA)))
      (polyAll2 hT (hK0 []) hC hM)) (polyAll2 hLen (hK0 []) hC hL))
      (polyAllF hCovered (polyPack hC hM) hU))
    ((polyPair hSS hMask).comp Cslib.Complexity.Karp.isPolyTime_ssCheck)

private theorem polyVerify : IsPolyTime verify := by
  have polyUnframe : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp polyUnframe
  have hW := polyAfterFrame.comp polyUnframe
  have hinst : PolyDecodable MinimumExactCoverInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Soundness -/

-- The sum that a mask picks from a list, as a sum over the positions of the list.
-- Adapted from the private lemma `sum_pick_label` of `MultiwayPartition.lean`, with a mask in place
-- of the labels.
private theorem sum_pick_eq (as : List ℕ) (M : List Bool) :
    (pick as M).sum =
      (Finset.range as.length).sum fun j => if M.getD j false then as.getD j 0 else 0 := by
  induction as generalizing M with
  | nil => simp [pick]
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    cases M with
    | nil => simp [pick, ih]
    | cons b M => cases b <;> simp [pick, ih, Nat.add_comm]

-- The total length of the members of `C` whose bit in `M` is true is the sum that `M` picks from
-- their lengths.
private theorem sum_filter_length (C : List (List ℕ)) (M : List Bool) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin C.length => M.getD j false = true), (C.get j).length =
      (pick (C.map List.length) M).sum := by
  rw [Finset.sum_filter, sum_pick_eq, List.length_map,
    ← Fin.sum_univ_eq_sum_range
      (fun j => if M.getD j false then (C.map List.length).getD j 0 else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem (C.map List.length) 0 (by simp), List.getElem_map,
    List.get_eq_getElem]

-- A mask as long as the list, followed by `true`, also picks the entry appended to the list.
private theorem pick_append_true (as : List ℕ) (w : List Bool) (s : ℕ)
    (h : w.length = as.length) : pick (as ++ [s]) (w ++ [true]) = pick as w ++ [s] := by
  induction as generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases b <;> simp [pick, ih w h]

-- The zip test of `increasing` says that `U` followed by `n` is a chain for `<`.
private theorem zip_iff_isChain (n : ℕ) : ∀ U : List ℕ,
    (U.zip (U ++ [n]).tail).all (fun p => decide (p.1 < p.2)) = true ↔
      (U ++ [n]).IsChain (· < ·)
  | [] => by simp
  | a :: U => by
    obtain ⟨b, V, hbV⟩ : ∃ b V, U ++ [n] = b :: V := List.exists_cons_of_ne_nil (by simp)
    have ih := zip_iff_isChain n U
    rw [hbV, List.tail_cons] at ih
    rw [List.cons_append, List.tail_cons, hbV, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq, List.isChain_cons_cons, ih]

/-- A list of `n` entries that increase and stay below `n` contains every number below `n`. -/
private theorem mem_of_increasing {n : ℕ} {U : List ℕ} (hl : U.length = n)
    (h : increasing n U = true) {v : ℕ} (hv : v < n) : v ∈ U := by
  simp only [increasing, Bool.and_eq_true] at h
  have hp := ((zip_iff_isChain n U).mp h.2).pairwise
  rw [List.pairwise_append] at hp
  obtain ⟨hp₁, -, hp₃⟩ := hp
  have hnd : U.Nodup := hp₁.imp (fun h => ne_of_lt h)
  have hsub : U.toFinset ⊆ Finset.range n := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (hp₃ x hx n (List.mem_singleton_self n))
  have heq : U.toFinset = Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [List.toFinset_card_of_nodup hnd, hl, Finset.card_range])
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hv)

-- A passing `covered` test, for `C` and `M` of equal lengths, gives a member that contains `u` and
-- whose bit in `M` is true.
private theorem exists_of_covered {C : List (List ℕ)} {M : List Bool} {u : ℕ}
    (hl : C.length = M.length) (h : covered C M u = true) :
    ∃ k, ∃ hk : k < C.length, M.getD k false = true ∧ u ∈ C[k] := by
  simp only [covered, Bool.not_eq_true', hl, decide_true, Bool.true_and, List.all_eq_false] at h
  obtain ⟨p, hp, hn⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hkC : k < C.length := by simp at hk; omega
  have hkM : k < M.length := by simp at hk; omega
  rw [List.getElem_zip] at hn
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, List.any_eq_true,
    decide_eq_true_eq, exists_eq_right] at hn
  exact ⟨k, hkC, by rw [List.getD_eq_getElem _ _ hkM]; exact hn.1, hn.2⟩

-- A member that contains `u` and whose bit in `M` is true passes the `covered` test.
private theorem covered_of_getElem {C : List (List ℕ)} {M : List Bool} {u k : ℕ}
    (hkC : k < C.length) (hkM : k < M.length) (hb : M[k] = true) (hu : u ∈ C[k]) :
    covered C M u = true := by
  rw [covered, Bool.not_eq_true', Bool.and_eq_false_iff, List.all_eq_false]
  refine Or.inr ⟨(C[k], M[k]), ?_, ?_⟩
  · have h := List.getElem_mem (l := C.zip M) (n := k) (by simp [hkC, hkM])
    rwa [List.getElem_zip] at h
  · simp [hb, hu]

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : MinimumExactCoverInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ MinimumExactCoverFeasible i := by
  classical
  obtain ⟨n, C, K⟩ := i
  obtain ⟨U, M, L, s⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hmem, hUn⟩, hinc⟩, hCM⟩, hCL, hlen⟩, hcov⟩, hsum⟩ := h
  refine ⟨fun c hc => ?_, ?_⟩
  · have := hmem c hc
    simpa [memberOk] using this
  unfold MinimumExactCoverFeasible
  dsimp only
  refine ⟨Finset.univ.filter (fun j : Fin C.length => M.getD j false = true), fun x hx => ?_, ?_⟩
  · obtain ⟨k, hkC, hkM, hx'⟩ := exists_of_covered hCM (hcov x (mem_of_increasing hUn hinc hx))
    exact ⟨⟨k, hkC⟩, by simpa using hkM, by simpa using hx'⟩
  · rw [sum_filter_length]
    have hL : C.map List.length = L := by
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
      exact ⟨hCL, fun h => hlen _ h⟩
    rw [hL]
    rw [pick_append_true _ _ _ (by omega), List.sum_append, List.sum_singleton] at hsum
    omega

/-! ### Completeness -/

/-- The certificate of a set `C'` of positions in `C`: the list `0, …, n - 1`, the mask of `C'`,
the lengths of the members of `C`, and the difference between `K` and the total length of the
members at the positions in `C'` (`0` if that total exceeds `K`). -/
private def certificateOf (i : MinimumExactCoverInstance) (C' : Finset (Fin i.2.1.length)) :
    Certificate :=
  (List.range i.1, List.ofFn fun j => decide (j ∈ C'), i.2.1.map List.length,
    i.2.2 - ∑ j ∈ C', (i.2.1.get j).length)

-- The positions at which the mask of `C'` is true are the positions in `C'`.
private theorem filter_mask {C : List (List ℕ)} (C' : Finset (Fin C.length)) :
    Finset.univ.filter (fun j : Fin C.length =>
      (List.ofFn fun k => decide (k ∈ C')).getD j false = true) = C' := by
  ext j
  simp

/-- **Completeness.** A well-formed instance with a set `C'` of positions whose members cover
`0, …, n - 1` and have total length at most `K` passes the certificate of `C'`. -/
private theorem check_complete {i : MinimumExactCoverInstance} (hw : WellFormed i)
    {C' : Finset (Fin i.2.1.length)} (hcov : ∀ x < i.1, ∃ j ∈ C', x ∈ i.2.1.get j)
    (hsum : ∑ j ∈ C', (i.2.1.get j).length ≤ i.2.2) :
    check i (certificateOf i C') = true := by
  obtain ⟨n, C, K⟩ := i
  dsimp only at C' hcov hsum
  have hw' : ∀ c ∈ C, c.Nodup ∧ ∀ e ∈ c, e < n := hw
  set M := List.ofFn fun j : Fin C.length => decide (j ∈ C') with hMdef
  have hML : M.length = C.length := by simp [hMdef]
  have hpick : (pick (C.map List.length) M).sum = ∑ j ∈ C', (C.get j).length := by
    rw [← sum_filter_length, hMdef, filter_mask]
  simp only [check, certificateOf, ← hMdef, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨fun c hc => ?_, List.length_range⟩, ?_⟩, hML.symm⟩, ?_⟩, fun u hu => ?_⟩, ?_⟩
  · simpa [memberOk] using hw' c hc
  · simp only [increasing, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simp, (zip_iff_isChain n _).mpr ?_⟩
    rw [← List.range_succ]
    exact (List.isChain_range_succ _ n).mpr fun m _ => Nat.lt_succ_self m
  · refine ⟨by simp, fun p hp => ?_⟩
    rw [show C.zip (C.map List.length) = C.map fun c => (c, c.length) by
      simpa using List.zip_map' (f := id) (g := List.length) (l := C)] at hp
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
    rfl
  · obtain ⟨j, hj, hu'⟩ := hcov u (List.mem_range.mp hu)
    have hjM : (j : ℕ) < M.length := by rw [hML]; exact j.isLt
    exact covered_of_getElem j.isLt hjM (by simp [hMdef, hj]) (by simpa using hu')
  · rw [pick_append_true _ _ _ (by simp [hML]), List.sum_append, List.sum_singleton, hpick]
    omega

/-! ### The certificate is short -/

-- Copy of the private lemma `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Same statement and proof as the private lemma `csp_s2_gen_pair` of `BinaryCspCorrect.lean`.
private theorem length_encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

/-- **The certificate is short.** On a bit string `x` that decodes to an instance, the certificate
of a set `C'` of positions whose members cover `0, …, n - 1` is at most `32 (|x| + 1)²` bits
long. -/
private theorem length_certificateOf_le {x : List Bool} {i : MinimumExactCoverInstance}
    (hx : bitDecode x = some i) {C' : Finset (Fin i.2.1.length)}
    (hcov : ∀ x < i.1, ∃ j ∈ C', x ∈ i.2.1.get j) :
    (bitEncode (certificateOf i C')).length ≤ 32 * (x.length + 1) ^ 2 := by
  obtain ⟨n, C, K⟩ := i
  dsimp only at C' hcov
  obtain ⟨Nr, x₁, rfl, hN, hx₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Cr, Kr, rfl, hC, hK⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₁
  set X := (delimit Nr ++ (delimit Cr ++ Kr)).length with hX
  have hXl : X = 2 * Nr.length + 1 + (2 * Cr.length + 1 + Kr.length) := by
    simp [hX, length_delimit]
  set B := X + 1 with hB
  -- the total length of the members is bounded by the raw members
  have htot : (C.map List.length).sum ≤ Cr.length :=
    sum_le_of_decode List.length
      (fun b c hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hC
  have hCl : C.length ≤ B := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hC
    omega
  have hcl : ∀ c ∈ C, c.length < B := fun c hc => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hc)
    omega
  -- every number below `n` lies in a member, so `n` is at most the total length
  have hn : n ≤ B := by
    have hsub : List.range n ⊆ C.flatten := fun y hy => by
      obtain ⟨j, -, hyj⟩ := hcov y (List.mem_range.mp hy)
      exact List.mem_flatten.mpr ⟨C.get j, List.get_mem C j, hyj⟩
    have := ((List.nodup_range).subperm hsub).length_le
    rw [List.length_range, List.length_flatten] at this
    omega
  have hsize : ∀ v : ℕ, v.size ≤ v := fun v => by
    rw [← BinaryNatEncoding.length_encodeNat]
    exact Cslib.Complexity.Karp.EmitSS.encodeNat_length_le v
  have hKs : K.size ≤ B := by
    have := size_decodeNat_le Kr
    rw [decodeNat_eq_of_decode hK] at this
    omega
  have hUe : (bitEncode (List.range n)).length ≤ B * (2 * B + 1) := by
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ B fun v hv => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hn))
    exact (hsize v).trans ((List.mem_range.mp hv).trans_le hn).le
  have hMe : (bitEncode (List.ofFn fun j : Fin C.length => decide (j ∈ C'))).length ≤ 3 * B := by
    rw [length_bitEncode_bits, List.length_ofFn]
    omega
  have hLe : (bitEncode (C.map List.length)).length ≤ B * (2 * B + 1) := by
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ B fun v hv => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hCl))
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
    exact (hsize _).trans (hcl c hc).le
  have hse : (bitEncode (K - ∑ j ∈ C', (C.get j).length)).length ≤ B := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans hKs
  simp only [certificateOf, length_encode_pair]
  have hB1 : 1 ≤ B := by omega
  have hfinal : 2 * (B * (2 * B + 1)) + 1 + (2 * (3 * B) + 1 + (2 * (B * (2 * B + 1)) + 1 + B)) ≤
      32 * B ^ 2 := by
    nlinarith [hB1]
  omega

/-- **MINIMUM EXACT COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minimumExactCover_mem_NP :
    minimumExactCoverDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases hx : bitDecode (α := MinimumExactCoverInstance) x with
  | none =>
    simp [minimumExactCoverDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [minimumExactCoverDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, C', hcov, hsum⟩
      refine ⟨bitEncode (certificateOf i C'), length_certificateOf_le hx hcov, ?_⟩
      rw [verify_of_decode hx (bitDecode_bitEncode _)]
      exact check_complete hw hcov hsum
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumExactCover
