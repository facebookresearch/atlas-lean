/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTestSetDefs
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
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MINIMUM TEST SET belongs to NP

An instance `(n, C, K)` lists tests `C`, and a certificate is a pair `(U, J)` of lists of natural
numbers: `U` lists the elements `0, …, n - 1` in some order, and `J` lists positions in `C` of
the chosen tests. The check `check i (U, J)` asks that the instance is well formed, that `U` has
`n` entries, all below `n` and pairwise distinct (so that `U` lists every element below `n`),
that `J` has at most `K` entries, and that any two distinct entries `a` and `b` of `U` are
separated: some `j` in `J` is a position of `C` whose test contains exactly one of `a` and `b`.
Listing the elements in the certificate keeps the check polynomial in the size of the certificate
when `n` is large. A yes-instance has `n ≤ m + 1`, where `m` is the total number of test entries,
since at most one element lies in no test; so the certificate stays short.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance
  (the chosen tests are those at the positions of `J` below `|C|`, each taken once), and a
  well-formed instance whose tests at positions `J`, at most `K` of them, separate every pair
  passes the certificate `(0, …, n - 1; J)`, which has at most `7 (|x| + 1)²` bits on an encoding
  `x` (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. Repeated entries are found by the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` once every binary entry is written
  canonically (`Cslib.Complexity.FramedCNF.normalizeNat`, mapped over the frames with
  `Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`), since the input may write one number
  in several ways.
* `minimumTestSet_mem_NP`: MINIMUM TEST SET belongs to NP.

The structure of the verifier and of its proofs follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and the scan that writes a binary
entry canonically is the one of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSet

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyPair)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a list `U` of the elements below `n`, and positions `J` of chosen tests. -/
private abbrev Certificate := List ℕ × List ℕ

/-- The test at position `j` of `C` separates `a` and `b`: `j` is a position of `C`, and the test
there contains exactly one of `a` and `b`. -/
private def separates (C : List (List ℕ)) (a b j : ℕ) : Bool :=
  decide (j < C.length) && (decide (a ∈ C.getD j []) != decide (b ∈ C.getD j []))

/-- The check of a certificate `(U, J)` against a decoded instance `(n, C, K)`. -/
private def check (i : MinimumTestSetInstance) (c : Certificate) : Bool :=
  i.2.1.all (fun s => decide s.Nodup && s.all fun e => decide (e < i.1)) &&
    decide c.1.Nodup && c.1.all (fun u => decide (u < i.1)) && decide (c.1.length = i.1) &&
    decide (c.2.length ≤ i.2.2) &&
    c.1.all fun a => c.1.all fun b => decide (a = b) || c.2.any (separates i.2.1 a b)

/-- A duplicate-free list of `n` numbers below `n` lists every number below `n`. -/
private theorem mem_of_nodup {U : List ℕ} {n : ℕ} (hU : U.Nodup) (hlt : ∀ u ∈ U, u < n)
    (hlen : U.length = n) {a : ℕ} (ha : a < n) : a ∈ U := by
  have hsub : U.toFinset ⊆ Finset.range n := fun u hu =>
    Finset.mem_range.mpr (hlt u (List.mem_toFinset.mp hu))
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range, List.toFinset_card_of_nodup hU, hlen])
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr ha)

/-- Positions `J` in `C` pick out a sublist of `C` with at most `|J|` entries that contains the
test at each position of `J` below `|C|`. -/
private theorem exists_sublist (C : List (List ℕ)) (J : List ℕ) :
    ∃ T : List (List ℕ), T.Sublist C ∧ T.length ≤ J.length ∧
      ∀ j ∈ J, (hj : j < C.length) → C[j] ∈ T := by
  classical
  let I := (List.finRange C.length).filter fun k : Fin C.length => decide ((k : ℕ) ∈ J)
  refine ⟨I.map C.get, ?_, ?_, ?_⟩
  · have h := (List.filter_sublist (p := fun k : Fin C.length => decide ((k : ℕ) ∈ J))
      (l := List.finRange C.length)).map C.get
    rwa [List.map_get_finRange] at h
  · rw [List.length_map]
    have hnd : (I.map Fin.val).Nodup := ((List.nodup_finRange _).filter _).map Fin.val_injective
    have hsub : I.map Fin.val ⊆ J := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
      simpa using (List.mem_filter.mp hk).2
    simpa using (hnd.subperm hsub).length_le
  · intro j hj hjC
    exact List.mem_map.mpr ⟨⟨j, hjC⟩,
      List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hj⟩, by simp⟩

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : MinimumTestSetInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MinimumTestSetFeasible i := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨U, J⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨hwf, hU⟩, hlt⟩, hlen⟩, hK⟩, hsep⟩ := h
  refine ⟨fun s hs => ⟨(hwf s hs).1, (hwf s hs).2⟩, ?_⟩
  obtain ⟨T, hT, hTlen, hmem⟩ := exists_sublist C J
  refine ⟨T, hT, hTlen.trans hK, fun a ha b hb hab => ?_⟩
  rcases hsep a (mem_of_nodup hU hlt hlen ha) b (mem_of_nodup hU hlt hlen hb) with h | h
  · exact absurd h hab
  · obtain ⟨j, hj, hs⟩ := List.any_eq_true.mp h
    simp only [separates, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hs
    obtain ⟨hjC, hne⟩ := hs
    refine ⟨C[j], hmem j hj hjC, ?_⟩
    rw [List.getD_eq_getElem _ _ hjC] at hne
    by_cases ha' : a ∈ C[j] <;> by_cases hb' : b ∈ C[j] <;> simp_all

/-- A sublist `T` of `C` is the list of the tests at some positions `J` in `C`, with one position
for each entry of `T`. -/
private theorem exists_positions {T C : List (List ℕ)} (h : T.Sublist C) :
    ∃ J : List ℕ, J.length = T.length ∧ (∀ j ∈ J, j < C.length) ∧
      ∀ s ∈ T, ∃ j ∈ J, C.getD j [] = s := by
  induction h with
  | slnil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a _ ih =>
    obtain ⟨J, hlen, hlt, hmem⟩ := ih
    refine ⟨J.map (· + 1), by simp [hlen], ?_, ?_⟩
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
      simpa using hlt k hk
    · intro s hs
      obtain ⟨j, hj, rfl⟩ := hmem s hs
      exact ⟨j + 1, List.mem_map_of_mem hj, by simp⟩
  | cons_cons a _ ih =>
    obtain ⟨J, hlen, hlt, hmem⟩ := ih
    refine ⟨0 :: J.map (· + 1), by simp [hlen], ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simp
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
        simpa using hlt k hk
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨0, List.mem_cons_self, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := hmem s hs
        exact ⟨j + 1, List.mem_cons_of_mem _ (List.mem_map_of_mem hj), by simp⟩

/-- **Completeness.** A well-formed instance whose tests at positions `J` in `C` separate every
pair, with at most `K` positions, passes the certificate `(0, …, n - 1; J)`. -/
private theorem check_complete {i : MinimumTestSetInstance} (hw : WellFormed i)
    {T : List (List ℕ)} (hTK : T.length ≤ i.2.2)
    (hsep : ∀ a < i.1, ∀ b < i.1, a ≠ b → ∃ s ∈ T, (a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s))
    {J : List ℕ} (hJ : J.length = T.length) (hJC : ∀ j ∈ J, j < i.2.1.length)
    (hJT : ∀ s ∈ T, ∃ j ∈ J, i.2.1.getD j [] = s) :
    check i (List.range i.1, J) = true := by
  obtain ⟨n, C, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.mem_range]
  refine ⟨⟨⟨⟨⟨fun s hs => ⟨(hw s hs).1, (hw s hs).2⟩, List.nodup_range⟩, fun u hu => hu⟩,
    List.length_range⟩, hJ ▸ hTK⟩, fun a ha b hb => ?_⟩
  by_cases hab : a = b
  · exact Or.inl hab
  · right
    obtain ⟨s, hs, hd⟩ := hsep a ha b hb hab
    obtain ⟨j, hj, hjs⟩ := hJT s hs
    refine List.any_eq_true.mpr ⟨j, hj, ?_⟩
    have hjC : j < C.length := hJC j hj
    have hjs' : C.getD j [] = s := hjs
    simp only [separates, hjC, decide_true, Bool.true_and, hjs', bne_iff_ne, ne_eq,
      decide_eq_decide]
    tauto

/-! ### The check on raw bit strings -/

-- The scan that writes a binary entry canonically: it copies the entry and appends `true` when
-- the last bit is `false`.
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

/-- The frames of a bit string, with each payload written as a canonical binary number. -/
private def canonFrames : List Bool → List Bool := frameMap natStep natFinish none

-- On the raw payload of a list of natural numbers, the canonical frames are its encoding.
private theorem canonFrames_eq {t : List Bool} {s : List ℕ} (h : bitDecode t = some s) :
    canonFrames t = bitEncode s := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, canonFrames, frameMap_frames, encode_decoded_nat_blocks]
  simp only [scan_nat]

/-- The entries of a raw payload of a list of natural numbers are pairwise distinct: no
canonical frame occurs twice. -/
private def nodupRaw (t : List Bool) : Bool :=
  FrameCount.countCheck false (canonFrames t) [true, true]

-- Distinct entries, read on the raw payload. This lemma is kept private here; a general version
-- may come with other work on the frame-multiplicity check.
private theorem nodupRaw_eq {t : List Bool} {s : List ℕ} (h : bitDecode t = some s) :
    nodupRaw t = decide s.Nodup := by
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  have he : bitEncode s = ((s.map encodeNat).map delimit).flatten := rfl
  rw [nodupRaw, canonFrames_eq h, he, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro hc e
    by_cases he : e ∈ s
    · have := hc e he
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
        not_le] at this
      omega
    · simp [List.count_eq_zero_of_not_mem he]
  · intro hc e _
    have := hc e
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

/-- A raw test `t`, read with the bound `N`: distinct entries, all below `N`. -/
private def testOkRaw (N t : List Bool) : Bool :=
  nodupRaw t && allF (fun N e => decide (decodeNat e < decodeNat N)) N t

/-- The number `a` is an entry of the raw test `t`. -/
private def memRaw (a t : List Bool) : Bool :=
  anyF (fun a e => decide (decodeNat e = decodeNat a)) a t

/-- The test at position `j` separates `a` and `b`, read on `delimit a ++ delimit b ++ C`. -/
private def separatesRaw (c j : List Bool) : Bool :=
  frameLt j (afterFrame (afterFrame c)) &&
    (memRaw (firstFrame c) (frameAt j (afterFrame (afterFrame c))) !=
      memRaw (firstFrame (afterFrame c)) (frameAt j (afterFrame (afterFrame c))))

/-- The entries `a` and `b` are equal or separated by a test at a position in `J`, read on
`delimit a ++ delimit C ++ J`. -/
private def pairOkRaw (c b : List Bool) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat b) ||
    anyF separatesRaw (delimit (firstFrame c) ++ (delimit b ++ firstFrame (afterFrame c)))
      (afterFrame (afterFrame c))

/-- The entry `a` is equal to or separated from each entry of `U`, read on
`delimit U ++ delimit C ++ J`. -/
private def rowOkRaw (c a : List Bool) : Bool :=
  allF pairOkRaw (delimit a ++ afterFrame c) (firstFrame c)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF testOkRaw (firstFrame x) (firstFrame (afterFrame x)) && nodupRaw (firstFrame w) &&
    allF (fun N u => decide (decodeNat u < decodeNat N)) (firstFrame x) (firstFrame w) &&
    frameCountEq (firstFrame x) (firstFrame w) &&
    !frameLt (afterFrame (afterFrame x)) (afterFrame w) &&
    allF rowOkRaw
      (delimit (firstFrame w) ++ (delimit (firstFrame (afterFrame x)) ++ afterFrame w))
      (firstFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumTestSetInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem testOkRaw_eq (N t : List Bool) {s : List ℕ} (h : bitDecode t = some s) :
    testOkRaw N t = (decide s.Nodup && s.all fun e => decide (e < decodeNat N)) := by
  rw [testOkRaw, nodupRaw_eq h]
  rw [allF_decode h fun e v he => by rw [Option.some.inj he]]

private theorem memRaw_eq (a t : List Bool) {s : List ℕ} (h : bitDecode t = some s) :
    memRaw a t = decide (decodeNat a ∈ s) := by
  rw [memRaw, anyF_decode (Q := fun e => decide (e = decodeNat a)) h
    fun e v he => by rw [Option.some.inj he]]
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp

private theorem separatesRaw_eq (a b Cw j : List Bool) {C : List (List ℕ)}
    (hC : bitDecode Cw = some C) :
    separatesRaw (delimit a ++ (delimit b ++ Cw)) j =
      separates C (decodeNat a) (decodeNat b) (decodeNat j) := by
  simp only [separatesRaw, firstFrame_delimit, afterFrame_delimit, separates, frameLt_decode hC]
  by_cases hj : decodeNat j < C.length
  · have ht := frameAt_decode hC hj
    rw [memRaw_eq _ _ ht, memRaw_eq _ _ ht, List.getD_eq_getElem _ _ hj]
  · simp [hj]

private theorem pairOkRaw_eq (a b Cw Jw : List Bool) {C : List (List ℕ)} {J : List ℕ}
    (hC : bitDecode Cw = some C) (hJ : bitDecode Jw = some J) :
    pairOkRaw (delimit a ++ (delimit Cw ++ Jw)) b =
      (decide (decodeNat a = decodeNat b) || J.any (separates C (decodeNat a) (decodeNat b))) := by
  simp only [pairOkRaw, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode hJ fun j k hj => by rw [separatesRaw_eq _ _ _ _ hC, Option.some.inj hj]]

private theorem rowOkRaw_eq (a Uw Cw Jw : List Bool) {U : List ℕ} {C : List (List ℕ)}
    {J : List ℕ} (hU : bitDecode Uw = some U) (hC : bitDecode Cw = some C)
    (hJ : bitDecode Jw = some J) :
    rowOkRaw (delimit Uw ++ (delimit Cw ++ Jw)) a =
      U.all fun v => decide (decodeNat a = v) || J.any (separates C (decodeNat a) v) := by
  simp only [rowOkRaw, firstFrame_delimit, afterFrame_delimit]
  rw [allF_decode hU fun b v hb => by rw [pairOkRaw_eq _ _ _ _ hC hJ, Option.some.inj hb]]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MinimumTestSetInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨U, J⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hU, hJ⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  simp only [checkRaw, check]
  rw [allF_decode hC fun t s ht => testOkRaw_eq _ t ht, nodupRaw_eq hU,
    allF_decode hU fun u v hu => by rw [Option.some.inj hu], frameCountEq_decode hU,
    frameLt_decode hJ, allF_decode hU fun a u ha => by rw [rowOkRaw_eq _ _ _ _ hU hC hJ,
      Option.some.inj ha], en, ek]
  congr 2
  cases hlt : decide (K < J.length) <;> simp_all

private theorem verify_of_decode {x w : List Bool} {i : MinimumTestSetInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MinimumTestSetInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyNodupRaw {t : List Bool → List Bool} (ht : IsPolyTime t) :
    IsPolyTime fun s => nodupRaw (t s) :=
  (polyPair (ht.comp (polyFrameMap natStep natFinish none))
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMem {a t : List Bool → List Bool} (ha : IsPolyTime a) (ht : IsPolyTime t) :
      IsPolyTime fun s => memRaw (a s) (t s) :=
    polyAnyF (P := fun a e => decide (decodeNat e = decodeNat a)) (polyNatEq hA hF) ha ht
  have hTest : IsPolyTime fun s => testOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNodupRaw hA)
      (polyAllF (P := fun N e => decide (decodeNat e < decodeNat N)) (polyNatLt hA hF) hF hA)
  have hCs : IsPolyTime fun s => afterFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hA
  have hAt := polyFrameAt hA hCs
  have hSep : IsPolyTime fun s => separatesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt hA hCs)
      (combine bne (hMem (hF.comp hF) hAt) (hMem ((hF.comp hA).comp hF) hAt))
  have hPair : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hF.comp hF) hA)
      (polyAnyF hSep (polyPack (hF.comp hF) (polyPack hA ((hF.comp hA).comp hF)))
        ((hF.comp hA).comp hA))
  have hRow : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    polyAllF hPair (polyPack hA (hF.comp hA)) (hF.comp hF)
  have hN := hX.comp hF
  have hC := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hU := hW.comp hF
  have hJ := hW.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF hTest hN hC) (polyNodupRaw hU))
    (polyAllF (P := fun N u => decide (decodeNat u < decodeNat N)) (polyNatLt hA hF) hN hU))
    (polyFrameCountEq hN hU)) (polyNotB (polyFrameLt hK hJ)))
    (polyAllF hRow (polyPack hU (polyPack hC hJ)) hU)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MinimumTestSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- In a feasible instance at most one element lies in no test, so `n` is at most one more than
-- the number of test entries.
private theorem le_length_flatten_add_one {i : MinimumTestSetInstance}
    (hf : MinimumTestSetFeasible i) : i.1 ≤ i.2.1.flatten.length + 1 := by
  classical
  obtain ⟨n, C, K⟩ := i
  obtain ⟨T, hT, -, hsep⟩ := hf
  have hout : ((Finset.range n).filter fun a => a ∉ C.flatten).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    by_contra hab
    obtain ⟨s, hs, hd⟩ := hsep a ha.1 b hb.1 hab
    have hsC := hT.subset hs
    rcases hd with ⟨has, -⟩ | ⟨-, hbs⟩
    · exact ha.2 (List.mem_flatten.mpr ⟨s, hsC, has⟩)
    · exact hb.2 (List.mem_flatten.mpr ⟨s, hsC, hbs⟩)
  have hin : ((Finset.range n).filter fun a => a ∈ C.flatten).card ≤ C.flatten.length :=
    (Finset.card_le_card fun a ha => List.mem_toFinset.mpr (Finset.mem_filter.mp ha).2).trans
      (List.toFinset_card_le _)
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range n)
    (fun a => a ∈ C.flatten)
  rw [Finset.card_range] at hsum
  dsimp only
  omega

/-- **The certificate is short.** On an encoding `x` of a feasible instance, the certificate
`(0, …, n - 1; J)` with at most `|C|` positions of `C` has at most `7 (|x| + 1)²` bits. -/
private theorem length_certificate_le {x : List Bool} {i : MinimumTestSetInstance}
    (hx : bitDecode x = some i) (hf : MinimumTestSetFeasible i) {J : List ℕ}
    (hJ : J.length ≤ i.2.1.length) (hJC : ∀ j ∈ J, j < i.2.1.length) :
    (bitEncode ((List.range i.1, J) : Certificate)).length ≤ 7 * (x.length + 1) ^ 2 := by
  have hn := le_length_flatten_add_one hf
  obtain ⟨n, C, K⟩ := i
  dsimp only at hn hJ hJC ⊢
  have hC : C.length ≤ x.length := decoded_middle_list_length_le hx
  have hflat : C.flatten.length ≤ x.length := by
    obtain ⟨Np, r, rfl, -, hr⟩ := decoded_pair_parts hx
    obtain ⟨Cp, Kp, rfl, hCp, -⟩ := decoded_pair_parts hr
    have := sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb) hCp
    simp only [List.length_flatten, List.length_append, length_delimit]
    omega
  have hU := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    (fun a ha => List.mem_range.mp ha)
  have hJ' := bounded_nat_list_encode_length_le J C.length hJ hJC
  change (delimit (bitEncode (List.range n)) ++ bitEncode J).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₁ : n * (2 * n + 1) ≤ (x.length + 1) * (2 * (x.length + 1) + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : C.length * (2 * C.length + 1) ≤ x.length * (2 * x.length + 1) :=
    Nat.mul_le_mul hC (by omega)
  nlinarith

/-- **MINIMUM TEST SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minimumTestSet_mem_NP :
    minimumTestSetDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 7 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumTestSetInstance) x with
  | none =>
    simp [minimumTestSetDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [minimumTestSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨T, hT, hTK, hsep⟩ := hf
      obtain ⟨J, hJ, hJC, hJT⟩ := exists_positions hT
      refine ⟨bitEncode ((List.range i.1, J) : Certificate), ?_, ?_⟩
      · simpa using length_certificate_le hx ⟨T, hT, hTK, hsep⟩ (hJ ▸ hT.length_le) hJC
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hTK hsep hJ hJC hJT
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSet
