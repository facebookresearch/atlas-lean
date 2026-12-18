/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ConsistentFaultSetDefs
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
# CONSISTENT FAULT SET belongs to NP

A certificate is a list `C` of units, read as the faulty ones. The check `check i C` asks that
every test names two different units below `n`, that no arc is listed twice, that `t` is
positive, that `C` has at most `t` entries, and that every test `((u, v), a)` agrees with `C`:
`u` occurs in `C`, or the outcome `a` is `true` exactly when `v` occurs in `C`. Units are only
compared, never enumerated, so the certificate stays short although `n` and `t` are written in
binary.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  consistent fault set of at most `t` units, the units below `n` that occur in `C`; and a
  consistent fault set `F` of at most `t` units of a well-formed instance gives a passing
  certificate, the units of `F` that occur in some test, which has at most `6 (|x| + 1)²` bits on
  an encoding `x` (`length_certificateOf_le_of_decode`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`; `checkRaw_eq` relates it to
  `check`. A raw test is `δ(δ(U) ++ V) ++ [a]`, where `δ(p)` is the self-delimiting frame
  `delimit p` of a bit string `p` and `U` and `V` are the raw codes of the two units. To test that
  no arc is listed twice, a finite-state scan mapped over the frames of the tests
  (`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`) writes each arc with the canonical
  binary codes of its two units, and the multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` asks that no code occurs twice. The
  codes are made canonical first because one unit has several raw forms: a binary payload whose
  last bit is `0` decodes as if a final `1` followed it.
* `consistentFaultSet_mem_NP`: CONSISTENT FAULT SET belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsistentFaultSet

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)

/-! ### The check on decoded instances -/

/-- The certificate: the units read as faulty. -/
private abbrev Certificate := List ℕ

/-- The unit `k` occurs in the certificate `C`. -/
private def memB (C : Certificate) (k : ℕ) : Bool :=
  C.any fun f => decide (f = k)

/-- A test names two different units below `n`. -/
private def testOk (n : ℕ) (e : (ℕ × ℕ) × Bool) : Bool :=
  decide (e.1.1 < n) && decide (e.1.2 < n) && !decide (e.1.1 = e.1.2)

/-- A test `((u, v), a)` agrees with the certificate `C`: `u` occurs in `C`, or `a` is `true`
exactly when `v` occurs in `C`. -/
private def testAgrees (C : Certificate) (e : (ℕ × ℕ) × Bool) : Bool :=
  memB C e.1.1 || (if e.2 then memB C e.1.2 else !memB C e.1.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : ConsistentFaultSetInstance) (C : Certificate) : Bool :=
  i.2.1.all (testOk i.1) && decide (i.2.1.map Prod.fst).Nodup && decide (0 < i.2.2) &&
    decide (C.length ≤ i.2.2) && i.2.1.all (testAgrees C)

private theorem memB_eq_true {C : Certificate} {k : ℕ} : memB C k = true ↔ k ∈ C := by
  simp [memB]

/-- **Soundness.** A passing certificate gives a well-formed instance with a consistent fault set
of at most `t` units. -/
private theorem check_sound {i : ConsistentFaultSetInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ ConsistentFaultSetFeasible i := by
  classical
  obtain ⟨n, tests, t⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hok, hnd⟩, ht⟩, hC⟩, hag⟩ := h
  refine ⟨⟨fun e he => ?_, hnd, ht⟩, Finset.univ.filter (fun k : Fin n => k.val ∈ C), ?_, ?_⟩
  · have := hok e he
    simp only [testOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · calc (Finset.univ.filter fun k : Fin n => k.val ∈ C).card ≤ C.toFinset.card :=
          Finset.card_le_card_of_injOn Fin.val (fun k hk => by simpa using hk)
            (fun a _ b _ hab => Fin.ext hab)
      _ ≤ C.length := List.toFinset_card_le C
      _ ≤ t := hC
  · intro e he h1 h2 hu
    have hu' : e.1.1 ∉ C := fun h => hu (by simpa using h)
    have hagr := hag e he
    simp only [testAgrees, Bool.or_eq_true, memB_eq_true, hu', false_or] at hagr
    constructor
    · intro hv
      have hv' : e.1.2 ∈ C := by simpa using hv
      have hmv : memB C e.1.2 = true := memB_eq_true.2 hv'
      cases ha : e.2 with
      | true => rfl
      | false => simp [ha, hmv] at hagr
    · intro hv
      have hv' : e.1.2 ∉ C := fun h => hv (by simpa using h)
      cases ha : e.2 with
      | true => simp [ha, memB_eq_true, hv'] at hagr
      | false => rfl

/-- The units of the tests: their testers, then the units they test. -/
private def units (tests : List ((ℕ × ℕ) × Bool)) : List ℕ :=
  tests.map (·.1.1) ++ tests.map (·.1.2)

/-- The certificate of a fault set `F`: its units that occur in some test. -/
private noncomputable def certificateOf {n : ℕ} (tests : List ((ℕ × ℕ) × Bool))
    (F : Finset (Fin n)) : Certificate :=
  ((F.filter fun k => k.val ∈ units tests).toList).map Fin.val

private theorem mem_certificateOf {n : ℕ} {tests : List ((ℕ × ℕ) × Bool)} {F : Finset (Fin n)}
    {c : ℕ} : c ∈ certificateOf tests F ↔ ∃ h : c < n, (⟨c, h⟩ : Fin n) ∈ F ∧ c ∈ units tests := by
  simp only [certificateOf, List.mem_map, Finset.mem_toList, Finset.mem_filter]
  constructor
  · rintro ⟨k, ⟨hk, hu⟩, rfl⟩
    exact ⟨k.isLt, hk, hu⟩
  · rintro ⟨h, hk, hu⟩
    exact ⟨⟨c, h⟩, ⟨hk, hu⟩, rfl⟩

private theorem length_certificateOf {n : ℕ} (tests : List ((ℕ × ℕ) × Bool))
    (F : Finset (Fin n)) :
    (certificateOf tests F).length = (F.filter fun k => k.val ∈ units tests).card := by
  simp [certificateOf]

/-- **Completeness.** A consistent fault set of at most `t` units of a well-formed instance gives
a passing certificate. -/
private theorem check_complete {i : ConsistentFaultSetInstance} (hw : WellFormed i)
    {F : Finset (Fin i.1)} (hF : F.card ≤ i.2.2)
    (hc : ∀ e ∈ i.2.1, ∀ (h1 : e.1.1 < i.1) (h2 : e.1.2 < i.1), (⟨e.1.1, h1⟩ : Fin i.1) ∉ F →
      ((⟨e.1.2, h2⟩ : Fin i.1) ∈ F → e.2 = true) ∧ ((⟨e.1.2, h2⟩ : Fin i.1) ∉ F → e.2 = false)) :
    check i (certificateOf i.2.1 F) = true := by
  classical
  obtain ⟨n, tests, t⟩ := i
  obtain ⟨hunits, hnd, ht⟩ := hw
  dsimp only at hunits hnd ht hF hc ⊢
  -- A unit of a test occurs in the certificate exactly when it is in `F`.
  have hmem : ∀ e ∈ tests, ∀ (j : ℕ) (hj : j < n), (j = e.1.1 ∨ j = e.1.2) →
      (memB (certificateOf tests F) j = true ↔ (⟨j, hj⟩ : Fin n) ∈ F) := by
    intro e he j hj hje
    rw [memB_eq_true, mem_certificateOf]
    constructor
    · rintro ⟨_, hk, _⟩
      exact hk
    · intro hk
      refine ⟨hj, hk, ?_⟩
      simp only [units, List.mem_append, List.mem_map]
      rcases hje with rfl | rfl
      · exact Or.inl ⟨e, he, rfl⟩
      · exact Or.inr ⟨e, he, rfl⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨fun e he => ?_, hnd⟩, ht⟩, ?_⟩, fun e he => ?_⟩
  · obtain ⟨h1, h2, h12⟩ := hunits e he
    simp [testOk, h1, h2, h12]
  · rw [length_certificateOf]
    exact (Finset.card_filter_le _ _).trans hF
  · obtain ⟨h1, h2, -⟩ := hunits e he
    have hu := hmem e he e.1.1 h1 (Or.inl rfl)
    have hv := hmem e he e.1.2 h2 (Or.inr rfl)
    simp only [testAgrees, Bool.or_eq_true]
    by_cases hF1 : (⟨e.1.1, h1⟩ : Fin n) ∈ F
    · exact Or.inl (hu.2 hF1)
    · right
      obtain ⟨hin, hout⟩ := hc e he h1 h2 hF1
      by_cases hF2 : (⟨e.1.2, h2⟩ : Fin n) ∈ F
      · simp [hin hF2, hv.2 hF2]
      · have hv' : memB (certificateOf tests F) e.1.2 = false := by
          cases hb : memB (certificateOf tests F) e.1.2 with
          | false => rfl
          | true => exact absurd (hv.1 hb) hF2
        simp [hout hF2, hv']

/-! ### The canonical codes of the arcs -/

-- The step of `firstFrame`, which copies the payload of the first frame of its input.
private def firstStep : Option Bool → Bool → Option Bool × List Bool := fun q b =>
  match q with
  | none => (none, [])
  | some false => (if b then some true else none, [])
  | some true => (some false, [b])

private theorem scan_firstStep : scan firstStep (fun _ => []) (some false) = firstFrame := rfl

-- The scan that writes a raw arc `δ(U) ++ V` with the canonical binary codes of its units. The
-- state records whether `V` is being read, whether a payload bit of `δ(U)` is due, and whether the
-- last payload bit read was `false`, after which the canonical code has a final `true`.
private def arcStep : Bool × Bool × Bool → Bool → (Bool × Bool × Bool) × List Bool
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false => ((true, false, false), (if l then [true, true] else []) ++ [false])
  | (false, true, _), u => ((false, false, !u), [true, u])
  | (true, d, _), v => ((true, d, !v), [v])

private def arcFinish : Bool × Bool × Bool → List Bool
  | (true, _, l) => if l then [true] else []
  | (false, _, _) => []

-- Whether the last bit of `p` is `false`, or `l` when `p` is empty.
private def lastFalse (p : List Bool) (l : Bool) : Bool :=
  (p.getLast?.map (!·)).getD l

private theorem lastFalse_cons (b : Bool) (p : List Bool) (l : Bool) :
    lastFalse (b :: p) l = lastFalse p (!b) := by
  cases h : p.getLast? <;> simp [lastFalse, List.getLast?_cons, h]

private theorem scan_arcStep_left (U rest : List Bool) (l : Bool) :
    scan arcStep arcFinish (false, false, l) (delimit U ++ rest) =
      U.flatMap (fun b => [true, b]) ++ (if lastFalse U l then [true, true] else []) ++ [false] ++
        scan arcStep arcFinish (true, false, false) rest := by
  induction U generalizing l with
  | nil => cases l <;> simp [delimit, scan, arcStep, lastFalse]
  | cons b U ih =>
    simp only [delimit, List.cons_append, scan, arcStep, List.nil_append, ih, lastFalse_cons,
      List.flatMap_cons, List.append_assoc, List.cons_append]

private theorem scan_arcStep_right (V : List Bool) (d l : Bool) :
    scan arcStep arcFinish (true, d, l) V = V ++ (if lastFalse V l then [true] else []) := by
  induction V generalizing l with
  | nil => cases l <;> simp [scan, arcFinish, lastFalse]
  | cons v V ih => simp [scan, arcStep, ih, lastFalse_cons]

private theorem lastFalse_false (p : List Bool) :
    lastFalse p false = decide (p.getLast? = some false) := by
  cases h : p.getLast? with
  | none => simp [lastFalse, h]
  | some c => cases c <;> simp [lastFalse, h]

-- The scan sends a raw arc to the canonical encoding of the decoded arc.
private theorem scan_arcStep {P : List Bool} {a : ℕ × ℕ} (h : bitDecode P = some a) :
    scan arcStep arcFinish (false, false, false) P = bitEncode a := by
  obtain ⟨u, v⟩ := a
  obtain ⟨U, V, rfl, hU, hV⟩ := decoded_pair_parts h
  have hu : decodeNat U = u := Option.some.inj hU
  have hv : decodeNat V = v := Option.some.inj hV
  have he : bitEncode (u, v) = delimit (normalizeNat U) ++ normalizeNat V := by
    rw [normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode, hu, hv]
    rfl
  rw [he, scan_arcStep_left, scan_arcStep_right, lastFalse_false, lastFalse_false]
  have hd (p : List Bool) : delimit p = p.flatMap (fun b => [true, b]) ++ [false] := by
    simpa [delimit] using delimit_append p []
  rw [hd]
  unfold normalizeNat
  split_ifs <;> simp_all

-- A decoded list is the concatenation of the frames of raw payloads, one per element, each
-- decoding to its element.
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

/-- The frames of the canonical codes of the arcs of a list of raw tests. -/
private def codesRaw : List Bool → List Bool :=
  frameMap arcStep arcFinish (false, false, false) ∘ frameMap firstStep (fun _ => []) (some false)

private theorem polyCodesRaw : IsPolyTime codesRaw :=
  (polyFrameMap _ _ _).comp (polyFrameMap _ _ _)

private theorem codesRaw_eq {x : List Bool} {tests : List ((ℕ × ℕ) × Bool)}
    (h : bitDecode x = some tests) :
    codesRaw x = ((tests.map Prod.fst).map fun a => delimit (bitEncode a)).flatten := by
  obtain ⟨ps, rfl, hps⟩ := list_parts h
  simp only [codesRaw, Function.comp_apply]
  rw [frameMap_frames, scan_firstStep]
  have hm : (ps.map fun p => delimit (firstFrame p)) = (ps.map firstFrame).map delimit := by
    simp [List.map_map, Function.comp_def]
  rw [hm, frameMap_frames]
  congr 1
  clear h
  induction hps with
  | nil => rfl
  | @cons p e ps tests hpe _ ih =>
    obtain ⟨⟨u, v⟩, a⟩ := e
    have hP := (decode_pair_fields hpe).1
    simp [scan_arcStep hP, ih]

-- On the frames of the canonical codes of a list of arcs, the multiplicity check says that no arc
-- occurs twice.
private theorem countCheck_codes (ps : List (ℕ × ℕ)) :
    FrameCount.countCheck false (ps.map fun a => delimit (bitEncode a)).flatten [true, true] =
      decide ps.Nodup := by
  have hm : (ps.map fun a => delimit (bitEncode a)) = (ps.map bitEncode).map delimit := by
    simp [List.map_map, Function.comp_def]
  have hinj : Function.Injective (bitEncode (α := ℕ × ℕ)) :=
    Function.LeftInverse.injective (g := fun x => (bitDecode x).getD (0, 0))
      (fun a => by simp [bitDecode_bitEncode])
  rw [hm, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ ps
    · have := h a ha
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
        not_le] at this
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro h a _
    have := h a
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

/-! ### The check on raw bit strings -/

/-- A raw test `e = δ(δ(U) ++ V) ++ [a]`, read on `delimit N ++ e`: its units `U` and `V` are
below `N` and differ. -/
private def testOkRaw (N e : List Bool) : Bool :=
  decide (decodeNat (firstFrame (firstFrame e)) < decodeNat N) &&
    decide (decodeNat (afterFrame (firstFrame e)) < decodeNat N) &&
    !decide (decodeNat (firstFrame (firstFrame e)) = decodeNat (afterFrame (firstFrame e)))

/-- The unit `k` occurs in the raw certificate `w`. -/
private def memRaw (w k : List Bool) : Bool :=
  anyF (fun k f => decide (decodeNat f = decodeNat k)) k w

/-- A raw test `e = δ(δ(U) ++ V) ++ [a]` agrees with the raw certificate `w`, read on
`delimit w ++ e`. -/
private def agreesRaw (w e : List Bool) : Bool :=
  memRaw w (firstFrame (firstFrame e)) ||
    (if (afterFrame e).headD false then memRaw w (afterFrame (firstFrame e))
      else !memRaw w (afterFrame (firstFrame e)))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF testOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    FrameCount.countCheck false (codesRaw (firstFrame (afterFrame x))) [true, true] &&
    !(afterFrame (afterFrame x)).isEmpty && !frameLt (afterFrame (afterFrame x)) w &&
    allF agreesRaw w (firstFrame (afterFrame x))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ConsistentFaultSetInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem testOkRaw_eq (N e : List Bool) {test : (ℕ × ℕ) × Bool}
    (he : bitDecode e = some test) : testOkRaw N e = testOk (decodeNat N) test := by
  obtain ⟨⟨u, v⟩, a⟩ := test
  obtain ⟨hP, -⟩ := decode_pair_fields he
  obtain ⟨hU, hV⟩ := decode_pair_fields hP
  simp only [testOkRaw, testOk, decodeNat_eq_of_decode hU, decodeNat_eq_of_decode hV]

private theorem memRaw_eq {w : List Bool} {C : Certificate} (hw : bitDecode w = some C)
    (k : List Bool) : memRaw w k = memB C (decodeNat k) :=
  anyF_decode hw fun f c hf => by rw [decodeNat_eq_of_decode hf]

private theorem agreesRaw_eq {w e : List Bool} {C : Certificate} {test : (ℕ × ℕ) × Bool}
    (hw : bitDecode w = some C) (he : bitDecode e = some test) :
    agreesRaw w e = testAgrees C test := by
  obtain ⟨⟨u, v⟩, a⟩ := test
  obtain ⟨hP, ha⟩ := decode_pair_fields he
  obtain ⟨hU, hV⟩ := decode_pair_fields hP
  simp only [agreesRaw, testAgrees, memRaw_eq hw, decodeNat_eq_of_decode hU,
    decodeNat_eq_of_decode hV, bool_eq_of_decode ha, List.headD_cons]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ConsistentFaultSetInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : checkRaw x w = check i C := by
  obtain ⟨n, tests, t⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hT, hK⟩ := decode_pair_fields hx₁
  have hpos (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
    cases p with
    | nil => rfl
    | cons b r =>
      have h0 : decodeNat (b :: r) ≠ 0 := fun h =>
        List.cons_ne_nil b r ((decodeNat_eq_zero_iff _).1 h)
      simp [Nat.pos_iff_ne_zero, h0]
  simp only [checkRaw, check]
  rw [allF_decode hT (fun e test he => testOkRaw_eq _ e he), codesRaw_eq hT, countCheck_codes,
    frameLt_decode hw, allF_decode hT (fun e test he => agreesRaw_eq hw he), hpos,
    decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hK]
  simp only [← decide_not, Nat.not_lt]

private theorem verify_of_decode {x w : List Bool} {i : ConsistentFaultSetInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    verify (x, w) = check i C := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ConsistentFaultSetInstance) x = none) (w : List Bool) :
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
  have hU : IsPolyTime fun s => firstFrame (firstFrame (afterFrame s)) := (hA.comp hF).comp hF
  have hV : IsPolyTime fun s => afterFrame (firstFrame (afterFrame s)) := (hA.comp hF).comp hA
  have hTest : IsPolyTime fun s => testOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt hU hF) (polyNatLt hV hF))
      (polyNotB (polyNatEq hU hV))
  have hEq : IsPolyTime fun s => decide (decodeNat (afterFrame s) = decodeNat (firstFrame s)) :=
    polyNatEq hA hF
  have hMemU : IsPolyTime fun s => memRaw (firstFrame s) (firstFrame (firstFrame (afterFrame s))) :=
    polyAnyF hEq hU hF
  have hMemV : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame (firstFrame (afterFrame s))) :=
    polyAnyF hEq hV hF
  have hAgree : IsPolyTime fun s => agreesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or hMemU (polyIteB (polyHead (hA.comp hA)) hMemV (polyNotB hMemV))
  have hN := hX.comp hF
  have hT := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hcount : IsPolyTime fun s =>
      FrameCount.countCheck false (codesRaw (firstFrame (afterFrame (X s)))) [true, true] :=
    (polyPair (hT.comp polyCodesRaw)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hTest hN hT) hcount) (polyNotB (hK.comp polyIsEmpty)))
    (polyNotB (polyFrameLt hK hW))) (polyAllF hAgree hW hT)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ConsistentFaultSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat) polyDecodable_bool))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

/-- **The certificate is short.** The certificate of a fault set of a decoded instance is at most
`6 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : ConsistentFaultSetInstance} (hx : bitDecode x = some i) (F : Finset (Fin i.1)) :
    (bitEncode (certificateOf i.2.1 F)).length ≤ 6 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨n, tests, t⟩ := i
  have hlen : tests.length ≤ x.length := decoded_middle_list_length_le hx
  obtain ⟨Np, r, rfl, hNp, -⟩ := decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  have hcount : (certificateOf tests F).length ≤ 2 * tests.length := by
    rw [length_certificateOf]
    calc (F.filter fun k => k.val ∈ units tests).card ≤ (units tests).toFinset.card :=
          Finset.card_le_card_of_injOn Fin.val
            (fun k hk => by simpa using (Finset.mem_filter.1 hk).2) (fun a _ b _ hab => Fin.ext hab)
      _ ≤ (units tests).length := List.toFinset_card_le _
      _ = 2 * tests.length := by simp [units]; omega
  have hsize : ∀ c ∈ certificateOf tests F, c.size ≤ Np.length + 1 := by
    intro c hc
    obtain ⟨h, -, -⟩ := mem_certificateOf.1 hc
    have := size_decodeNat_le Np
    rw [en] at this
    exact (Nat.size_le_size h.le).trans this
  have hb := list_nat_encode_length_le _ _ hsize
  simp only [List.length_append, length_delimit] at hlen ⊢
  set X := 2 * Np.length + 1 + r.length
  have h₁ : (certificateOf tests F).length * (2 * (Np.length + 1) + 1) ≤ (2 * X) * (2 * X + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **CONSISTENT FAULT SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem consistentFaultSet_mem_NP :
    consistentFaultSetDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ConsistentFaultSetInstance) x with
  | none =>
    simp [consistentFaultSetDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [consistentFaultSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, F, hF, hc⟩
      refine ⟨bitEncode (certificateOf i.2.1 F), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx F
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hF hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some C =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ConsistentFaultSet
