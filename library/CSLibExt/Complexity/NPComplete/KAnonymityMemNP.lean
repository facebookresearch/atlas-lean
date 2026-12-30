/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KAnonymityDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
public import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.EncodingConverters
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# k-ANONYMITY (entry suppression) belongs to NP

The certificate for an instance with rows $v_1, \dots, v_n$ is the table of the rows in which
every entry carries one more leading bit, the suppression mark, followed by the unary value of
`k` and the binary difference between the budget and the number of suppressed entries. The
verifier is a conjunction of polynomial-time tests built from finite-state scans
(`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap`), the frame-multiplicity
machine (`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount`) and the SUBSET-SUM
verifier, which compares a unary count with a binary number:

* the input and the certificate are correctly framed;
* the rows, with their natural-number entries normalized, are pairwise distinct, they all have
  as many entries as the first row, and the first row has `m` entries;
* the certificate's table without its marks is the table of the rows;
* every suppressed row, written with the marked entries replaced by `*`, occurs at least `k`
  times among the suppressed rows;
* the number of marked entries plus the certificate's difference is the budget `l`.

Source: A. Meyerson and R. Williams, "On the complexity of optimal k-anonymity", Proceedings of
the 23rd ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2004),
223-228, doi:10.1145/1055558.1055591, Definition 2.1.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KAnonymity

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameCount Cslib.Complexity.FramedCNF
open Computability (decodeNat encodeNat)

/-! ### Scans on entries -/

/-- Copy the input bit and remember it as the latest bit of a binary numeral. -/
def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

/-- Append a high bit exactly when the last input bit was zero. -/
def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

/-- The numeral scan normalizes the bit string it reads. -/
theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

/-- Entries of the certificate: the first bit is the mark; the rest, if `keep` holds of the mark,
is normalized. -/
private def entStep (keep : Bool → Bool) (pre : Bool → List Bool) :
    Option (Bool × Option Bool) → Bool → Option (Bool × Option Bool) × List Bool
  | none, b => (some (b, none), pre b)
  | some (m, _), b => (some (m, some b), if keep m then [b] else [])

private def entFinish (keep : Bool → Bool) (pre : Bool → List Bool) :
    Option (Bool × Option Bool) → List Bool
  | none => pre false
  | some (m, l) => if keep m then natFinish l else []

private theorem scan_ent (keep : Bool → Bool) (pre : Bool → List Bool) (e : List Bool) :
    scan (entStep keep pre) (entFinish keep pre) none e =
      pre (e.headD false) ++ if keep (e.headD false) then normalizeNat e.tail else [] := by
  cases e with
  | nil => simp [scan, entFinish, normalizeNat]
  | cons m t =>
    have h (l : Option Bool) : scan (entStep keep pre) (entFinish keep pre) (some (m, l)) t =
        if keep m then scan natStep natFinish l t else [] := by
      induction t generalizing l with
      | nil => cases hk : keep m <;> simp [scan, entFinish, hk]
      | cons b t ih => cases hk : keep m <;> simp_all [scan, entStep, natStep]
    simp [scan, entStep, h, scan_nat]

/-- The value of an entry after the mark is removed. -/
private def stripC : Bool → List Bool := fun _ => []

/-- The code of a suppressed entry: empty for `*`, `true` and the normalized value otherwise. -/
private def imgC : Bool → List Bool := fun b => if b then [] else [true]

/-- One `true` for a marked entry. -/
private def markC : Bool → List Bool := fun b => if b then [true] else []

/-! ### Two levels of frames -/

/-- The raw encoding of a table of payloads: rows of frames, framed. -/
def enc2 (pss : List (List (List Bool))) : List Bool :=
  (pss.map fun ps => delimit (ps.map delimit).flatten).flatten

/-- Run a scan on every entry of a table. -/
def map2 {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q₀ : Q) :
    List Bool → List Bool :=
  frameMap (frameStep step finish q₀) (fun _ => []) (false, q₀)

/-- On a framed table, the two-level scan acts independently on each entry. -/
theorem map2_enc2 {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (q₀ : Q) (pss : List (List (List Bool))) :
    map2 step finish q₀ (enc2 pss) = enc2 (pss.map (·.map (scan step finish q₀))) := by
  unfold map2 enc2
  rw [show (pss.map fun ps => delimit (ps.map delimit).flatten) =
    (pss.map fun ps => (ps.map delimit).flatten).map delimit by simp, frameMap_frames]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro ps _
  change delimit (frameMap step finish q₀ (ps.map delimit).flatten) = _
  rw [frameMap_frames]
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- The rows with their entries normalized. -/
def canonRows : List Bool → List Bool := map2 natStep natFinish none

/-- The table of the certificate without its marks. -/
private def stripRows : List Bool → List Bool := map2 (entStep (fun _ => true) stripC)
  (entFinish (fun _ => true) stripC) none

/-- The suppressed rows of the certificate. -/
private def imgRows : List Bool → List Bool := map2 (entStep (fun b => !b) imgC)
  (entFinish (fun b => !b) imgC) none

/-- One `true` per marked entry of the certificate. -/
private def markBits (A : List Bool) : List Bool :=
  unframeBits (unframeBits (map2 (entStep (fun _ => false) markC)
    (entFinish (fun _ => false) markC) none A))

/-- The row lengths, in unary, framed. -/
def rowLengths : List Bool → List Bool := frameMap marksStep (fun _ => []) false

/-- A bit list contains `true`. -/
def hasTrue (x : List Bool) : Bool := x.any id

/-- A bit list is a table: a sequence of frames whose payloads are sequences of frames. -/
def tableOK (R : List Bool) : Bool :=
  (undelimitBlocks R).isSome && !hasTrue (frameMap framesStep framesFinish 0 R)

/-! ### Comparing a unary count with binary numbers -/

/-- The SUBSET-SUM instance `(1, …, 1, q; p)` with `|u|` ones. -/
def guardSS (p q u : List Bool) : List Bool :=
  delimit (normalizeNat p) ++ (u.map fun _ => delimit [true]).flatten ++ delimit (normalizeNat q)

/-- `|u| + q = p`, decided by the SUBSET-SUM verifier with the full mask. -/
def guard (p q u : List Bool) : Bool :=
  Karp.SSVerify.ssCheck (guardSS p q u) (u.map (fun _ => true) ++ [true])

/-- The guard accepts exactly when the unary length plus the second number equals the first. -/
theorem guard_iff (p q u : List Bool) :
    guard p q u = true ↔ u.length + decodeNat q = decodeNat p := by
  have he : guardSS p q u = Karp.encodeSS (List.replicate u.length 1 ++ [decodeNat q])
      (decodeNat p) := by
    simp only [guardSS, Karp.encodeSS, normalizeNat_eq_encode_decode, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    congr 2
    induction u with
    | nil => rfl
    | cons b u ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_cons, List.replicate_succ,
        List.flatMap_cons, ih]
      rfl
  have hm : u.map (fun _ => true) ++ [true] = List.replicate (u.length + 1) true := by
    simp [List.replicate_succ']
  rw [guard, he, hm, Karp.SSVerify.ssCheck_encode,
    SSVerifierSum.pick_all _ _ (by simp)]
  simp

/-! ### The verifier -/

/-- The verifier on the raw instance `x` and the raw certificate `w`. -/
private def verifyRaw (x w : List Bool) : Bool :=
  let x₁ := field false true x
  let x₂ := field false true x₁
  let R := field true false x₁
  let w₁ := field false true w
  let A := field true false w
  let Uk := field true false w₁
  (undelimit x).isSome && (undelimit x₁).isSome && (undelimit x₂).isSome && tableOK R &&
    tableOK A && countCheck false (canonRows R) [true, true] &&
    countCheck true (rowLengths R) (frameMarks R) &&
    (!(undelimit R).isSome || guard (field true false x) [] (field true false (rowLengths R))) &&
    countCheck true (delimit (stripRows A) ++ delimit (canonRows R)) [true, true] &&
    (!(undelimit R).isSome || guard (field true false x₂) [] Uk) &&
    countCheck true (imgRows A) Uk &&
    guard (field false true x₂) (field false true w₁) (markBits A)

/-- The verifier on pairs. -/
private def verify (q : List Bool × List Bool) : Bool := verifyRaw q.1 q.2

/-! ### Frames, tables and decoding -/

/-- A sequence of complete frames determines all its payloads. -/
theorem flatten_delimit_inj {X Y : List (List Bool)}
    (h : (X.map delimit).flatten = (Y.map delimit).flatten) : X = Y := by
  have h' := congrArg undelimitBlocks h
  rw [undelimitBlocks_flatten_delimit, undelimitBlocks_flatten_delimit] at h'
  exact Option.some.inj h'

/-- The table encoding is a framed list of framed rows. -/
theorem enc2_eq (pss : List (List (List Bool))) :
    enc2 pss = ((pss.map fun ps => (ps.map delimit).flatten).map delimit).flatten := by
  rw [enc2, List.map_map]
  rfl

/-- The table encoding determines the list of lists of payloads. -/
theorem enc2_inj {X Y : List (List (List Bool))} (h : enc2 X = enc2 Y) : X = Y := by
  rw [enc2_eq, enc2_eq] at h
  exact List.map_injective_iff.mpr (fun _ _ hab => flatten_delimit_inj hab)
    (flatten_delimit_inj h)

private theorem enc2_eq_nil {pss : List (List (List Bool))} : enc2 pss = [] ↔ pss = [] := by
  cases pss with
  | nil => simp [enc2]
  | cons ps pss => simp [enc2, Karp.SSVerify.delimit_ne_nil]

private theorem countCheck_frames (dir : Bool) (L : List (List Bool)) (u : List Bool) :
    countCheck dir (L.map delimit).flatten u =
      L.all fun s => decide (u.length ≤ L.count s) == dir := by
  simp [countCheck, undelimitBlocks_flatten_delimit]

/-- Removing the frames concatenates their payloads. -/
theorem unframeBits_frames (zs : List (List Bool)) :
    unframeBits (zs.map delimit).flatten = zs.flatten := by
  induction zs with
  | nil => simp [unframeBits]
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

/-- Every encoded table passes the framing test. -/
theorem tableOK_enc2 (pss : List (List (List Bool))) : tableOK (enc2 pss) = true := by
  rw [tableOK, enc2_eq, undelimitBlocks_flatten_delimit, frameMap_frames]
  have he (ps : List (List Bool)) :
      scan framesStep framesFinish 0 (ps.map delimit).flatten = [] := by
    change framesFlag _ = []
    rw [framesFlag_eq, undelimitBlocks_flatten_delimit]
    rfl
  simp [he, hasTrue, delimit]

/-- Every string passing the framing test encodes a table. -/
theorem exists_of_tableOK {R : List Bool} (h : tableOK R = true) :
    ∃ pss, R = enc2 pss := by
  simp only [tableOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h.1
  have hR : R = (bs.map delimit).flatten := blocks_decode_sound hbs
  have h₂ := h.2
  rw [hR, frameMap_frames] at h₂
  have hok (b : List Bool) (hb : b ∈ bs) : (undelimitBlocks b).isSome := by
    by_contra hn
    have hf : scan framesStep framesFinish 0 b = [false] := by
      change framesFlag b = _
      rw [framesFlag_eq]
      simp [hn]
    have : hasTrue (bs.map fun p => delimit (scan framesStep framesFinish 0 p)).flatten = true := by
      simp only [hasTrue, List.any_flatten, List.any_map, List.any_eq_true]
      exact ⟨b, hb, by simp [hf, delimit]⟩
    rw [this] at h₂
    exact Bool.noConfusion h₂
  have hmap : bs.map (fun b => (((undelimitBlocks b).getD []).map delimit).flatten) = bs := by
    conv_rhs => rw [← List.map_id bs]
    apply List.map_congr_left
    intro b hb
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp (hok b hb)
    simp [hcs, ← blocks_decode_sound hcs]
  refine ⟨bs.map fun b => (undelimitBlocks b).getD [], ?_⟩
  rw [hR]
  conv_lhs => rw [← hmap]
  simp only [enc2, List.map_map, Function.comp_def]

theorem bitDecode_list_iff {α : Type} [BitstringEncoding α] (x : List Bool)
    (l : List α) : bitDecode x = some l ↔ ∃ bs : List (List Bool),
      x = (bs.map delimit).flatten ∧ List.Forall₂ (fun b a => bitDecode b = some a) bs l := by
  constructor
  · intro h
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨bs, blocks_decode_sound hb, List.mapM_eq_some_iff_forall₂.mp hm⟩
  · rintro ⟨bs, rfl, hf⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some l
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hf

private theorem forall₂_nat_iff (bs : List (List Bool)) (l : List ℕ) :
    List.Forall₂ (fun b a => bitDecode (α := ℕ) b = some a) bs l ↔ l = bs.map decodeNat := by
  induction bs generalizing l with
  | nil => cases l <;> simp
  | cons b bs ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.forall₂_cons, ih, show bitDecode (α := ℕ) b = some (decodeNat b) from rfl]
      simp [eq_comm]

/-- A string decodes to a list of lists of naturals exactly when it encodes a table
whose entries decode to those naturals. -/
theorem decode_rows_iff (R : List Bool) (rows : List (List ℕ)) :
    bitDecode R = some rows ↔ ∃ pss, R = enc2 pss ∧ rows = pss.map (·.map decodeNat) := by
  rw [bitDecode_list_iff]
  constructor
  · rintro ⟨bs, rfl, hf⟩
    induction hf with
    | nil => exact ⟨[], rfl, rfl⟩
    | @cons b row bs rows hb _ ih =>
      obtain ⟨ps, rfl, hps⟩ := (bitDecode_list_iff b row).mp hb
      obtain ⟨pss, he, rfl⟩ := ih
      refine ⟨ps :: pss, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, he, enc2]
      · simp [(forall₂_nat_iff ps row).mp hps]
  · rintro ⟨pss, rfl, rfl⟩
    refine ⟨pss.map fun ps => (ps.map delimit).flatten, enc2_eq pss, ?_⟩
    induction pss with
    | nil => exact List.Forall₂.nil
    | cons ps pss ih =>
      exact List.Forall₂.cons ((bitDecode_list_iff _ _).mpr ⟨ps, rfl,
        (forall₂_nat_iff ps _).mpr rfl⟩) ih

/-- Decoding a pair with a complete first frame decodes its payload and the suffix. -/
theorem bitDecode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p r : List Bool) : bitDecode (α := α × β) (delimit p ++ r) =
      (bitDecode (α := α) p).bind fun a => (bitDecode (α := β) r).map fun b => (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  dsimp only
  cases bitDecode (α := α) p <;> cases bitDecode (α := β) r <;> rfl

/-- The raw form of an encoded instance. -/
private def rawX (Mp : List Bool) (pss : List (List (List Bool))) (Kp Lp : List Bool) :
    List Bool :=
  delimit Mp ++ (delimit (enc2 pss) ++ (delimit Kp ++ Lp))

/-- The instance an encoded instance decodes to. -/
private abbrev instOf (Mp : List Bool) (pss : List (List (List Bool))) (Kp Lp : List Bool) :
    KAnonymityInstance :=
  (decodeNat Mp, pss.map (·.map decodeNat), decodeNat Kp, decodeNat Lp)

private theorem decode_iff (x : List Bool) (i : KAnonymityInstance) :
    bitDecode x = some i ↔ ∃ Mp pss Kp Lp, x = rawX Mp pss Kp Lp ∧ i = instOf Mp pss Kp Lp := by
  constructor
  · intro h
    obtain ⟨m, rows, k, l⟩ := i
    obtain ⟨Mp, x₁, rfl, hm, h₁⟩ := decoded_pair_parts h
    obtain ⟨R, x₂, rfl, hR, h₂⟩ := decoded_pair_parts h₁
    obtain ⟨Kp, Lp, rfl, hk, hl⟩ := decoded_pair_parts h₂
    obtain ⟨pss, rfl, rfl⟩ := (decode_rows_iff R rows).mp hR
    change some (decodeNat Mp) = some m at hm
    change some (decodeNat Kp) = some k at hk
    change some (decodeNat Lp) = some l at hl
    rw [Option.some.injEq] at hm hk hl
    exact ⟨Mp, pss, Kp, Lp, rfl, by rw [instOf, hm, hk, hl]⟩
  · rintro ⟨Mp, pss, Kp, Lp, rfl, rfl⟩
    simp only [rawX, bitDecode_pair, (decode_rows_iff _ _).mpr ⟨pss, rfl, rfl⟩]
    rfl

/-! ### The tests on tables -/

/-- An entry of the certificate without its mark, normalized. -/
private def stripE (e : List Bool) : List Bool := normalizeNat e.tail

/-- The code of a suppressed entry of the certificate. -/
private def imgE (e : List Bool) : List Bool :=
  if e.headD false then [] else true :: normalizeNat e.tail

/-- One `true` for a marked entry of the certificate. -/
private def markE (e : List Bool) : List Bool := if e.headD false then [true] else []

/-- The suppressed rows of a certificate table, as bit strings. -/
private def imgs (ess : List (List (List Bool))) : List (List Bool) :=
  ess.map fun es => ((es.map imgE).map delimit).flatten

private theorem canon_iff (pss : List (List (List Bool))) :
    countCheck false (canonRows (enc2 pss)) [true, true] = true ↔
      (pss.map (·.map decodeNat)).Nodup := by
  have he : canonRows (enc2 pss) =
      (((pss.map (·.map decodeNat)).map bitEncode).map delimit).flatten := by
    rw [canonRows, map2_enc2, enc2_eq]
    simp only [List.map_map]
    congr 2
    funext ps
    have he (l : List ℕ) : bitEncode l = (l.map fun n => delimit (encodeNat n)).flatten := by
      change ((l.map bitEncode).map delimit).flatten = _
      simp only [List.map_map]
      rfl
    simp [he, scan_nat, normalizeNat_eq_encode_decode, Function.comp_def]
  rw [he, countCheck_frames]
  have hinj : Function.Injective (bitEncode : List ℕ → List Bool) := fun a b h => by
    simpa using congrArg (bitDecode (α := List ℕ)) h
  rw [← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ (pss.map (·.map decodeNat)).map bitEncode
    · have := h a ha; omega
    · rw [List.count_eq_zero_of_not_mem ha]; omega
  · intro h a _
    have := h a; omega

/-- Every element occurs at least as often as the list length iff all elements agree. -/
theorem all_count_iff {L : List (List Bool)} :
    (∀ s ∈ L, L.length ≤ L.count s) ↔ ∀ s ∈ L, ∀ t ∈ L, s = t := by
  constructor
  · intro h s hs
    exact List.count_eq_length.mp (le_antisymm (List.count_le_length) (h s hs))
  · intro h s hs
    exact (List.count_eq_length.mpr (h s hs)).ge

private theorem rowLengths_enc2 (pss : List (List (List Bool))) :
    rowLengths (enc2 pss) =
      ((pss.map fun ps => List.replicate ps.length true).map delimit).flatten := by
  rw [rowLengths, enc2_eq, frameMap_frames]
  simp only [List.map_map]
  congr 2
  funext ps
  simp [← frameMarks_frames, frameMarks]

private theorem lens_iff (pss : List (List (List Bool))) :
    countCheck true (rowLengths (enc2 pss)) (frameMarks (enc2 pss)) = true ↔
      ∀ ps ∈ pss, ∀ qs ∈ pss, ps.length = qs.length := by
  rw [rowLengths_enc2, enc2_eq, frameMarks_frames, countCheck_frames]
  have h := all_count_iff (L := pss.map fun ps => List.replicate ps.length true)
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.length_map,
    List.length_replicate]
  simp only [List.length_map] at h
  rw [h]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h ps hps qs hqs
    simpa using congrArg List.length (h ps hps qs hqs)
  · intro h ps hps qs hqs
    rw [h ps hps qs hqs]

private theorem undelimit_enc2 (pss : List (List (List Bool))) :
    (undelimit (enc2 pss)).isSome = !pss.isEmpty := by
  cases pss with
  | nil => rfl
  | cons ps pss => simp [enc2, undelimit_delimit]

/-- Checking the first row against the width accepts the empty table or a table whose
first row has that width. -/
theorem first_iff (Mp : List Bool) (pss : List (List (List Bool))) :
    (!(undelimit (enc2 pss)).isSome || guard Mp [] (field true false (rowLengths (enc2 pss)))) =
      true ↔ (pss = [] ∨ (pss.headD []).length = decodeNat Mp) := by
  rw [undelimit_enc2]
  cases pss with
  | nil => simp
  | cons ps pss =>
    rw [rowLengths_enc2, List.map_cons, List.map_cons, List.flatten_cons, field_delimit]
    simp [guard_iff, show decodeNat [] = 0 from rfl]

private theorem strip_iff (pss ess : List (List (List Bool))) :
    countCheck true (delimit (stripRows (enc2 ess)) ++ delimit (canonRows (enc2 pss)))
      [true, true] = true ↔ ess.map (·.map stripE) = pss.map (·.map normalizeNat) := by
  have hs : stripRows (enc2 ess) = enc2 (ess.map (·.map stripE)) := by
    rw [stripRows, map2_enc2]
    congr 1
    simp only [List.map_inj_left]
    intro es _ e _
    simp [scan_ent, stripE, stripC]
  have hc : canonRows (enc2 pss) = enc2 (pss.map (·.map normalizeNat)) := by
    rw [canonRows, map2_enc2]
    congr 1
    simp only [List.map_inj_left]
    intro ps _ p _
    exact scan_nat p
  have he (a b : List Bool) : delimit a ++ delimit b = ([a, b].map delimit).flatten := by simp
  rw [hs, hc, he, countCheck_frames]
  constructor
  · intro h
    apply enc2_inj
    by_contra hne
    simp [List.count_cons, hne, Ne.symm hne] at h
  · intro h
    rw [h]
    simp

private theorem k_iff (Kp w : List Bool) (pss : List (List (List Bool))) :
    (!(undelimit (enc2 pss)).isSome || guard Kp [] (field true false (field false true w))) =
      true ↔ (pss = [] ∨ (field true false (field false true w)).length = decodeNat Kp) := by
  rw [undelimit_enc2, Bool.or_eq_true, guard_iff, show decodeNat [] = 0 from rfl, Nat.add_zero]
  simp [List.isEmpty_iff]

private theorem groups_iff (ess : List (List (List Bool))) (Uk : List Bool) :
    countCheck true (imgRows (enc2 ess)) Uk = true ↔
      ∀ s ∈ imgs ess, Uk.length ≤ (imgs ess).count s := by
  have hi : imgRows (enc2 ess) = ((imgs ess).map delimit).flatten := by
    rw [imgRows, map2_enc2, enc2_eq, imgs]
    simp only [List.map_map]
    congr 2
    funext es
    simp only [Function.comp_apply, List.map_map]
    congr 2
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply, scan_ent, imgE, imgC]
    cases e.headD false <;> simp
  rw [hi, countCheck_frames]
  simp

private theorem budget_iff (Lp Sl : List Bool) (ess : List (List (List Bool))) :
    guard Lp Sl (markBits (enc2 ess)) = true ↔
      ((ess.map (·.map markE)).flatten.flatten).length + decodeNat Sl = decodeNat Lp := by
  have hm : markBits (enc2 ess) = (ess.map (·.map markE)).flatten.flatten := by
    have hX (X : List (List (List Bool))) :
        (X.map fun xs => (xs.map delimit).flatten).flatten = (X.flatten.map delimit).flatten := by
      rw [List.map_flatten, List.flatten_flatten, List.map_map]
      rfl
    rw [markBits, map2_enc2, enc2_eq, unframeBits_frames, hX, unframeBits_frames]
    congr 2
    apply List.map_congr_left
    intro es _
    apply List.map_congr_left
    intro e _
    simp only [scan_ent, markE, markC]
    cases e.headD false <;> simp
  rw [guard_iff, hm]

/-! ### The verifier's conditions -/

/-- The conditions the verifier checks on an encoded instance and a certificate table. -/
private def Good (Mp : List Bool) (pss : List (List (List Bool))) (Kp Lp : List Bool)
    (ess : List (List (List Bool))) (Uk Sl : List Bool) : Prop :=
  (pss.map (·.map decodeNat)).Nodup ∧ (∀ ps ∈ pss, ∀ qs ∈ pss, ps.length = qs.length) ∧
    (pss = [] ∨ (pss.headD []).length = decodeNat Mp) ∧
    ess.map (·.map stripE) = pss.map (·.map normalizeNat) ∧
    (pss = [] ∨ Uk.length = decodeNat Kp) ∧ (∀ s ∈ imgs ess, Uk.length ≤ (imgs ess).count s) ∧
    ((ess.map (·.map markE)).flatten.flatten).length + decodeNat Sl = decodeNat Lp

private theorem verifyRaw_iff (Mp Kp Lp w : List Bool) (pss ess : List (List (List Bool)))
    (hA : field true false w = enc2 ess) :
    verifyRaw (rawX Mp pss Kp Lp) w = true ↔ Good Mp pss Kp Lp ess
      (field true false (field false true w)) (field false true (field false true w)) := by
  simp only [verifyRaw, rawX, field_delimit, ↓reduceIte, List.append_nil, List.nil_append,
    undelimit_delimit, Option.isSome_some, Bool.true_and, tableOK_enc2, hA, Bool.and_eq_true,
    canon_iff, lens_iff, first_iff, strip_iff, k_iff, groups_iff, budget_iff, Good,
    and_assoc, Bool.false_eq_true]

private theorem exists_of_verifyRaw {x w : List Bool} (h : verifyRaw x w = true) :
    (∃ Mp pss Kp Lp, x = rawX Mp pss Kp Lp) ∧ ∃ ess, field true false w = enc2 ess := by
  simp only [verifyRaw, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, hR⟩, hA⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨?_, exists_of_tableOK hA⟩
  obtain ⟨⟨Mp, x₁⟩, hu₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu₁
  simp only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h₂ h₃ hR
  obtain ⟨⟨Rp, x₂⟩, hu₂⟩ := Option.isSome_iff_exists.mp h₂
  obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu₂
  simp only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil] at h₃ hR
  obtain ⟨⟨Kp, Lp⟩, hu₃⟩ := Option.isSome_iff_exists.mp h₃
  obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu₃
  obtain ⟨pss, rfl⟩ := exists_of_tableOK hR
  exact ⟨Mp, pss, Kp, Lp, rfl⟩

/-! ### Tables as functions -/

/-- A rectangular table is recovered by reading its entries over the two finite index sets. -/
theorem eq_ofFn_getD {n m : ℕ} (ess : List (List (List Bool))) (hn : ess.length = n)
    (hm : ∀ es ∈ ess, es.length = m) :
    ess = List.ofFn fun v : Fin n => List.ofFn fun a : Fin m => (ess.getD v []).getD a [] := by
  subst hn
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  have hk := hm _ (List.getElem_mem h₁)
  simp only [List.getElem_ofFn]
  apply List.ext_getElem (by simp [hk])
  intro j hj₁ hj₂
  simp [List.getD_eq_getElem?_getD, h₁, hj₁]

/-- A code of `Option ℕ`. -/
private def optCode : Option ℕ → List Bool
  | none => []
  | some n => true :: encodeNat n

private theorem optCode_inj : Function.Injective optCode := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some n => simp [optCode] at h
  | some n =>
    cases b with
    | none => simp [optCode] at h
    | some n' =>
      simp only [optCode, List.cons.injEq, true_and] at h
      simpa using congrArg decodeNat h

private theorem count_ofFn' {n : ℕ} (f : Fin n → List Bool) (a : List Bool) :
    (List.ofFn f).count a = (Finset.univ.filter fun i => f i = a).card := by
  rw [List.count, List.countP_ofFn]
  simp [beq_iff_eq]

section Table

variable (i : KAnonymityInstance) (E : Fin i.2.1.length → Fin i.1 → List Bool)

private theorem imgE_eq (hval : ∀ (v : Fin i.2.1.length) (a : Fin i.1),
      (i.2.1.get v).getD a 0 = decodeNat (E v a).tail)
    (v : Fin i.2.1.length) (a : Fin i.1) :
    imgE (E v a) = optCode (suppressed i (fun v a => (E v a).headD false) v a) := by
  simp only [imgE, suppressed, hval]
  split <;> simp [optCode, normalizeNat_eq_encode_decode]

private theorem card_suppressed (hval : ∀ (v : Fin i.2.1.length) (a : Fin i.1),
      (i.2.1.get v).getD a 0 = decodeNat (E v a).tail)
    (v : Fin i.2.1.length) :
    (Finset.univ.filter fun w => suppressed i (fun v a => (E v a).headD false) w =
        suppressed i (fun v a => (E v a).headD false) v).card =
      (List.ofFn fun w => ((List.ofFn fun a => imgE (E w a)).map delimit).flatten).count
        ((List.ofFn fun a => imgE (E v a)).map delimit).flatten := by
  rw [count_ofFn']
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have he : (fun a => imgE (E w a)) = fun a => imgE (E v a) := by
      funext a
      rw [imgE_eq i E hval, imgE_eq i E hval, congrFun h a]
    rw [he]
  · intro h
    have he := List.ofFn_inj.mp (flatten_delimit_inj h)
    funext a
    apply optCode_inj
    rw [← imgE_eq i E hval, ← imgE_eq i E hval]
    exact congrFun he a

private theorem card_marked :
    (Finset.univ.filter fun p : Fin i.2.1.length × Fin i.1 => (E p.1 p.2).headD false = true).card =
      ((List.ofFn fun v => List.ofFn fun a => markE (E v a)).flatten.flatten).length := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [List.length_flatten, List.map_flatten, List.sum_flatten, List.map_ofFn,
    List.sum_ofFn, Function.comp_def, markE]
  congr 1
  funext v
  congr 1
  funext a
  split <;> simp

end Table

/-! ### Soundness -/

private theorem getD_map_map {α : Type} {d : α} {f : List Bool → α} (hf : f [] = d)
    (X : List (List (List Bool))) (v a : ℕ) :
    ((X.map (·.map f)).getD v []).getD a d = f ((X.getD v []).getD a []) := by
  rw [show ([] : List α) = List.map f [] from rfl, List.getD_map, ← hf, List.getD_map]

private theorem rows_getD (pss : List (List (List Bool)))
    (v : Fin (List.map (fun ps : List (List Bool) => List.map decodeNat ps) pss).length) (a : ℕ) :
    ((List.map (fun ps : List (List Bool) => List.map decodeNat ps) pss).get v).getD a 0 =
      decodeNat ((pss.getD v []).getD a []) := by
  rw [List.get_eq_getElem, ← List.getD_eq_getElem _ []]
  exact getD_map_map (f := decodeNat) rfl pss v a

private theorem decodeNat_of_normalize {p q : List Bool} (h : normalizeNat p = normalizeNat q) :
    decodeNat p = decodeNat q := by
  rw [normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode] at h
  simpa using congrArg decodeNat h

private theorem sound {Mp Kp Lp Uk Sl : List Bool} {pss ess : List (List (List Bool))}
    (h : Good Mp pss Kp Lp ess Uk Sl) : kAnonymityDec (rawX Mp pss Kp Lp) = true := by
  classical
  obtain ⟨hnd, hlen, hfirst, hstrip, hk, hgrp, hbud⟩ := h
  set i : KAnonymityInstance :=
    (decodeNat Mp, pss.map (·.map decodeNat), decodeNat Kp, decodeNat Lp) with hi
  have hdec : bitDecode (α := KAnonymityInstance) (rawX Mp pss Kp Lp) = some i :=
    (decode_iff _ _).mpr ⟨Mp, pss, Kp, Lp, rfl, rfl⟩
  unfold kAnonymityDec
  rw [hdec]
  simp only [decide_eq_true_eq]
  have hrow : ∀ ps ∈ pss, ps.length = decodeNat Mp := by
    intro ps hps
    rcases hfirst with rfl | hf
    · simp at hps
    · cases pss with
      | nil => simp at hps
      | cons p₀ pss' => rw [hlen ps hps p₀ (by simp)]; simpa using hf
  have hml : ess.map List.length = pss.map List.length := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map List.length) hstrip
  have hEl : ∀ es ∈ ess, es.length = i.1 := by
    intro es hes
    obtain ⟨ps, hps, he⟩ := List.mem_map.mp
      (hml ▸ List.mem_map_of_mem (f := List.length) hes)
    rw [← he, hrow ps hps]
  have hEn : ess.length = i.2.1.length := by
    simpa [hi] using congrArg List.length hml
  -- the certificate's entries, indexed
  obtain ⟨E, hEd⟩ : ∃ E : Fin i.2.1.length → Fin i.1 → List Bool,
      ∀ v a, E v a = (ess.getD v []).getD a [] := ⟨_, fun _ _ => rfl⟩
  have hessF : ess = List.ofFn fun v => List.ofFn fun a => E v a := by
    simpa only [hEd] using eq_ofFn_getD ess hEn hEl
  have hval (v : Fin i.2.1.length) (a : Fin i.1) :
      (i.2.1.get v).getD a 0 = decodeNat (E v a).tail := by
    have h₁ := congrArg (fun X => (X.getD v []).getD a []) hstrip
    rw [getD_map_map (d := []) (f := stripE) (by simp [stripE, normalizeNat]),
      getD_map_map (d := []) (f := normalizeNat) (by simp [normalizeNat])] at h₁
    rw [rows_getD pss v a, hEd, stripE] at *
    exact (decodeNat_of_normalize h₁).symm
  refine ⟨⟨hnd, ?_⟩, ⟨fun v a => (E v a).headD false, ?_, ?_⟩⟩
  · intro row hrow'
    obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp hrow'
    simp [hrow ps hps, hi]
  · rw [card_marked i E]
    have : (List.ofFn fun v => List.ofFn fun a => markE (E v a)) = ess.map (·.map markE) := by
      rw [hessF]
      simp [List.map_ofFn, Function.comp_def]
    rw [this]
    change _ ≤ decodeNat Lp
    omega
  · intro v
    rw [card_suppressed i E hval]
    rcases hk with hnil | hk
    · subst hnil
      exact absurd v.2 (by simp [hi])
    · change decodeNat Kp ≤ _
      have himg : imgs ess =
          List.ofFn fun w => ((List.ofFn fun a => imgE (E w a)).map delimit).flatten := by
        rw [hessF, imgs]
        simp [List.map_ofFn, Function.comp_def]
      rw [← hk, ← himg]
      exact hgrp _ (himg ▸ List.mem_ofFn.mpr ⟨v, rfl⟩)

/-! ### The verifier takes polynomial time -/

private theorem polyHead : IsPolyTime (fun x : List Bool => x.headD false) :=
  isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)

/-- Boolean negation takes polynomial time. -/
theorem polyNot : IsPolyTime Bool.not :=
  isPolyTime_singleton.comp (isPolyTime_dup.comp (isPolyTime_heads fun b _ => !b))

private theorem polyHasTrue : IsPolyTime hasTrue := by
  have he (x : List Bool) (s : Bool) :
      scan (fun (s b : Bool) => (s || b, ([] : List Bool))) (fun s => [s]) s x =
        [s || x.any id] := by
    induction x generalizing s with
    | nil => simp [scan]
    | cons b x ih =>
      simp only [scan, List.any_cons]
      rw [ih]
      cases s <;> cases b <;> simp
  have h := (polyScan (fun (s b : Bool) => (s || b, ([] : List Bool))) (fun s => [s]) false).comp
    polyHead
  simp only [Function.comp_def, he, Bool.false_or, List.headD_cons] at h
  exact h

/-- Checking both levels of framing takes polynomial time. -/
theorem polyTableOK : IsPolyTime tableOK :=
  IsPolyTime.combine Bool.and polyUndelimitBlocksIsSome
    ((polyFrameMap framesStep framesFinish 0).comp (polyHasTrue.comp polyNot))

/-- A finite-state scan on each cell of a framed table takes polynomial time. -/
theorem polyMap2 {Q : Type} [Finite Q] (step : Q → Bool → Q × List Bool)
    (finish : Q → List Bool) (q₀ : Q) : IsPolyTime (map2 step finish q₀) :=
  polyFrameMap _ _ _

/-- The unary length and binary sum guard preserves polynomial-time computability. -/
theorem polyGuard {f g h : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) (hh : IsPolyTime h) : IsPolyTime (fun z => guard (f z) (g z) (h z)) := by
  have ones (u : List Bool) :
      scan (fun (_ : Unit) (_ : Bool) => ((), delimit [true])) (fun _ => []) () u =
        (u.map fun _ => delimit [true]).flatten := by
    induction u <;> simp_all [scan]
  have mask (u : List Bool) :
      scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) () u =
        u.map (fun _ => true) ++ [true] := by
    induction u <;> simp_all [scan]
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime (fun z => guardSS (f z) (g z) (h z)) := by
    have h₁ := (hf.comp hn).comp polyDelimit
    have h₂ := hh.comp (polyScan (fun (_ : Unit) (_ : Bool) => ((), delimit [true]))
      (fun _ => []) ())
    have h₃ := (hg.comp hn).comp polyDelimit
    simpa only [guardSS, Function.comp_def, ones] using polyAppend (polyAppend h₁ h₂) h₃
  have hm : IsPolyTime (fun z => (h z).map (fun _ => true) ++ [true]) := by
    simpa only [Function.comp_def, mask] using
      hh.comp (polyScan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) ())
  exact (polyPair hs hm).comp Karp.isPolyTime_ssCheck

/-- The frame multiplicity test preserves polynomial-time computability. -/
theorem polyCount (dir : Bool) {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun z => countCheck dir (f z) (g z)) :=
  (polyPair hf hg).comp (isPolyTime_countCheck dir)

/-- The instance part of a raw verifier input `bitEncode (x, w)`. -/
private def inX (z : List Bool) : List Bool := unframeBits (field true false z)

/-- The certificate part of a raw verifier input `bitEncode (x, w)`. -/
private def inW (z : List Bool) : List Bool := unframeBits (field false true z)

private theorem polyVerifyRaw : IsPolyTime (fun z => verifyRaw (inX z) (inW z)) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx : IsPolyTime inX := (polyField true false).comp hu
  have hw : IsPolyTime inW := (polyField false true).comp hu
  have hx₁ := hx.comp (polyField false true)
  have hx₂ := hx₁.comp (polyField false true)
  have hR := hx₁.comp (polyField true false)
  have hw₁ := hw.comp (polyField false true)
  have hA := hw.comp (polyField true false)
  have hUk := hw₁.comp (polyField true false)
  have hRE := (hR.comp polyUndelimitIsSome).comp polyNot
  have hrl := hR.comp (polyFrameMap marksStep (fun _ => []) false)
  have hcanon := hR.comp (polyMap2 natStep natFinish none)
  have two := isPolyTime_const (α := List Bool) [true, true]
  have nil := isPolyTime_const (α := List Bool) ([] : List Bool)
  have c₁ := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
    (hx.comp polyUndelimitIsSome) (hx₁.comp polyUndelimitIsSome)) (hx₂.comp polyUndelimitIsSome)
  have c₂ := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and c₁ (hR.comp polyTableOK))
    (hA.comp polyTableOK)
  have c₃ := IsPolyTime.combine Bool.and c₂ (polyCount false hcanon two)
  have c₄ := IsPolyTime.combine Bool.and c₃
    (polyCount true hrl (hR.comp (polyScan marksStep (fun _ => []) false)))
  have c₅ := IsPolyTime.combine Bool.and c₄ (IsPolyTime.combine Bool.or hRE
    (polyGuard (hx.comp (polyField true false)) nil (hrl.comp (polyField true false))))
  have c₆ := IsPolyTime.combine Bool.and c₅ (polyCount true
    (polyAppend ((hA.comp (polyMap2 (entStep (fun _ => true) stripC)
      (entFinish (fun _ => true) stripC) none)).comp polyDelimit) (hcanon.comp polyDelimit))
    two)
  have c₇ := IsPolyTime.combine Bool.and c₆ (IsPolyTime.combine Bool.or hRE
    (polyGuard (hx₂.comp (polyField true false)) nil hUk))
  have c₈ := IsPolyTime.combine Bool.and c₇ (polyCount true (hA.comp (polyMap2
    (entStep (fun b => !b) imgC) (entFinish (fun b => !b) imgC) none)) hUk)
  have c₉ := IsPolyTime.combine Bool.and c₈ (polyGuard (hx₂.comp (polyField false true))
    (hw₁.comp (polyField false true))
    (((hA.comp (polyMap2 (entStep (fun _ => false) markC) (entFinish (fun _ => false) markC)
      none)).comp hu).comp hu))
  exact c₉

private theorem inX_encode (x w : List Bool) : inX (bitEncode (x, w)) = x := by
  change unframeBits (field true false (delimit (bitEncode x) ++ bitEncode w)) = x
  simp [field_delimit, unframeBits_encode]

private theorem inW_encode (x w : List Bool) : inW (bitEncode (x, w)) = w := by
  change unframeBits (field false true (delimit (bitEncode x) ++ bitEncode w)) = w
  simp [field_delimit, unframeBits_encode]

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨m⟩ := polyVerifyRaw
  obtain ⟨mach⟩ := tm2ComputableInPolyTime_comp (f := id)
    (g := fun z => verifyRaw (inX z) (inW z)) DenseSAT.EncodeBits.computable m
  refine ⟨{ mach with outputsFun := fun q => ?_ }⟩
  have h := mach.outputsFun (bitEncode q)
  simp only [Function.comp_apply, id_eq] at h
  rcases q with ⟨x, w⟩
  rw [inX_encode, inW_encode] at h
  exact h

/-! ### Completeness -/

private theorem length_enc2 (X : List (List (List Bool))) :
    (enc2 X).length = (X.map fun xs => 2 * (xs.map fun e => 2 * e.length + 1).sum + 1).sum := by
  simp only [enc2, List.length_flatten, List.map_map, Function.comp_def, length_delimit]

private theorem length_le_enc2 (X : List (List (List Bool))) : X.length ≤ (enc2 X).length := by
  rw [length_enc2]
  induction X with
  | nil => simp
  | cons xs X ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Adding at most `d` bits to each cell increases the encoded length of a rectangular
matrix by at most a factor of `2 * d + 1`. -/
theorem length_enc2_le {n m : ℕ} (f g : Fin n → Fin m → List Bool) (d : ℕ)
    (h : ∀ v a, (f v a).length ≤ (g v a).length + d) :
    (enc2 (List.ofFn fun v => List.ofFn (f v))).length ≤
      (2 * d + 1) * (enc2 (List.ofFn fun v => List.ofFn (g v))).length := by
  simp only [length_enc2, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  have hs : ∑ a, (2 * (f v a).length + 1) ≤ ∑ a, (2 * d + 1) * (2 * (g v a).length + 1) :=
    Finset.sum_le_sum fun a _ => by nlinarith [h v a]
  rw [← Finset.mul_sum] at hs
  nlinarith

private theorem complete {x : List Bool} (h : kAnonymityDec x = true) :
    ∃ w : List Bool, w.length ≤ 4 * x.length + 3 ∧ verifyRaw x w = true := by
  classical
  unfold kAnonymityDec at h
  cases hd : bitDecode (α := KAnonymityInstance) x with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some i =>
    rw [hd] at h
    simp only [decide_eq_true_eq] at h
    obtain ⟨Mp, pss, Kp, Lp, rfl, rfl⟩ := (decode_iff x i).mp hd
    obtain ⟨⟨hnd, hlen⟩, sup, hcard, hgrp⟩ := h
    have hrow : ∀ ps ∈ pss, ps.length = (instOf Mp pss Kp Lp).1 := by
      intro ps hps
      simpa using hlen _ (List.mem_map_of_mem (f := (·.map decodeNat)) hps)
    have hpssF : pss = List.ofFn fun v : Fin (instOf Mp pss Kp Lp).2.1.length =>
        List.ofFn fun a : Fin (instOf Mp pss Kp Lp).1 => (pss.getD v []).getD a [] :=
      eq_ofFn_getD pss (by simp) hrow
    obtain ⟨E, hEd⟩ : ∃ E : Fin (instOf Mp pss Kp Lp).2.1.length →
        Fin (instOf Mp pss Kp Lp).1 → List Bool,
        ∀ v a, E v a = sup v a :: (pss.getD v []).getD a [] := ⟨_, fun _ _ => rfl⟩
    have hval (v : Fin (instOf Mp pss Kp Lp).2.1.length) (a : Fin (instOf Mp pss Kp Lp).1) :
        ((instOf Mp pss Kp Lp).2.1.get v).getD a 0 = decodeNat (E v a).tail := by
      rw [rows_getD pss v a, hEd]
      rfl
    have hsup : (fun v a => (E v a).headD false) = sup := by
      funext v a
      rw [hEd]
      rfl
    have hcard' : (Finset.univ.filter fun p : Fin (instOf Mp pss Kp Lp).2.1.length ×
        Fin (instOf Mp pss Kp Lp).1 => sup p.1 p.2 = true).card ≤ decodeNat Lp := hcard
    obtain ⟨card, hcd⟩ : ∃ c, (Finset.univ.filter fun p : Fin (instOf Mp pss Kp Lp).2.1.length ×
        Fin (instOf Mp pss Kp Lp).1 => sup p.1 p.2 = true).card = c := ⟨_, rfl⟩
    rw [hcd] at hcard'
    let ess := List.ofFn fun v => List.ofFn fun a => E v a
    let Uk : List Bool := if pss = [] then [] else List.replicate (decodeNat Kp) true
    let Sl := encodeNat (decodeNat Lp - card)
    have hUk : Uk = if pss = [] then [] else List.replicate (decodeNat Kp) true := rfl
    refine ⟨delimit (enc2 ess) ++ (delimit Uk ++ Sl), ?_, ?_⟩
    · -- the certificate is short
      have hA : (enc2 ess).length ≤ 3 * (enc2 pss).length := by
        conv_rhs => rw [hpssF]
        exact length_enc2_le _ _ 1 fun v a => by simp [hEd]
      have hU : Uk.length ≤ (enc2 pss).length := by
        by_cases hp : pss = []
        · simp [hUk, hp]
        · simp only [hUk, hp, ↓reduceIte, List.length_replicate]
          have hn : 0 < (instOf Mp pss Kp Lp).2.1.length := by
            simpa [List.length_pos_iff] using hp
          have hle : decodeNat Kp ≤ _ := (hgrp ⟨0, hn⟩).trans (Finset.card_filter_le _ _)
          simp only [Finset.card_univ, Fintype.card_fin, List.length_map] at hle
          have := length_le_enc2 pss
          omega
      have hS : Sl.length ≤ Lp.length + 1 := by
        change (encodeNat (decodeNat Lp - card)).length ≤ _
        rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
        calc (decodeNat Lp - card).size ≤ (decodeNat Lp).size := Nat.size_le_size (by omega)
          _ = (normalizeNat Lp).length := by
            rw [normalizeNat_eq_encode_decode, MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
          _ ≤ Lp.length + 1 := by unfold normalizeNat; split <;> simp
      simp only [rawX, List.length_append, length_delimit]
      omega
    · rw [verifyRaw_iff Mp Kp Lp _ pss ess (by simp [field_delimit])]
      simp only [field_delimit, ↓reduceIte, Bool.false_eq_true, List.nil_append,
        List.append_nil]
      refine ⟨hnd, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ps hps qs hqs
        rw [hrow ps hps, hrow qs hqs]
      · cases pss with
        | nil => exact Or.inl rfl
        | cons p₀ pss' => exact Or.inr (by simpa using hrow p₀ (by simp))
      · conv_rhs => rw [hpssF]
        simp only [ess, List.map_ofFn, Function.comp_def, hEd, stripE, List.tail_cons]
      · by_cases hp : pss = []
        · exact Or.inl hp
        · exact Or.inr (by simp [hUk, hp])
      · intro s hs
        have himg : imgs ess =
            List.ofFn fun w => ((List.ofFn fun a => imgE (E w a)).map delimit).flatten := by
          simp [ess, imgs, List.map_ofFn, Function.comp_def]
        rw [himg] at hs ⊢
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hs
        rw [← card_suppressed _ E hval v, hsup]
        by_cases hp : pss = []
        · simp [hUk, hp]
        · simp only [hUk, hp, ↓reduceIte, List.length_replicate]
          exact hgrp v
      · have hm : (ess.map (·.map markE)).flatten.flatten.length = card := by
          rw [← hcd, ← hsup, card_marked _ E]
          simp [ess, List.map_ofFn, Function.comp_def]
        rw [hm]
        change card + decodeNat (encodeNat (decodeNat Lp - card)) = decodeNat Lp
        rw [Computability.decode_encodeNat]
        omega

/-- **k-ANONYMITY with entry suppression belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem kAnonymity_mem_NP :
    kAnonymityDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 4 * Polynomial.X + Polynomial.C 3, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  constructor
  · exact complete
  · rintro ⟨w, -, hw⟩
    obtain ⟨⟨Mp, pss, Kp, Lp, rfl⟩, ess, hA⟩ := exists_of_verifyRaw hw
    exact sound ((verifyRaw_iff Mp Kp Lp w pss ess hA).mp hw)

end MetaMathlibExt.Complexity.NPComplete.KAnonymity
