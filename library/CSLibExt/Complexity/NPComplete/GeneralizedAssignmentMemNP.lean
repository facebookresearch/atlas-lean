/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeneralizedAssignmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Tactic.Linarith

/-!
# GENERALIZED ASSIGNMENT belongs to NP

An instance `(R, C, c, K)` has the jobs `0, …, n - 1`, one per row of `R`, and the machines
`0, …, |c| - 1`. For a feasible assignment `a` of a well-formed instance, the certificate
(`certificateOf`) has three parts:

* for each job `j`, the pair `(a_j, C_{j,a_j})` of its machine and its cost there;
* the difference `s` between `K` and the total cost;
* for each machine `m`, the entry `(m, L, M, s_m)`: the column `L` of the loads `R_{j,m}`, the
  mask `M` of the jobs `j` with `a_j = m`, and the difference `s_m` between `c_m` and the load of
  machine `m`.

The check turns each inequality of feasibility (the load of a machine against its capacity, the
total cost against `K`) into an equality between a bound and a sum with the certificate's
difference added, which the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` decides.
Each machine entry is checked on its own, so the check asks only that the machine of every job has
some entry: a repeated entry does no harm.

The plan and the layout follow `ConjunctiveBooleanQueryMemNP`: a check on decoded data, its form on
raw bit strings and the lemma relating them, the verifier and its polynomial-time proof, soundness,
completeness and the certificate bound. A comment at each declaration copied or adapted from
another module names its source.

* `check_sound`, `check_complete`: a certificate that passes the check gives a well-formed instance
  and a feasible assignment, the machines of its job pairs; a well-formed instance with a feasible
  assignment passes the certificate of that assignment, which has at most `64 (|x| + 1)³` bits on
  an encoding `x` of the instance (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, finite-state scans and the
  SUBSET-SUM verifier (`polyVerify`); `checkRaw_eq` relates it to `check`.
* `generalizedAssignment_mem_NP`: GENERALIZED ASSIGNMENT belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedAssignment

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan unframeBits)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate `(J, s, E)`: job pairs `(a, k)`, read as the machine `a` of a job and the cost
`k` of the job there; a number `s`, read as the difference between the cost bound and the total
cost; and machine entries `(m, L, M, s')`, checked by `entryOk`. -/
private abbrev Certificate := List (ℕ × ℕ) × ℕ × List (ℕ × List ℕ × List Bool × ℕ)

/-- A machine entry `(m, L, M, s)` for the loads `R`, the capacities `c` and the job pairs `J`:
`m < |c|`, `L` is column `m` of `R` (an entry missing from a row read as `0`), `M` has one bit per
job pair, telling whether the pair's machine is `m`, and the entries of `L ++ [s]` that
`M ++ [true]` picks sum to `c_m`. -/
private def entryOk (R : List (List ℕ)) (c : List ℕ) (J : List (ℕ × ℕ))
    (e : ℕ × List ℕ × List Bool × ℕ) : Bool :=
  decide (e.1 < c.length) &&
    (decide (R.length = e.2.1.length) &&
      (R.zip e.2.1).all fun p => decide (p.1.getD e.1 0 = p.2)) &&
    (decide (J.length = e.2.2.1.length) &&
      (J.zip e.2.2.1).all fun p => p.2 == decide (p.1.1 = e.1)) &&
    decide ((pick (e.2.1 ++ [e.2.2.2]) (e.2.2.1 ++ [true])).sum = c.getD e.1 0)

/-- The check of a certificate `(J, s, E)` against a decoded instance `(R, C, c, K)`: the instance
is well formed; `J` has one pair `(a, k)` per row of `C`, with `a < |c|` and `k` the entry `a` of
that row (`0` if missing); the second components of `J` plus `s` sum to `K`; every machine entry of
`E` passes `entryOk`; and for every pair of `J` some machine entry of `E` names its machine. -/
private def check (i : GeneralizedAssignmentInstance) (T : Certificate) : Bool :=
  i.1.all (fun row => decide (row.length = i.2.2.1.length)) &&
    i.2.1.all (fun row => decide (row.length = i.2.2.1.length)) &&
    decide (i.1.length = i.2.1.length) &&
    (decide (i.2.1.length = T.1.length) &&
      (i.2.1.zip T.1).all fun p =>
        decide (p.2.1 < i.2.2.1.length) && decide (p.1.getD p.2.1 0 = p.2.2)) &&
    decide ((T.1.map Prod.snd).sum + T.2.1 = i.2.2.2) &&
    T.2.2.all (entryOk i.1 i.2.2.1 T.1) &&
    T.1.all fun p => T.2.2.any fun e => decide (e.1 = p.1)

/-! ### The check on raw bit strings -/

-- The normalizing scan: it copies the bits and appends `true` after a final `false`
-- (`Cslib.Complexity.FramedCNF.normalizeNat`). Copy of the private `natStep`, `natFinish`,
-- `scan_nat_aux` and `scan_nat` of `KAnonymityMemNP.lean`.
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

-- The scan that keeps the bits after the first frame (`afterFrame`): the private
-- `cutStep false true` of `FrameLoop.lean`, written out.
private def sndStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, [b])
  | some false, b => (if b then some true else none, [])
  | some true, _ => (some false, [])

-- Copy of the private lemma `afterFrame_eq` of `FrameLoop.lean`, stated for `sndStep`.
private theorem scan_snd : scan sndStep (fun _ => []) (some false) = afterFrame := by
  unfold afterFrame
  congr 1
  funext q b
  cases q with
  | none => rfl
  | some c => cases c <;> rfl

/-- Normalize the payload of every frame of a sequence of frames (`normFrames_frames`). -/
private def normFrames : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap natStep natFinish none

/-- Replace the payload of every frame of a sequence of frames by the bits after the first frame
of that payload. -/
private def sndFrames : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap sndStep (fun _ => []) (some false)

-- `costSS`, `costMask`, `loadSS` and `loadMask` are adapted from the private `guardSS` and `guard`
-- of `KAnonymityMemNP.lean`: a SUBSET-SUM instance of normalized payloads that ends with a
-- difference, and its mask.
/-- The SUBSET-SUM instance of the total cost, read on a raw cost bound `K`, a raw difference `s`
and raw job pairs `J`: when `J` decodes as the pairs `(a₁, k₁), …, (aₙ, kₙ)`, the target `K` and the
numbers `k₁, …, kₙ, s` (`costCheck_eq`). -/
private def costSS (K s J : List Bool) : List Bool :=
  delimit (normalizeNat K) ++ normFrames (sndFrames J) ++ delimit (normalizeNat s)

/-- One `true` per complete frame of `J`, and one more `true`. -/
private def costMask (J : List Bool) : List Bool :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.marks [true] J ++ [true]

/-- The SUBSET-SUM instance of a raw machine entry `e` for raw capacities `c`: when `e` decodes as
`(m, L, M, s)` and `c` as a list, the target `c_m` (`0` if missing) and the numbers
`L₁, …, Lₙ, s` (`loadCheck_eq`). -/
private def loadSS (c e : List Bool) : List Bool :=
  delimit (normalizeNat (frameAt (firstFrame e) c)) ++ normFrames (firstFrame (afterFrame e)) ++
    delimit (normalizeNat (afterFrame (afterFrame (afterFrame e))))

/-- The payload bits of the frames of the third field (the mask `M`) of a raw machine entry
`e = (m, L, M, s)`, and one more `true`. -/
private def loadMask (e : List Bool) : List Bool :=
  unframeBits (firstFrame (afterFrame (afterFrame e))) ++ [true]

/-- A row with as many frames as the capacities `c`, read on `delimit c ++ row`. -/
private def rowOkRaw (c row : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] row c

/-- A job pair `p = (a, k)` with `a` below the number of capacities and `k` the entry `a` of the
cost row `r`, read on `delimit c ++ delimit r ++ p`. -/
private def jobOkRaw (c r p : List Bool) : Bool :=
  frameLt (firstFrame p) c &&
    decide (decodeNat (frameAt (firstFrame p) r) = decodeNat (afterFrame p))

/-- An entry `l` of a load column equal to the entry `m` of the load row `row`, read on
`delimit m ++ delimit row ++ l`. -/
private def colOkRaw (m row l : List Bool) : Bool :=
  decide (decodeNat (frameAt m row) = decodeNat l)

/-- A mask bit `b` telling whether the machine of the job pair `p` is `m`, read on
`delimit m ++ delimit p ++ b`. -/
private def maskOkRaw (m p b : List Bool) : Bool :=
  b.headD false == decide (decodeNat (firstFrame p) = decodeNat m)

/-- A raw machine entry `e = (m, L, M, s)`, read on `delimit (delimit R ++ delimit c ++ J) ++ e`. -/
private def entryOkRaw (ctx e : List Bool) : Bool :=
  frameLt (firstFrame e) (firstFrame (afterFrame ctx)) &&
    all2 colOkRaw (firstFrame e) (firstFrame ctx) (firstFrame (afterFrame e)) &&
    all2 maskOkRaw (firstFrame e) (afterFrame (afterFrame ctx))
      (firstFrame (afterFrame (afterFrame e))) &&
    ssCheck (loadSS (firstFrame (afterFrame ctx)) e) (loadMask e)

/-- A machine entry of `E` names the machine of the job pair `p`, read on `delimit E ++ p`. -/
private def coveredRaw (E p : List Bool) : Bool :=
  anyF (fun a e => decide (decodeNat (firstFrame e) = decodeNat a)) (firstFrame p) E

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF rowOkRaw (firstFrame (afterFrame (afterFrame x))) (firstFrame x) &&
    allF rowOkRaw (firstFrame (afterFrame (afterFrame x))) (firstFrame (afterFrame x)) &&
    all2 (fun _ _ _ => true) [] (firstFrame x) (firstFrame (afterFrame x)) &&
    all2 jobOkRaw (firstFrame (afterFrame (afterFrame x))) (firstFrame (afterFrame x))
      (firstFrame w) &&
    ssCheck (costSS (afterFrame (afterFrame (afterFrame x))) (firstFrame (afterFrame w))
      (firstFrame w)) (costMask (firstFrame w)) &&
    allF entryOkRaw (delimit (firstFrame x) ++
      (delimit (firstFrame (afterFrame (afterFrame x))) ++ firstFrame w))
      (afterFrame (afterFrame w)) &&
    allF coveredRaw (afterFrame (afterFrame w)) (firstFrame w)

-- Copy of the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`, for this module's types.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := GeneralizedAssignmentInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- Copy of the private lemma `decodeNat_eq_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- A decoded list is a sequence of frames whose payloads decode to its entries. Adapted from the
-- private lemma `blocks_of_decode` of `FrameLoop.lean`, stated with the frames instead of
-- `undelimitBlocks`.
private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decodeNat_frameAt {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) (j : List Bool) :
    decodeNat (frameAt j x) = as.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < as.length
  · rw [decodeNat_eq_of_decode (frameAt_decode h hj), List.getD_eq_getElem _ _ hj]
  · obtain ⟨bs, rfl, hf⟩ := blocks_of_decode h
    rw [List.getD_eq_default _ _ (by omega)]
    simp only [frameAt, undelimitBlocks_flatten_delimit]
    rw [List.getD_eq_default _ _ (by rw [hf.length_eq]; omega)]
    rfl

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

private theorem normFrames_sndFrames_of_decode {x : List Bool} {J : List (ℕ × ℕ)}
    (h : bitDecode (α := List (ℕ × ℕ)) x = some J) :
    normFrames (sndFrames x) = (J.map fun p => delimit (encodeNat p.2)).flatten := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode h
  have he : sndFrames (bs.map delimit).flatten = ((bs.map afterFrame).map delimit).flatten := by
    rw [sndFrames, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames, scan_snd,
      List.map_map]
    rfl
  rw [he, normFrames_frames]
  clear h he
  induction hf with
  | nil => rfl
  | @cons b p bs J hb _ ih =>
    obtain ⟨-, h₂⟩ := decode_pair_fields (a := p.1) (b := p.2) hb
    simp only [List.map_cons, List.flatten_cons, normalizeNat_eq_encode_decode,
      decodeNat_eq_of_decode h₂]
    rw [← ih]
    simp only [normalizeNat_eq_encode_decode]

private theorem marks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    Cslib.Complexity.PolynomialEncoding.StreamScan.marks [true] x =
      List.replicate as.length true := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode h
  rw [Cslib.Complexity.PolynomialEncoding.StreamScan.marks_frames, hf.length_eq]
  induction as.length with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl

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

-- Adapted from the private lemma `guard_iff` of `KAnonymityMemNP.lean`.
private theorem costCheck_eq {Kr sr Jr : List Bool} {K s : ℕ} {J : List (ℕ × ℕ)}
    (hK : bitDecode (α := ℕ) Kr = some K) (hs : bitDecode (α := ℕ) sr = some s)
    (hJ : bitDecode (α := List (ℕ × ℕ)) Jr = some J) :
    ssCheck (costSS Kr sr Jr) (costMask Jr) = decide ((J.map Prod.snd).sum + s = K) := by
  have he : costSS Kr sr Jr = encodeSS (J.map Prod.snd ++ [s]) K := by
    rw [encodeSS_eq, costSS, normFrames_sndFrames_of_decode hJ, normalizeNat_eq_encode_decode,
      normalizeNat_eq_encode_decode, decodeNat_eq_of_decode hK, decodeNat_eq_of_decode hs,
      List.map_map]
    rfl
  rw [he, costMask, marks_of_decode hJ, ssCheck_encodeSS, ← List.replicate_succ',
    Cslib.Complexity.SSVerifierSum.pick_all _ _ (by simp)]
  simp

-- Adapted from the private lemma `guard_iff` of `KAnonymityMemNP.lean`.
private theorem loadCheck_eq {cr e : List Bool} {c : List ℕ} {m : ℕ} {L : List ℕ}
    {M : List Bool} {sm : ℕ} (hc : bitDecode (α := List ℕ) cr = some c)
    (he : bitDecode e = some (m, L, M, sm)) :
    ssCheck (loadSS cr e) (loadMask e) =
      decide ((pick (L ++ [sm]) (M ++ [true])).sum = c.getD m 0) := by
  obtain ⟨hm, he₁⟩ := decode_pair_fields he
  obtain ⟨hL, he₂⟩ := decode_pair_fields he₁
  obtain ⟨hM, hsm⟩ := decode_pair_fields he₂
  have hS : loadSS cr e = encodeSS (L ++ [sm]) (c.getD m 0) := by
    rw [encodeSS_eq, loadSS, normFrames_of_decode hL, normalizeNat_eq_encode_decode,
      normalizeNat_eq_encode_decode, decodeNat_frameAt hc, decodeNat_eq_of_decode hm,
      decodeNat_eq_of_decode hsm]
  rw [hS, loadMask, unframeBits_of_decode hM, ssCheck_encodeSS]

private theorem all_true {α : Type} (l : List α) : (l.all fun _ => true) = true :=
  List.all_eq_true.mpr fun _ _ => rfl

private theorem rowOkRaw_eq (cr r : List Bool) {c row : List ℕ}
    (hc : bitDecode (α := List ℕ) cr = some c) (hr : bitDecode (α := List ℕ) r = some row) :
    rowOkRaw cr r = decide (row.length = c.length) := by
  rw [rowOkRaw, all2_decode (Q := fun _ _ => true) hr hc (fun _ _ _ _ _ _ => rfl)]
  simp

private theorem jobOkRaw_eq (cr r p : List Bool) {c row : List ℕ} {q : ℕ × ℕ}
    (hc : bitDecode (α := List ℕ) cr = some c) (hr : bitDecode (α := List ℕ) r = some row)
    (hp : bitDecode p = some q) :
    jobOkRaw cr r p = (decide (q.1 < c.length) && decide (row.getD q.1 0 = q.2)) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := q.1) (b := q.2) hp
  rw [jobOkRaw, frameLt_decode hc, decodeNat_frameAt hr, decodeNat_eq_of_decode h₁,
    decodeNat_eq_of_decode h₂]

private theorem entryOkRaw_eq (Rr cr Jr e : List Bool) {R : List (List ℕ)} {c : List ℕ}
    {J : List (ℕ × ℕ)} {f : ℕ × List ℕ × List Bool × ℕ}
    (hR : bitDecode Rr = some R) (hc : bitDecode cr = some c) (hJ : bitDecode Jr = some J)
    (he : bitDecode e = some f) :
    entryOkRaw (delimit Rr ++ (delimit cr ++ Jr)) e = entryOk R c J f := by
  obtain ⟨m, L, M, sm⟩ := f
  obtain ⟨hm, he₁⟩ := decode_pair_fields he
  obtain ⟨hL, he₂⟩ := decode_pair_fields he₁
  obtain ⟨hM, -⟩ := decode_pair_fields he₂
  have em := decodeNat_eq_of_decode hm
  simp only [entryOkRaw, entryOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hc, em,
    loadCheck_eq hc he]
  rw [all2_decode hR hL (fun row l row' v hrow hl => by
      rw [colOkRaw, decodeNat_frameAt hrow, em, decodeNat_eq_of_decode hl]),
    all2_decode (Q := fun (q : ℕ × ℕ) (b : Bool) => b == decide (q.1 = m)) hJ hM
      (fun p b q b' hp hb => by
        obtain ⟨hq, -⟩ := decode_pair_fields (a := q.1) (b := q.2) hp
        rw [maskOkRaw, bool_eq_of_decode hb, decodeNat_eq_of_decode hq, em]
        rfl)]

private theorem coveredRaw_eq (Er p : List Bool) {E : List (ℕ × List ℕ × List Bool × ℕ)}
    {q : ℕ × ℕ} (hE : bitDecode Er = some E) (hp : bitDecode p = some q) :
    coveredRaw Er p = E.any fun e => decide (e.1 = q.1) := by
  obtain ⟨hq, -⟩ := decode_pair_fields (a := q.1) (b := q.2) hp
  rw [coveredRaw, anyF_decode hE]
  intro e f he
  obtain ⟨hf, -⟩ := decode_pair_fields (a := f.1) (b := f.2) he
  rw [decodeNat_eq_of_decode hf, decodeNat_eq_of_decode hq]

-- Adapted from the private lemma `checkRaw_eq` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : GeneralizedAssignmentInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨R, C, c, K⟩ := i
  obtain ⟨J, s, E⟩ := T
  obtain ⟨hR, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hc, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hJ, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hs, hE⟩ := decode_pair_fields hw₁
  simp only [checkRaw, check, costCheck_eq hK hs hJ]
  rw [allF_decode hR (fun r row hr => rowOkRaw_eq _ r hc hr),
    allF_decode hC (fun r row hr => rowOkRaw_eq _ r hc hr),
    all2_decode (Q := fun _ _ => true) hR hC (fun _ _ _ _ _ _ => rfl),
    all2_decode hC hJ (fun r p row q hr hp => jobOkRaw_eq _ r p hc hr hp),
    allF_decode hE (fun e f he => entryOkRaw_eq _ _ _ e hR hc hJ he),
    allF_decode hJ (fun p q hp => coveredRaw_eq _ p hE hp), all_true, Bool.and_true]

-- Copy of the private lemma `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode {x w : List Bool} {i : GeneralizedAssignmentInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

-- Copy of the private lemma `verify_of_decode_none_left` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := GeneralizedAssignmentInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

-- Copy of the private lemma `verify_of_decode_none_right` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

-- Laid out like the private lemma `polyCheckRaw` of `ConjunctiveBooleanQueryMemNP.lean`; its
-- SUBSET-SUM steps are adapted from the private lemma `polyGuard` of `KAnonymityMemNP.lean`.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have polyNorm : IsPolyTime normalizeNat :=
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have polyNormFrames : IsPolyTime normFrames :=
    Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _
  have polySndFrames : IsPolyTime sndFrames :=
    Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _
  have polyMarks : IsPolyTime (Cslib.Complexity.PolynomialEncoding.StreamScan.marks [true]) :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have polyUnframe : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hD := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hK0 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hT : IsPolyTime fun s : List Bool =>
      (fun _ _ _ => true : List Bool → List Bool → List Bool → Bool) (firstFrame s)
        (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    Cslib.Complexity.isPolyTime_const (α := List Bool) true
  have hRow : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hT (hK0 []) hA hF
  have hJob : IsPolyTime fun s => jobOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyFrameLt ((hA.comp hA).comp hF) hF)
      (polyNatEq (polyFrameAt ((hA.comp hA).comp hF) (hA.comp hF)) ((hA.comp hA).comp hA))
  have hCol : IsPolyTime fun s => colOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq (polyFrameAt hF (hA.comp hF)) (hA.comp hA)
  have hMask : IsPolyTime fun s => maskOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (fun a b => a == b) (polyHead (hA.comp hA)) (polyNatEq ((hA.comp hF).comp hF) hF)
  have hLoadSS : IsPolyTime fun s =>
      loadSS (firstFrame (afterFrame (firstFrame s))) (afterFrame s) :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
        (((polyFrameAt (hA.comp hF) ((hF.comp hA).comp hF)).comp polyNorm).comp hD)
        (((hA.comp hA).comp hF).comp polyNormFrames))
      (((((hA.comp hA).comp hA).comp hA).comp polyNorm).comp hD)
  have hLoadMask : IsPolyTime fun s => loadMask (afterFrame s) :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
      ((((hA.comp hA).comp hA).comp hF).comp polyUnframe) (hK0 [true])
  have hEntry : IsPolyTime fun s => entryOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameLt (hA.comp hF) ((hF.comp hA).comp hF))
      (polyAll2 hCol (hA.comp hF) (hF.comp hF) ((hA.comp hA).comp hF)))
      (polyAll2 hMask (hA.comp hF) ((hF.comp hA).comp hA) (((hA.comp hA).comp hA).comp hF)))
      ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hLoadSS hLoadMask).comp
        Cslib.Complexity.Karp.isPolyTime_ssCheck)
  have hEq : IsPolyTime fun s =>
      (fun a e => decide (decodeNat (firstFrame e) = decodeNat a) :
        List Bool → List Bool → Bool) (firstFrame s) (afterFrame s) :=
    polyNatEq (hA.comp hF) hF
  have hCover : IsPolyTime fun s => coveredRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hEq (hA.comp hF) hF
  have hR := hX.comp hF
  have hC := (hX.comp hA).comp hF
  have hc := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  have hJ := hW.comp hF
  have hs := (hW.comp hA).comp hF
  have hE := (hW.comp hA).comp hA
  have hCostSS : IsPolyTime fun s => costSS (afterFrame (afterFrame (afterFrame (X s))))
      (firstFrame (afterFrame (W s))) (firstFrame (W s)) :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend ((hK.comp polyNorm).comp hD)
        ((hJ.comp polySndFrames).comp polyNormFrames)) ((hs.comp polyNorm).comp hD)
  have hCostMask : IsPolyTime fun s => costMask (firstFrame (W s)) :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hJ.comp polyMarks) (hK0 [true])
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyAllF hRow hc hR) (polyAllF hRow hc hC))
      (polyAll2 hT (hK0 []) hR hC)) (polyAll2 hJob hc hC hJ))
    ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hCostSS hCostMask).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck))
    (polyAllF hEntry (polyPack hR (polyPack hc hJ)) hE)) (polyAllF hCover hE hJ)

-- Adapted from the private lemma `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have polyUnframe : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp polyUnframe
  have hW := polyAfterFrame.comp polyUnframe
  have hinst : PolyDecodable GeneralizedAssignmentInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat)))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Soundness -/

private theorem sum_range_getD {α : Type} (l : List α) (d : α) (f : α → ℕ) :
    (Finset.range l.length).sum (fun j => f (l.getD j d)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    omega

-- The loads that the mask of a machine `p` picks, as a sum over the jobs. Copy of the private
-- lemma `sum_pick_label` of `MultiwayPartition.lean`, renamed.
private theorem sum_pick_eq (as assign : List ℕ) (p : ℕ) (h : assign.length = as.length) :
    (pick as (assign.map (fun q => decide (q = p)))).sum =
      (Finset.range as.length).sum (fun j => if assign.getD j 0 = p then as.getD j 0 else 0) := by
  induction as generalizing assign with
  | nil => simp [pick]
  | cons a as ih =>
    cases assign with
    | nil => simp at h
    | cons q qs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [List.length_cons, Finset.sum_range_succ']
      by_cases e : q = p <;> simp [pick, e, ih qs h, Nat.add_comm]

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

-- Copy of the private lemma `map_eq_of_zip` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem map_eq_of_zip {X Y : Type} (f : X → Y) :
    ∀ (us : List X) (t : List Y), us.length = t.length → (∀ p ∈ us.zip t, f p.1 = p.2) →
      us.map f = t
  | [], [], _, _ => rfl
  | u :: us, e :: t, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    simp [h.1, map_eq_of_zip f us t hl h.2]

private theorem getD_fst (J : List (ℕ × ℕ)) (j : ℕ) :
    (J.map Prod.fst).getD j 0 = (J.getD j (0, 0)).1 :=
  List.getD_map (l := J) (d := (0, 0)) Prod.fst

private theorem getD_column (R : List (List ℕ)) (m j : ℕ) :
    (R.map fun row => row.getD m 0).getD j 0 = (R.getD j []).getD m 0 :=
  List.getD_map (l := R) (d := []) (fun row : List ℕ => row.getD m 0)

private theorem mem_zip_getD {X Y : Type} {l₁ : List X} {l₂ : List Y} (d₁ : X) (d₂ : Y)
    {j : ℕ} (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    (l₁.getD j d₁, l₂.getD j d₂) ∈ l₁.zip l₂ := by
  rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]
  have h : j < (l₁.zip l₂).length := by simp [h₁, h₂]
  have := List.getElem_mem h
  rwa [List.getElem_zip] at this

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : GeneralizedAssignmentInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ GeneralizedAssignmentFeasible i := by
  obtain ⟨R, C, c, K⟩ := i
  obtain ⟨J, s, E⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨⟨hRw, hCw⟩, hRC⟩, hCJ, hjobs⟩, hcost⟩, hE⟩, hcov⟩ := h
  have hRJ : R.length = J.length := hRC.trans hCJ
  have hjob : ∀ j < R.length, (J.getD j (0, 0)).1 < c.length ∧
      (C.getD j []).getD (J.getD j (0, 0)).1 0 = (J.getD j (0, 0)).2 := by
    intro j hj
    have := hjobs _ (mem_zip_getD [] (0, 0) (hRC ▸ hj) (hRJ ▸ hj))
    simpa using this
  refine ⟨⟨hRw, hCw, hRC⟩, J.map Prod.fst, by simp [hRJ], fun j hj => ?_, fun m hm => ?_, ?_⟩
  all_goals dsimp only at *
  · rw [getD_fst]
    exact (hjob j hj).1
  · by_cases hex : ∃ j < R.length, (J.getD j (0, 0)).1 = m
    · obtain ⟨j, hj, hjm⟩ := hex
      have hjJ : j < J.length := hRJ ▸ hj
      have hmem : J.getD j (0, 0) ∈ J := by
        rw [List.getD_eq_getElem _ _ hjJ]
        exact List.getElem_mem hjJ
      obtain ⟨⟨m', L, M, sm⟩, heE, he1⟩ := hcov _ hmem
      dsimp only at he1
      rw [hjm] at he1
      subst he1
      have hok := hE _ heE
      simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
        at hok
      obtain ⟨⟨⟨-, hRL, hcol⟩, hJM, hmask⟩, hsum⟩ := hok
      have hL : R.map (fun row => row.getD m' 0) = L := map_eq_of_zip _ R L hRL hcol
      have hM : (J.map Prod.fst).map (fun q => decide (q = m')) = M := by
        rw [List.map_map]
        exact map_eq_of_zip _ J M hJM fun p hp => (hmask p hp).symm
      rw [← hL, ← hM, pick_append_true _ _ _ (by simp [hRJ]), List.sum_append,
        List.sum_singleton, sum_pick_eq _ _ _ (by simp [hRJ])] at hsum
      simp only [List.length_map, getD_column] at hsum
      omega
    · push Not at hex
      rw [Finset.sum_eq_zero fun j hj => by
        rw [getD_fst, ite_eq_right_iff.mpr fun h => absurd h (hex j (Finset.mem_range.mp hj))]]
      exact Nat.zero_le _
  · have he : (Finset.range R.length).sum
        (fun j => (C.getD j []).getD ((J.map Prod.fst).getD j 0) 0) =
        (Finset.range J.length).sum (fun j => (J.getD j (0, 0)).2) := by
      rw [← hRJ]
      exact Finset.sum_congr rfl fun j hj => by
        rw [getD_fst]
        exact (hjob j (Finset.mem_range.mp hj)).2
    rw [he, sum_range_getD J (0, 0) Prod.snd]
    omega

/-! ### Completeness -/

/-- The job pairs of an assignment `a`: for each row `j` of `R`, the pair `(a_j, C_{j,a_j})` (a
missing entry read as `0`). -/
private def jobsOf (R C : List (List ℕ)) (a : List ℕ) : List (ℕ × ℕ) :=
  (List.range R.length).map fun j => (a.getD j 0, (C.getD j []).getD (a.getD j 0) 0)

/-- The machine entry of machine `m`: the column `m` of `R` (a missing entry read as `0`), the mask
of the pairs of `J` whose machine is `m`, and the difference between `c_m` and the loads that mask
picks (`0` if they exceed `c_m`). -/
private def entryOf (R : List (List ℕ)) (c : List ℕ) (J : List (ℕ × ℕ)) (m : ℕ) :
    ℕ × List ℕ × List Bool × ℕ :=
  (m, R.map (fun row => row.getD m 0), J.map (fun p => decide (p.1 = m)),
    c.getD m 0 - (pick (R.map (fun row => row.getD m 0)) (J.map fun p => decide (p.1 = m))).sum)

/-- The certificate of an assignment `a`: its job pairs, the difference between `K` and their
costs (`0` if they exceed `K`), and the machine entries of all machines. -/
private def certificateOf (i : GeneralizedAssignmentInstance) (a : List ℕ) : Certificate :=
  (jobsOf i.1 i.2.1 a, i.2.2.2 - ((jobsOf i.1 i.2.1 a).map Prod.snd).sum,
    (List.range i.2.2.1.length).map (entryOf i.1 i.2.2.1 (jobsOf i.1 i.2.1 a)))

private theorem getD_jobsOf (R C : List (List ℕ)) (a : List ℕ) {j : ℕ} (hj : j < R.length) :
    (jobsOf R C a).getD j (0, 0) = (a.getD j 0, (C.getD j []).getD (a.getD j 0) 0) := by
  rw [jobsOf, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

private theorem mem_jobsOf {R C : List (List ℕ)} {a : List ℕ} {p : ℕ × ℕ}
    (hp : p ∈ jobsOf R C a) :
    ∃ j < R.length, p = (a.getD j 0, (C.getD j []).getD (a.getD j 0) 0) := by
  simp only [jobsOf, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  exact ⟨j, hj, rfl⟩

-- Copy of the private lemma `mem_zip_map_self` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem mem_zip_map_self {X Y : Type} (f : X → Y) :
    ∀ (us : List X) (p : X × Y), p ∈ us.zip (us.map f) → p.1 ∈ us ∧ p.2 = f p.1
  | [], _, h => by simp at h
  | u :: us, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := mem_zip_map_self f us p h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- **Completeness.** A well-formed instance with a feasible assignment `a` passes the certificate
of `a`. -/
private theorem check_complete {i : GeneralizedAssignmentInstance} (hw : WellFormed i)
    {a : List ℕ} (hrange : ∀ j < i.1.length, a.getD j 0 < i.2.2.1.length)
    (hload : ∀ m < i.2.2.1.length, (Finset.range i.1.length).sum (fun j =>
      if a.getD j 0 = m then (i.1.getD j []).getD m 0 else 0) ≤ i.2.2.1.getD m 0)
    (hcost : (Finset.range i.1.length).sum
      (fun j => (i.2.1.getD j []).getD (a.getD j 0) 0) ≤ i.2.2.2) :
    check i (certificateOf i a) = true := by
  obtain ⟨R, C, c, K⟩ := i
  obtain ⟨hRw, hCw, hRC⟩ := hw
  dsimp only at hrange hload hcost hRw hCw hRC ⊢
  set J := jobsOf R C a with hJdef
  have hJl : J.length = R.length := by simp [hJdef, jobsOf]
  have hfst : ∀ j < R.length, (J.map Prod.fst).getD j 0 = a.getD j 0 := by
    intro j hj
    rw [getD_fst, hJdef, getD_jobsOf R C a hj]
  have hJsum : (J.map Prod.snd).sum =
      (Finset.range R.length).sum (fun j => (C.getD j []).getD (a.getD j 0) 0) := by
    rw [← sum_range_getD J (0, 0) Prod.snd, hJl]
    exact Finset.sum_congr rfl fun j hj => by
      rw [hJdef, getD_jobsOf R C a (Finset.mem_range.mp hj)]
  simp only [check, certificateOf, ← hJdef, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hRw, hCw⟩, hRC⟩, (hJl.trans hRC).symm, fun p hp => ?_⟩, by omega⟩,
    fun e he => ?_⟩, fun p hp => ?_⟩
  · -- the job pairs
    obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip] at hjp
    subst hjp
    have hjR : j < R.length := by simp at hj; omega
    have hJj : J[j] = (a.getD j 0, (C.getD j []).getD (a.getD j 0) 0) := by
      rw [← List.getD_eq_getElem J (0, 0), hJdef, getD_jobsOf R C a hjR]
    rw [hJj, ← List.getD_eq_getElem C []]
    exact ⟨hrange j hjR, rfl⟩
  · -- the machine entries
    simp only [List.mem_map, List.mem_range] at he
    obtain ⟨m, hm, rfl⟩ := he
    unfold entryOk entryOf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
      List.length_map]
    have hlen : (J.map fun p => decide (p.1 = m)).length =
        (R.map fun row => row.getD m 0).length := by
      simp [hJl]
    have hsum := sum_pick_eq (R.map fun row => row.getD m 0) (J.map Prod.fst) m (by simp [hJl])
    rw [List.map_map] at hsum
    have hle : (pick (R.map fun row => row.getD m 0) (J.map fun p => decide (p.1 = m))).sum ≤
        c.getD m 0 := by
      refine le_of_eq_of_le ?_ (hload m hm)
      rw [show (fun p : ℕ × ℕ => decide (p.1 = m)) = (fun q => decide (q = m)) ∘ Prod.fst from rfl,
        hsum]
      simp only [List.length_map]
      exact Finset.sum_congr rfl fun j hj => by
        rw [hfst j (Finset.mem_range.mp hj), getD_column]
    refine ⟨⟨⟨hm, trivial, fun p hp => ?_⟩, trivial, fun p hp => ?_⟩, ?_⟩
    · obtain ⟨-, h2⟩ := mem_zip_map_self _ _ p hp
      exact h2.symm
    · obtain ⟨-, h2⟩ := mem_zip_map_self _ _ p hp
      rw [h2]
    · rw [pick_append_true _ _ _ hlen, List.sum_append, List.sum_singleton]
      omega
  · -- every job pair has a machine entry
    obtain ⟨j, hj, rfl⟩ := mem_jobsOf hp
    refine ⟨entryOf R c J (a.getD j 0), List.mem_map.mpr ⟨a.getD j 0,
      List.mem_range.mpr (hrange j hj), rfl⟩, rfl⟩

/-! ### The certificate is short -/

-- Copy of the private lemma `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem size_le_of_decode_nat {x : List Bool} {v : ℕ}
    (h : bitDecode (α := ℕ) x = some v) : v.size ≤ x.length + 1 := by
  rw [← decodeNat_eq_of_decode h]
  exact size_decodeNat_le x

private theorem size_le_of_decode_list {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) : ∀ v ∈ as, v.size ≤ x.length + 1 := by
  have hs := sum_le_of_decode (fun v : ℕ => v.size - 1)
    (fun b v hb => by have := size_le_of_decode_nat hb; omega) h
  intro v hv
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : ℕ => v.size - 1) hv)
  omega

private theorem size_le_of_decode_rows {x : List Bool} {rows : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) x = some rows) :
    ∀ row ∈ rows, ∀ v ∈ row, v.size ≤ x.length + 1 := by
  have hs := sum_le_of_decode (fun row : List ℕ => (row.map fun v : ℕ => v.size - 1).sum)
    (fun b row hb => sum_le_of_decode (fun v : ℕ => v.size - 1)
      (fun p v hp => by have := size_le_of_decode_nat hp; omega) hb) h
  intro row hrow v hv
  have h₁ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : ℕ => v.size - 1) hv)
  have h₂ := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun row : List ℕ => (row.map fun v : ℕ => v.size - 1).sum) hrow)
  omega

private theorem size_getD_le {as : List ℕ} {B : ℕ} (h : ∀ v ∈ as, v.size ≤ B) (j : ℕ) :
    (as.getD j 0).size ≤ B := by
  by_cases hj : j < as.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

private theorem rows_getD_le {rows : List (List ℕ)} {B : ℕ}
    (h : ∀ row ∈ rows, ∀ v ∈ row, v.size ≤ B) (j : ℕ) : ∀ v ∈ rows.getD j [], v.size ≤ B := by
  by_cases hj : j < rows.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

private theorem size_le_of_lt {v N : ℕ} (h : v < N) : v.size ≤ N :=
  Nat.size_le.mpr (h.trans Nat.lt_two_pow_self)

-- Generalizes `Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le` to any encoded type,
-- with the same proof.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (E : ℕ)
    (h : ∀ y ∈ l, (bitEncode y).length ≤ E) : (bitEncode l).length ≤ l.length * (2 * E + 1) := by
  induction l with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    rfl
  | cons y l ih =>
    have hy := h y (by simp)
    have hl := ih fun z hz => h z (by simp [hz])
    change (delimit (bitEncode y) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

-- Generalizes `MetaMathlibExt.BinaryNatEncoding.bitEncode_pair_nat_length` to any encoded pair.
private theorem length_encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

-- Follows the plan of the private lemma `length_certificateOf_le_of_decode` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The certificate is short.** On an encoding `x` of an instance, the certificate of an
assignment that puts each job on a machine below the number of capacities is at most
`64 (|x| + 1)³` bits long. -/
private theorem length_certificateOf_le {x : List Bool} {i : GeneralizedAssignmentInstance}
    (hx : bitDecode x = some i) {a : List ℕ}
    (hrange : ∀ j < i.1.length, a.getD j 0 < i.2.2.1.length) :
    (bitEncode (certificateOf i a)).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨R, C, c, K⟩ := i
  dsimp only at hrange
  obtain ⟨Rr, x₁, rfl, hR, hx₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Cr, x₂, rfl, hC, hx₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₁
  obtain ⟨cr, Kr, rfl, hc, hK⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₂
  set X := (delimit Rr ++ (delimit Cr ++ (delimit cr ++ Kr))).length with hX
  have hXl : X = 2 * Rr.length + 1 + (2 * Cr.length + 1 + (2 * cr.length + 1 + Kr.length)) := by
    simp [hX, length_delimit]
  set B := X + 1 with hB
  have hn : R.length ≤ B := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hR
    omega
  have hN : c.length ≤ B := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hc
    omega
  have hRs : ∀ row ∈ R, ∀ v ∈ row, v.size ≤ B := fun row hrow v hv => by
    have := size_le_of_decode_rows hR row hrow v hv
    omega
  have hCs : ∀ row ∈ C, ∀ v ∈ row, v.size ≤ B := fun row hrow v hv => by
    have := size_le_of_decode_rows hC row hrow v hv
    omega
  have hcs : ∀ v ∈ c, v.size ≤ B := fun v hv => by
    have := size_le_of_decode_list hc v hv
    omega
  have hKs : K.size ≤ B := by
    have := size_le_of_decode_nat hK
    omega
  set J := jobsOf R C a with hJdef
  have hJl : J.length ≤ B := by simp [hJdef, jobsOf]; omega
  -- the job pairs
  have hJe : (bitEncode J).length ≤ B * (2 * (3 * B + 1) + 1) := by
    refine (length_encode_list_le J (3 * B + 1) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ hJl)
    obtain ⟨j, hj, rfl⟩ := mem_jobsOf hp
    have ha : (a.getD j 0).size ≤ B := by
      have := size_le_of_lt (hrange j hj)
      omega
    have hk := size_getD_le (rows_getD_le hCs j) (a.getD j 0)
    rw [length_encode_pair, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    omega
  -- the difference between the cost bound and the costs
  have hse : (bitEncode (K - (J.map Prod.snd).sum)).length ≤ B := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans hKs
  -- the machine entries
  have hEe : (bitEncode ((List.range c.length).map (entryOf R c J))).length ≤
      B * (2 * (2 * B + 1 + (2 * (B * (2 * B + 1)) + 1 + (2 * (3 * B) + 1 + B))) + 1) := by
    refine (length_encode_list_le _ _ fun e he => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hN))
    simp only [List.mem_map, List.mem_range] at he
    obtain ⟨m, hm, rfl⟩ := he
    have hms : m.size ≤ B := by
      have := size_le_of_lt hm
      omega
    have hL : (bitEncode (R.map fun row => row.getD m 0)).length ≤ B * (2 * B + 1) := by
      refine (length_encode_list_le _ B fun v hv => ?_).trans
        (Nat.mul_le_mul_right _ (by simpa using hn))
      simp only [List.mem_map] at hv
      obtain ⟨row, hrow, rfl⟩ := hv
      rw [BinaryNatEncoding.length_bitEncode]
      exact size_getD_le (hRs row hrow) m
    have hM : (bitEncode (J.map fun p => decide (p.1 = m))).length ≤ 3 * B := by
      refine (length_encode_list_le _ 1 fun b _ => le_refl _).trans ?_
      simp only [List.length_map]
      omega
    have hsm : (bitEncode (c.getD m 0 - (pick (R.map fun row => row.getD m 0)
        (J.map fun p => decide (p.1 = m))).sum)).length ≤ B := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (Nat.sub_le _ _)).trans (size_getD_le hcs m)
    simp only [entryOf, length_encode_pair, BinaryNatEncoding.length_bitEncode] at hL hM hsm ⊢
    omega
  simp only [certificateOf, ← hJdef, length_encode_pair]
  have hB1 : 1 ≤ B := by omega
  have hfinal : 2 * (B * (2 * (3 * B + 1) + 1)) + 1 + (2 * B + 1 +
      B * (2 * (2 * B + 1 + (2 * (B * (2 * B + 1)) + 1 + (2 * (3 * B) + 1 + B))) + 1)) ≤
      64 * B ^ 3 := by
    nlinarith [hB1]
  have := hfinal
  omega

/-- **GENERALIZED ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem generalizedAssignment_mem_NP :
    generalizedAssignmentDec ∈ Cslib.Complexity.NP := by
  -- The proof follows the proof of `conjunctiveBooleanQuery_mem_NP` in
  -- `ConjunctiveBooleanQueryMemNP.lean` step for step.
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases hx : bitDecode (α := GeneralizedAssignmentInstance) x with
  | none =>
    simp [generalizedAssignmentDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [generalizedAssignmentDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, a, -, hrange, hload, hcost⟩
      refine ⟨bitEncode (certificateOf i a), length_certificateOf_le hx hrange, ?_⟩
      rw [verify_of_decode hx (bitDecode_bitEncode _)]
      exact check_complete hw hrange hload hcost
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.GeneralizedAssignment
