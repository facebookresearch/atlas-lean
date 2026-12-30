/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCycleDirectedDefs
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
# HAMILTONIAN CYCLE (DIRECTED) belongs to NP

A certificate is a list `c` of vertices: the order of a directed Hamiltonian cycle. The check
`check i c` asks that the instance `(n, E)` is well formed, that `c` lists `n` vertices below `n`
with no repetition, and that an arc of `E` leads from every vertex of `c` to the next one, and
from the last one to the first one.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  directed Hamiltonian cycle (`n` distinct vertices below `n` are all the vertices below `n`), and
  a well-formed instance passes the vertex list of each of its directed Hamiltonian cycles.
* The certificate is short: an arc of the cycle starts at every vertex, so `n` is at most the
  number of listed arcs, and on a bit string `x` that decodes to the instance, the canonical
  encoding of the vertex list has at most `|x| (2 |x| + 1)` bits (`length_encode_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`. Repetitions are found by the
  frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` once every
  binary payload is normalized by a finite-state scan mapped over the frames
  (`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`); `checkRaw_eq` relates the raw check
  to `check`, and `polyVerify` says that `verify` is polynomial-time.
* `hamiltonianCycleDirected_mem_NP`: HAMILTONIAN CYCLE (DIRECTED) belongs to NP.

Adapted code: `verify`, `verify_of_decode`, `verify_of_decode_none_left`,
`verify_of_decode_none_right` and `polyVerify` are adapted from the private declarations of the
same names in `ConjunctiveBooleanQueryMemNP.lean`, whose `checkRaw_eq` and `polyCheckRaw` the
declarations of the same names here follow; `arcIsRaw` is a copy of its private `pairEqRaw`, and
the proof of `hamiltonianCycleDirected_mem_NP` follows that of `conjunctiveBooleanQuery_mem_NP`.
`natStep`, `natFinish`, `scan_nat_aux` and `scan_nat` are copies of the private declarations of
the same names in `KAnonymityMemNP.lean`, and `countCheck_encode` is adapted from its private
`canon_iff`. The first steps of `frameMap_decode` repeat the private `blocks_of_decode` of
`FrameLoop.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyAppend polyDelimit polyPair)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the vertices in the order of a directed Hamiltonian cycle. -/
private abbrev Certificate := List ℕ

/-- Whether the arc `e` has both endpoints below `n` and two distinct endpoints. -/
private def arcOk (n : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)

/-- Whether, in a nonempty list of vertices, an arc of `E` leads from every vertex to the next one
and from the last one to the first one; `false` on the empty list. -/
private def cycleOk (E : List (ℕ × ℕ)) : Certificate → Bool
  | [] => false
  | a :: t => ((a :: t).zip (t ++ [a])).all fun p => DAdj E p.1 p.2

/-- The check of a certificate against a decoded instance. -/
private def check (i : HamiltonianCycleDirectedInstance) (c : Certificate) : Bool :=
  decide (0 < i.1) && decide i.2.Nodup && i.2.all (arcOk i.1) && decide (c.length = i.1) &&
    c.all (fun v => decide (v < i.1)) && decide c.Nodup && cycleOk i.2 c

/-- On a nonempty list `c` of vertices, `cycleOk` is the arc condition of the problem, with the
index of the next vertex taken modulo the length of `c`. -/
private theorem cycleOk_iff (E : List (ℕ × ℕ)) {c : Certificate} (hc : c ≠ []) :
    cycleOk E c = true ↔
      ∀ j < c.length, DAdj E (c.getD j 0) (c.getD ((j + 1) % c.length) 0) = true := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hc
  -- The entry of `t ++ [a]` at `j` follows the entry of `a :: t` at `j`, cyclically.
  have hnext (j : ℕ) (hj : j < (t ++ [a]).length) :
      (t ++ [a])[j] = (a :: t).getD ((j + 1) % (a :: t).length) 0 := by
    have hr : (a :: t).rotate 1 = t ++ [a] := by simp [List.rotate_cons_succ]
    have hj' : j < ((a :: t).rotate 1).length := by rwa [hr]
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by simp)), ← List.getElem_rotate _ _ _ hj']
    exact List.getElem_of_eq hr.symm hj
  simp only [cycleOk, List.all_eq_true]
  constructor
  · intro h j hj
    have hj' : j < ((a :: t).zip (t ++ [a])).length := by simpa using hj
    have hp := h _ (List.getElem_mem hj')
    rw [List.getElem_zip] at hp
    rwa [List.getD_eq_getElem _ _ hj, ← hnext j (by simpa using hj)]
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < (a :: t).length := by simp at hj ⊢; omega
    have hq := h j hj'
    rw [List.getD_eq_getElem _ _ hj', ← hnext j (by simp at hj ⊢; omega)] at hq
    rwa [List.getElem_zip]

/-- A list of `n` numbers that contains every number below `n` contains only numbers below
`n`. -/
private theorem lt_of_mem_of_length {c : List ℕ} {n : ℕ} (hlen : c.length = n)
    (hall : ∀ v < n, v ∈ c) : ∀ v ∈ c, v < n := by
  have hperm : (List.range n).Perm c :=
    (List.subperm_of_subset List.nodup_range fun v hv =>
      hall v (List.mem_range.mp hv)).perm_of_length_le (by simp [hlen])
  exact fun v hv => List.mem_range.mp (hperm.mem_iff.mpr hv)

/-- **Soundness.** A passing certificate gives a well-formed instance with a directed Hamiltonian
cycle. -/
private theorem check_sound {i : HamiltonianCycleDirectedInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ HamiltonianCycleDirectedFeasible i := by
  obtain ⟨n, E⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hE⟩, harcs⟩, hlen⟩, hlt⟩, hc⟩, hcyc⟩ := h
  simp only [arcOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at harcs
  have hne : c ≠ [] := by
    rintro rfl
    simp only [List.length_nil] at hlen
    omega
  refine ⟨⟨hn, hE, fun e he => ?_⟩, c, hc, hlen, fun v hv => ?_, ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := harcs e he
    exact ⟨h₁, h₂, h₃⟩
  · -- `n` distinct numbers below `n` are all the numbers below `n`.
    have hperm : c.Perm (List.range n) :=
      (List.subperm_of_subset hc fun u hu =>
        List.mem_range.mpr (hlt u hu)).perm_of_length_le (by simp [hlen])
    exact hperm.mem_iff.mpr (List.mem_range.mpr hv)
  · have hj := (cycleOk_iff E hne).mp hcyc
    rwa [hlen] at hj

/-- **Completeness.** A well-formed instance passes the vertex list of each of its directed
Hamiltonian cycles. -/
private theorem check_complete {i : HamiltonianCycleDirectedInstance} (hw : WellFormed i)
    {c : Certificate} (hc : c.Nodup) (hlen : c.length = i.1) (hall : ∀ v < i.1, v ∈ c)
    (hadj : ∀ j < i.1, DAdj i.2 (c.getD j 0) (c.getD ((j + 1) % i.1) 0) = true) :
    check i c = true := by
  obtain ⟨n, E⟩ := i
  obtain ⟨hn, hE, harcs⟩ := hw
  dsimp only at hlen hall hadj hn hE harcs
  have hne : c ≠ [] := by
    rintro rfl
    simp only [List.length_nil] at hlen
    omega
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hn, hE⟩, fun e he => ?_⟩, hlen⟩, lt_of_mem_of_length hlen hall⟩, hc⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := harcs e he
    simp [arcOk, h₁, h₂, h₃]
  · rw [cycleOk_iff E hne, hlen]
    exact hadj

/-! ### The certificate is short -/

/-- **The certificate is short.** Let `x` be a bit string that decodes to an instance `(n, E)`, and
let `c` be a list of `n` numbers that contains every number below `n` such that, for every
`j < n`, `E` lists the arc from the entry of `c` at `j` to the entry at `(j + 1) mod n`. Then the
canonical encoding of `c` has at most `|x| (2 |x| + 1)` bits: an arc of `E` starts at every number
below `n`, so `n` is at most the length of `E`. -/
private theorem length_encode_le {x : List Bool} {i : HamiltonianCycleDirectedInstance}
    (hx : bitDecode x = some i) {c : Certificate} (hlen : c.length = i.1)
    (hall : ∀ v < i.1, v ∈ c)
    (hadj : ∀ j < i.1, DAdj i.2 (c.getD j 0) (c.getD ((j + 1) % i.1) 0) = true) :
    (bitEncode c).length ≤ x.length * (2 * x.length + 1) := by
  obtain ⟨n, E⟩ := i
  dsimp only at hlen hall hadj
  -- Every vertex below `n` starts an arc.
  have hsub : List.range n ⊆ E.map Prod.fst := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hall v (List.mem_range.mp hv))
    have h := hadj j (hlen ▸ hj)
    rw [List.getD_eq_getElem _ _ hj] at h
    simp only [DAdj, List.contains_iff_mem] at h
    exact List.mem_map.mpr ⟨_, h, rfl⟩
  have hnE : n ≤ E.length := by
    simpa using (List.subperm_of_subset List.nodup_range hsub).length_le
  have hnx : n ≤ x.length := hnE.trans (decoded_snd_list_length_le hx)
  calc (bitEncode c).length ≤ n * (2 * n + 1) :=
        bounded_nat_list_encode_length_le c n hlen.le (lt_of_mem_of_length hlen hall)
    _ ≤ x.length * (2 * x.length + 1) := Nat.mul_le_mul hnx (by omega)

/-! ### Normalizing binary payloads frame by frame -/

/-- The step of the scan that normalizes a binary payload: it copies the bit read and records it
as the last bit read. -/
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

/-- The final output of the scan that normalizes a binary payload: `true` when the last bit read
is `false`, and nothing otherwise. -/
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

/-- Started in the state `q`, the normalizing scan copies a payload `p` and appends `true` when the
last bit of `p`, or the bit recorded in `q` when `p` is empty, is `false`. -/
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

/-- The scan sends a binary payload to its normalization. -/
private theorem scan_nat (p : List Bool) :
    scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

/-- The step of the scan that normalizes both fields of a raw pair `delimit p ++ r` of binary
payloads. The state records whether the first frame is over, whether a payload bit of the first
frame is due, and the last bit read of the current field. -/
private def arcStep : Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (true, _, _), b => ((true, false, some b), [b])
  | (false, true, _), b => ((false, false, some b), [true, b])
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false => ((true, false, none), delimit (natFinish l))

/-- The final output of the scan that normalizes both fields of a raw pair: after the first frame,
`true` when the second field is nonempty and its last bit is `false`; nothing otherwise. -/
private def arcFinish : Bool × Bool × Option Bool → List Bool
  | (true, _, l) => natFinish l
  | (false, _, _) => []

/-- After the first frame, the scan of a raw pair runs as the normalizing scan. -/
private theorem scan_arc_snd (s : Bool) (l : Option Bool) (r : List Bool) :
    scan arcStep arcFinish (true, s, l) r = scan natStep natFinish l r := by
  induction r generalizing s l with
  | nil => rfl
  | cons b r ih => simp only [scan, arcStep, natStep, ih]

/-- Started in the state `(false, false, l)` on `delimit p ++ r`, the scan writes, in a frame, the
output of the normalizing scan of `p` started in the state `l`, followed by the output of the
normalizing scan of `r`. -/
private theorem scan_arc_fst (p r : List Bool) (l : Option Bool) :
    scan arcStep arcFinish (false, false, l) (delimit p ++ r) =
      delimit (scan natStep natFinish l p) ++ scan natStep natFinish none r := by
  induction p generalizing l with
  | nil => simp [delimit, scan, arcStep, scan_arc_snd]
  | cons b p ih =>
    simp only [delimit, List.cons_append, scan, arcStep, natStep, ih, List.nil_append]

/-- The scan sends a raw pair that decodes to `a` to the canonical encoding of `a`. -/
private theorem scan_arc {e : List Bool} {a : ℕ × ℕ} (h : bitDecode e = some a) :
    scan arcStep arcFinish (false, false, none) e = bitEncode a := by
  obtain ⟨u, v⟩ := a
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  rw [scan_arc_fst, scan_nat, scan_nat, normalizeNat_eq_encode_decode,
    normalizeNat_eq_encode_decode, Option.some.inj hp, Option.some.inj hr]
  rfl

/-- Mapping a scan over the frames of a raw list that decodes to `as`, when the scan sends every
payload that decodes to an element to the canonical encoding of that element, gives the canonical
encoding of `as`. -/
private theorem frameMap_decode {α Q : Type} [BitstringEncoding α]
    {step : Q → Bool → Q × List Bool} {finish : Q → List Bool} {q₀ : Q}
    (hs : ∀ p a, bitDecode (α := α) p = some a → scan step finish q₀ p = bitEncode a)
    {x : List Bool} {as : List α} (h : bitDecode x = some as) :
    FrameMap.frameMap step finish q₀ x = bitEncode as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, FrameMap.frameMap_frames]
  change _ = ((as.map bitEncode).map delimit).flatten
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp only [List.map_cons, List.flatten_cons, hs _ _ hba, ih]

/-- On the canonical encoding of a list, the frame-multiplicity check that asks every frame to occur
fewer than two times accepts exactly when the list has no repetition. -/
private theorem countCheck_encode {α : Type} [BitstringEncoding α] (l : List α) :
    FrameCount.countCheck false (bitEncode l) [true, true] = true ↔ l.Nodup := by
  have hinj : Function.Injective (bitEncode : α → List Bool) :=
    (BitstringEncoding.toEncoding (α := α)).encode_injective
  change FrameCount.countCheck false ((l.map bitEncode).map delimit).flatten [true, true] = _ ↔ _
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  rw [← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ l.map bitEncode
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

/-! ### The check on raw bit strings -/

/-- Whether the arc `e` has both endpoints below `N` and two distinct endpoints, the endpoints and
`N` read as binary numbers; read on `delimit N ++ e`. -/
private def arcOkRaw (N e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat N) &&
    decide (decodeNat (afterFrame e) < decodeNat N) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e))

/-- Whether the vertex `v` is below `N`, both read as binary numbers; read on `delimit N ++ v`. -/
private def vertexOkRaw (N v : List Bool) : Bool :=
  decide (decodeNat v < decodeNat N)

/-- Whether the arc `e` leads from the vertex `u` to the vertex `v`, all read as binary numbers;
read on `delimit (delimit u ++ v) ++ e`. -/
private def arcIsRaw (uv e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame uv))

/-- Whether `E` is a sequence of complete frames one of which is an arc from the vertex `u` to the
vertex `v`; read on `delimit E ++ delimit u ++ v`. -/
private def adjRaw (E u v : List Bool) : Bool :=
  anyF arcIsRaw (delimit u ++ v) E

/-- For `w = delimit p ++ r`, the bit string `r ++ delimit p`: the first frame of `w` moved to the
end. -/
private def rotRaw (w : List Bool) : List Bool :=
  afterFrame w ++ delimit (firstFrame w)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame x)) &&
    FrameCount.countCheck false
      (FrameMap.frameMap arcStep arcFinish (false, false, none) (afterFrame x)) [true, true] &&
    allF arcOkRaw (firstFrame x) (afterFrame x) && frameCountEq (firstFrame x) w &&
    allF vertexOkRaw (firstFrame x) w &&
    FrameCount.countCheck false (FrameMap.frameMap natStep natFinish none w) [true, true] &&
    all2 adjRaw (afterFrame x) w (rotRaw w)

/-- **The verifier.** The instance and the certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := HamiltonianCycleDirectedInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

/-- On a raw arc that decodes to `d`, the raw arc check is `arcOk`. -/
private theorem arcOkRaw_eq (N e : List Bool) {d : ℕ × ℕ} (he : bitDecode e = some d) :
    arcOkRaw N e = arcOk (decodeNat N) d := by
  obtain ⟨d₁, d₂⟩ := d
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  simp only [arcOkRaw, arcOk, Option.some.inj he₁, Option.some.inj he₂]

/-- On a decoded arc list and two decoded vertices, the raw adjacency check is `DAdj`. -/
private theorem adjRaw_eq (Ew u v : List Bool) {E : List (ℕ × ℕ)} {a b : ℕ}
    (hE : bitDecode Ew = some E) (hu : bitDecode (α := ℕ) u = some a)
    (hv : bitDecode (α := ℕ) v = some b) : adjRaw Ew u v = DAdj E a b := by
  rw [adjRaw, anyF_decode hE (Q := fun e => decide (e.1 = a) && decide (e.2 = b))]
  · rw [Bool.eq_iff_iff]
    simp [DAdj]
  · intro f g hf
    obtain ⟨g₁, g₂⟩ := g
    obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
    simp only [arcIsRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hf₁,
      Option.some.inj hf₂, Option.some.inj hu, Option.some.inj hv]

/-- A raw list of vertices that decodes to `a :: t` has a rotation that decodes to `t ++ [a]`. -/
private theorem decode_rotRaw {w : List Bool} {a : ℕ} {t : List ℕ}
    (hw : bitDecode (α := List ℕ) w = some (a :: t)) :
    bitDecode (α := List ℕ) (rotRaw w) = some (t ++ [a]) := by
  rw [decode_list_nat] at hw
  obtain ⟨bs, hb, hbs⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨p, ps, rfl⟩ : ∃ p ps, bs = p :: ps := by
    cases bs with
    | nil => simp at hbs
    | cons p ps => exact ⟨p, ps, rfl⟩
  simp only [List.map_cons, List.cons.injEq] at hbs
  obtain ⟨rfl, rfl⟩ := hbs
  have hr : rotRaw w = ((ps ++ [p]).map delimit).flatten := by
    rw [blocks_decode_sound hb]
    simp [rotRaw]
  rw [hr, decode_list_nat, undelimitBlocks_flatten_delimit]
  simp

/-- On a decoded arc list `E` and a decoded certificate `c`, the raw check of consecutive vertices
is `cycleOk E c`. -/
private theorem cycleRaw_eq (Ew w : List Bool) {E : List (ℕ × ℕ)} {c : Certificate}
    (hE : bitDecode Ew = some E) (hw : bitDecode w = some c) :
    all2 adjRaw Ew w (rotRaw w) = cycleOk E c := by
  cases c with
  | nil =>
    have hw0 : w = [] := by
      rw [decode_list_nat] at hw
      obtain ⟨bs, hb, hbs⟩ := Option.map_eq_some_iff.mp hw
      rw [blocks_decode_sound hb, List.map_eq_nil_iff.mp hbs]
      rfl
    subst hw0
    rfl
  | cons a t =>
    rw [all2_decode hw (decode_rotRaw hw) fun u v x y hu hv => adjRaw_eq Ew u v hE hu hv]
    simp [cycleOk]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : HamiltonianCycleDirectedInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, E⟩ := i
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have h0 : decodeNat [] = 0 := rfl
  have hEn : FrameCount.countCheck false
      (FrameMap.frameMap arcStep arcFinish (false, false, none) (afterFrame x)) [true, true] =
        decide E.Nodup := by
    rw [frameMap_decode (fun _ _ => scan_arc) hE, Bool.eq_iff_iff, countCheck_encode,
      decide_eq_true_iff]
  have hcn : FrameCount.countCheck false (FrameMap.frameMap natStep natFinish none w)
      [true, true] = decide c.Nodup := by
    rw [frameMap_decode (fun p a hp => ?_) hw, Bool.eq_iff_iff, countCheck_encode,
      decide_eq_true_iff]
    rw [scan_nat, normalizeNat_eq_encode_decode, Option.some.inj hp]
    rfl
  simp only [checkRaw, check, h0, en, hEn, hcn]
  rw [allF_decode hE (fun e d he => by rw [arcOkRaw_eq _ e he, en]), frameCountEq_decode hw,
    allF_decode hw (Q := fun v => decide (v < n))
      (fun v a hv => by simp only [vertexOkRaw, Option.some.inj hv, en]),
    cycleRaw_eq _ w hE hw, en]

private theorem verify_of_decode {x w : List Bool} {i : HamiltonianCycleDirectedInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := HamiltonianCycleDirectedInstance) x = none) (w : List Bool) :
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
  have hArcOk : IsPolyTime fun s => arcOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))
  have hVertex : IsPolyTime fun s => vertexOkRaw (firstFrame s) (afterFrame s) :=
    polyNatLt hA hF
  have hArcIs : IsPolyTime fun s => arcIsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hAdj : IsPolyTime fun s => adjRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAnyF hArcIs (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hN := hX.comp hF
  have hE := hX.comp hA
  have hpos := polyNatLt (polyConst []) hN
  have hArcsNodup : IsPolyTime fun s => FrameCount.countCheck false
      (FrameMap.frameMap arcStep arcFinish (false, false, none) (afterFrame (X s)))
        [true, true] :=
    (polyPair (hE.comp (FrameMap.polyFrameMap _ _ _)) (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)
  have hArcs := polyAllF hArcOk hN hE
  have hCount := polyFrameCountEq hN hW
  have hVertices := polyAllF hVertex hN hW
  have hNodup : IsPolyTime fun s => FrameCount.countCheck false
      (FrameMap.frameMap natStep natFinish none (W s)) [true, true] :=
    (polyPair (hW.comp (FrameMap.polyFrameMap _ _ _)) (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)
  have hRot : IsPolyTime fun s => rotRaw (W s) :=
    polyAppend (hW.comp hA) ((hW.comp hF).comp polyDelimit)
  have hCycle := polyAll2 hAdj hE hW hRot
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hpos hArcsNodup) hArcs) hCount) hVertices) hNodup)
    hCycle

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable HamiltonianCycleDirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **HAMILTONIAN CYCLE (DIRECTED) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hamiltonianCycleDirected_mem_NP :
    hamiltonianCycleDirectedDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleDirectedInstance) x with
  | none =>
    simp [hamiltonianCycleDirectedDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [hamiltonianCycleDirectedDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, c, hc, hlen, hall, hadj⟩
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using length_encode_le hx hlen hall hadj
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hc hlen hall hadj
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected
