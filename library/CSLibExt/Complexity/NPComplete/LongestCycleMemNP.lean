/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LongestCycleDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# LONGEST CYCLE belongs to NP

A certificate for an instance `(n, E, K)` is a list `c` of vertices: the vertices of a cycle, in
order. The check `check i c` asks that

* the instance is well formed: this is the sparse GRAPH COLORING check
  `GraphColoring.Verification.ok n n E E`, which reads the edge list `E` as the color pairs of
  the identity coloring with `n` colors;
* `c` lists vertices below `n`, with no repetition;
* `c` has at least `K` and at least three entries;
* every vertex of `c` is joined by an entry `(u, v)` or `(v, u)` of `E` to the next one, and the
  last one to the first one.

The verifier reads these conditions on the raw input, and asks besides that the certificate is
written canonically: `Cslib.Complexity.FramedCNF.normalizeNat` leaves each of its frames unchanged.
Distinct numbers have distinct canonical frames, so on such a certificate the frame-multiplicity
check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` of the raw frames tests that the
vertices are distinct. Whether a frame `p` is canonical is the multiplicity check of the two frames
of `p` and of its normal form, which passes exactly when they are equal. The other conditions use
the GRAPH COLORING check on the raw instance `(n, E, n)`
(`GraphColoring.Verification.isPolyTime_gcCheck`) and the loops over frames and comparisons of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  long enough cycle, and the vertex list of such a cycle passes.
* `checkRaw_iff`: on a decodable instance and certificate, the raw check passes exactly when the
  certificate is written canonically and passes `check`.
* `exists_verifier`: a polynomial-time test on pairs of bit strings accepts exactly the decodable
  instances with a canonically written certificate that passes `check`.
* The certificate is short: the vertices of a cycle are distinct endpoints of entries of `E`, so
  there are at most `2 |E|` of them, each below `n`; the vertex list has at most
  `4 (|x| + 1)²` bits on an encoding `x` (`length_encode_le`).
* `longestCycle_mem_NP`: LONGEST CYCLE belongs to NP.

The layout of the module (a check on decoded data with its soundness and completeness lemmas, its
raw form read with the loops of `FrameLoop`, the reading of the raw form on decoded data, the
polynomial-time proofs of the raw form and of the verifier, the certificate bound and the proof of
`longestCycle_mem_NP`) follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, whose
`verify`, `verify_of_decode` and `polyVerify` play the role of `exists_verifier`, whose
`pairEqRaw`, `termTakesRaw` and `argsTakeRaw` that of `edgeIsRaw`, `joinedRaw` and the lockstep
check of `checkRaw`, and whose `termTakesRaw_eq` and `argsTakeRaw_eq` that of `joinedRaw_eq` and
`all2_eq`. The multiplicity argument for distinct naturals, the polynomial-time bound of the
multiplicity check, and the equality test of two bit strings by the multiplicity check of their two
frames are adapted from the private `countCheck_frames`, `canon_iff`, `polyCount` and `strip_iff`
of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestCycle

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (normalizeNat)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- A nonempty list in which every vertex `u` and the next one `v`, and the last vertex `u` and the
first one `v`, are joined by an entry `(u, v)` or `(v, u)` of the edge list `E`. -/
private def cycleOk (E : List (ℕ × ℕ)) (c : List ℕ) : Bool :=
  !c.isEmpty && (c.zip (c.rotate 1)).all fun p => E.contains p || E.contains p.swap

/-- The check of a certificate, the vertices `c` of a cycle in order, against a decoded instance. -/
private def check (i : LongestCycleInstance) (c : List ℕ) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 i.2.1 && c.all (fun v => decide (v < i.1)) &&
    decide c.Nodup && decide (i.2.2 ≤ c.length) && decide (3 ≤ c.length) && cycleOk i.2.1 c

/-- The sparse GRAPH COLORING check with `n` colors, whose color pairs are the edges themselves
(the identity coloring), holds exactly for well-formed instances. -/
private theorem ok_self_iff (n K : ℕ) (E : List (ℕ × ℕ)) :
    GraphColoring.Verification.ok n n E E = true ↔ WellFormed (n, E, K) := by
  constructor
  · intro h
    exact (GraphColoring.Verification.sound h).1
  · rintro ⟨hnd, hE⟩
    dsimp only at hnd hE
    have hrecs : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
      simpa using GraphColoring.Verification.recs_map E id
    have hs : ∀ r ∈ GraphColoring.Verification.recs E E,
        GraphColoring.Verification.single n n r = true := by
      rw [hrecs]
      intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      obtain ⟨h₁, h₂, h₃, -⟩ := hE e he
      exact (GraphColoring.Verification.single_iff n n _).2 ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
    have hp : GraphColoring.Verification.allPairs (GraphColoring.Verification.recs E E) = true := by
      rw [GraphColoring.Verification.allPairs_iff, hrecs, List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {e f} he hf hef => ?_) hnd
      rw [GraphColoring.Verification.pairOk_iff]
      refine ⟨fun h => hef (Prod.ext h.1 h.2), fun h => (hE f hf).2.2.2 ?_, id, id, id, id⟩
      have hef' : e = (f.2, f.1) := Prod.ext h.1 h.2
      rw [← hef']
      exact he
    simp only [GraphColoring.Verification.ok, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
      List.all_eq_true]
    refine ⟨⟨?_, hs⟩, hp⟩
    cases n <;> simp

/-- `cycleOk E c` says that `c` is nonempty, that each entry is joined to the next one, and that
the last entry is joined to the first one. -/
private theorem cycleOk_iff (E : List (ℕ × ℕ)) (c : List ℕ) :
    cycleOk E c = true ↔ ∃ h : c ≠ [], (∀ j (hj : j + 1 < c.length),
      (c[j]'(by omega), c[j + 1]'hj) ∈ E ∨ (c[j + 1]'hj, c[j]'(by omega)) ∈ E) ∧
        ((c.getLast h, c.head h) ∈ E ∨ (c.head h, c.getLast h) ∈ E) := by
  cases c with
  | nil => simp [cycleOk]
  | cons a t =>
    have hrot : (a :: t).rotate 1 = t ++ [a] := by simp [List.rotate_cons_succ]
    simp only [cycleOk, hrot, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_eq_true,
      Bool.or_eq_true, List.contains_iff_mem, ne_eq, reduceCtorEq, not_false_eq_true,
      exists_true_left]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj' : j < t.length := by simp at hj; omega
        refine h ((a :: t)[j], (a :: t)[j + 1]) ?_
        rw [List.mem_iff_getElem]
        refine ⟨j, by simp; omega, ?_⟩
        simp [List.getElem_append_left hj']
      · refine h ((a :: t).getLast (by simp), (a :: t).head (by simp)) ?_
        rw [List.mem_iff_getElem]
        refine ⟨t.length, by simp, ?_⟩
        simp [List.getLast_eq_getElem]
    · rintro ⟨h₁, h₂⟩ p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zip, List.length_cons, List.length_append, List.length_nil,
        Nat.zero_add, min_self] at hj
      rw [List.getElem_zip]
      by_cases hjt : j < t.length
      · have := h₁ j (by simp; omega)
        simpa [List.getElem_append_left hjt] using this
      · have hj' : j = t.length := by omega
        subst hj'
        simpa [List.getLast_eq_getElem] using h₂

/-- **Soundness.** A passing certificate gives a well-formed instance whose graph has a simple
cycle with at least `K` and at least three vertices. -/
private theorem check_sound {i : LongestCycleInstance} {c : List ℕ}
    (h : check i c = true) : WellFormed i ∧ LongestCycleFeasible i := by
  obtain ⟨n, E, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hok, hlt⟩, hnd⟩, hK⟩, h3⟩, hcyc⟩ := h
  refine ⟨(ok_self_iff n K E).mp hok, ?_⟩
  obtain ⟨hne, hnext, hlast⟩ := (cycleOk_iff E c).mp hcyc
  let cyc : List (Fin n) := c.pmap Fin.mk hlt
  have hlen : cyc.length = c.length := List.length_pmap
  have hget (j : ℕ) (hj : j < cyc.length) : (cyc[j] : ℕ) = c[j]'(hlen ▸ hj) := by
    simp [cyc, List.getElem_pmap]
  have hval : cyc.map Fin.val = c := by
    apply List.ext_getElem (by simp [hlen])
    intro j h₁ h₂
    simp [hget]
  -- Entries of `c` at different positions are different vertices.
  have hdist (j k : ℕ) (hj : j < c.length) (hk : k < c.length) (hjk : j ≠ k) : c[j] ≠ c[k] :=
    fun he => hjk ((List.Nodup.getElem_inj_iff hnd).mp he)
  refine ⟨cyc, ?_, by simpa [hlen] using hK, by simpa [hlen] using h3, fun j hj => ?_,
    fun h' => ?_⟩
  · rw [← hval] at hnd
    exact hnd.of_map _
  · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, hget, hget]
    refine ⟨fun he => hdist j (j + 1) (by omega) (by omega) (by omega) ?_,
      hnext j (by omega)⟩
    rw [← hget j (by omega), ← hget (j + 1) hj, he]
  · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    have hl : ((cyc.getLast h') : ℕ) = c.getLast hne := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem, hget]
      simp [hlen]
    have hh : ((cyc.head h') : ℕ) = c.head hne := by
      rw [List.head_eq_getElem, List.head_eq_getElem, hget]
    rw [hl, hh]
    refine ⟨fun he => ?_, hlast⟩
    have he' : c.getLast hne = c.head hne := by rw [← hl, ← hh, he]
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at he'
    exact hdist _ 0 (by omega) (by omega) (by omega) he'

/-- **Completeness.** A well-formed instance passes the vertex list of a simple cycle with at least
`K` and at least three vertices. -/
private theorem check_complete {i : LongestCycleInstance} (hw : WellFormed i)
    {cyc : List (Fin i.1)} (hnd : cyc.Nodup) (hK : i.2.2 ≤ cyc.length) (h3 : 3 ≤ cyc.length)
    (hnext : ∀ j (h : j + 1 < cyc.length), (Graph i).Adj (cyc[j]'(by omega)) (cyc[j + 1]'h))
    (hlast : ∀ h : cyc ≠ [], (Graph i).Adj (cyc.getLast h) (cyc.head h)) :
    check i (cyc.map Fin.val) = true := by
  obtain ⟨n, E, K⟩ := i
  have hne : cyc ≠ [] := by
    rintro rfl
    simp at h3
  have hne' : cyc.map Fin.val ≠ [] := by simpa using hne
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map]
  refine ⟨⟨⟨⟨⟨(ok_self_iff n K E).mpr hw, ?_⟩, hnd.map Fin.val_injective⟩, hK⟩, h3⟩, ?_⟩
  · intro v hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    exact u.isLt
  · rw [cycleOk_iff]
    refine ⟨hne', fun j hj => ?_, ?_⟩
    · have hj' : j + 1 < cyc.length := by simpa using hj
      have := ((SimpleGraph.fromRel_adj _ _ _).mp (hnext j hj')).2
      simpa using this
    · have := ((SimpleGraph.fromRel_adj _ _ _).mp (hlast hne)).2
      rw [List.getLast_map, List.head_map]
      exact this

/-! ### Copied helpers -/

-- Close to the private `pairEqRaw` of `ConjunctiveBooleanQueryMemNP.lean`, of
-- `MatchingWithConflictPairsMemNP.lean` and of `MinimumEquivalentDigraphMemNP.lean`, written as
-- one `decide` of the two comparisons.
/-- An edge entry `e` that is the pair `(u, v)`, in this orientation, read on
`delimit (delimit u ++ v) ++ e`. -/
private def edgeIsRaw (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame c) ∧
    decodeNat (afterFrame e) = decodeNat (afterFrame c))

/-! ### The check on raw bit strings -/

/-- Vertices `u` and `v` joined by an entry `(u, v)` or `(v, u)` of the edge list `E`, read on
`delimit E ++ delimit u ++ v`. -/
private def joinedRaw (E u v : List Bool) : Bool :=
  anyF edgeIsRaw (delimit u ++ v) E || anyF edgeIsRaw (delimit v ++ u) E

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF (fun _ p => decide (normalizeNat p = p)) [] w && countCheck false w [true, true] &&
    GraphColoring.Verification.gcCheck
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x))
      (firstFrame (afterFrame x)) &&
    allF (fun N v => decide (decodeNat v < decodeNat N)) (firstFrame x) w &&
    frameLt (afterFrame (afterFrame x)) (delimit [] ++ w) && frameLt [false, true] w &&
    all2 joinedRaw (firstFrame (afterFrame x)) w (afterFrame w ++ delimit (firstFrame w))

/-! ### The raw check reads the decoded instance -/

-- The fact that the private `blocks_of_decode` of `FrameLoop.lean` states for any list codec, here
-- for lists of naturals and from public lemmas.
/-- A raw list of binary naturals that decodes is a sequence of frames. -/
private theorem frames_of_decode {w : List Bool} {c : List ℕ} (hw : bitDecode w = some c) :
    ∃ bs : List (List Bool), w = (bs.map delimit).flatten ∧ c = bs.map decodeNat := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hw
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, rfl⟩

/-- On a raw list of binary naturals that decodes to `c`: its frames are all canonical exactly when
it is the canonical encoding of `c`, and then the multiplicity check of its frames tests that the
naturals are distinct. -/
private theorem canonical_iff {w : List Bool} {c : List ℕ} (hw : bitDecode w = some c) :
    (allF (fun _ p => decide (normalizeNat p = p)) [] w = true ∧
        countCheck false w [true, true] = true) ↔ (w = bitEncode c ∧ c.Nodup) := by
  obtain ⟨bs, rfl, rfl⟩ := frames_of_decode hw
  have hcanon : (∀ p ∈ bs, normalizeNat p = p) ↔
      (bs.map delimit).flatten = bitEncode (bs.map decodeNat) := by
    rw [Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]
    constructor
    · intro h
      congr 1
      exact List.map_congr_left fun p hp => by rw [h p hp]
    · intro h p hp
      have h' := congrArg undelimitBlocks h
      rw [undelimitBlocks_flatten_delimit,
        show (bs.map fun p => delimit (normalizeNat p)) = (bs.map normalizeNat).map delimit by simp,
        undelimitBlocks_flatten_delimit, Option.some.injEq] at h'
      exact List.map_inj_left.mp (h'.symm.trans (List.map_id bs).symm) p hp
  have hcount : countCheck false (bs.map delimit).flatten [true, true] = true ↔ bs.Nodup := by
    rw [countCheck, undelimitBlocks_flatten_delimit, List.nodup_iff_count_le_one]
    simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
      List.length_nil, not_le]
    constructor
    · intro h a
      by_cases ha : a ∈ bs
      · have := h a ha; omega
      · rw [List.count_eq_zero_of_not_mem ha]; omega
    · intro h a _
      have := h a; omega
  simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, decide_eq_true_eq, hcount]
  rw [← hcanon]
  constructor
  · rintro ⟨hc, hnd⟩
    refine ⟨hc, ?_⟩
    have he : (bs.map decodeNat).map encodeNat = bs := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id bs]
      exact List.map_congr_left fun p hp => by
        rw [Function.comp_apply, ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
          hc p hp, id_eq]
    rw [← he] at hnd
    exact List.Nodup.of_map _ hnd
  · rintro ⟨hc, hnd⟩
    exact ⟨hc, List.Nodup.of_map _ hnd⟩

-- In the role of `ConjunctiveBooleanQueryMemNP.termTakesRaw_eq`.
private theorem joinedRaw_eq {Ep : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Ep = some E)
    (u v : List Bool) :
    joinedRaw Ep u v =
      (E.contains (decodeNat u, decodeNat v) || E.contains (decodeNat v, decodeNat u)) := by
  have hside (s t : List Bool) :
      anyF edgeIsRaw (delimit s ++ t) Ep = E.contains (decodeNat s, decodeNat t) := by
    rw [anyF_decode hE (Q := fun e => decide (e = (decodeNat s, decodeNat t)))]
    · rw [Bool.eq_iff_iff]
      simp
    · intro e f he
      obtain ⟨h₁, h₂⟩ := decode_pair_fields he
      change some (decodeNat (firstFrame e)) = some f.1 at h₁
      change some (decodeNat (afterFrame e)) = some f.2 at h₂
      simp only [Option.some.injEq] at h₁ h₂
      simp only [edgeIsRaw, firstFrame_delimit, afterFrame_delimit, h₁, h₂, Prod.ext_iff]
  rw [joinedRaw, hside, hside]

-- In the role of `ConjunctiveBooleanQueryMemNP.argsTakeRaw_eq`.
/-- On a decoded edge list and certificate, the lockstep check of the certificate against its
rotation is `cycleOk`. -/
private theorem all2_eq {Ep w : List Bool} {E : List (ℕ × ℕ)} {c : List ℕ}
    (hE : bitDecode Ep = some E) (hw : bitDecode w = some c) :
    all2 joinedRaw Ep w (afterFrame w ++ delimit (firstFrame w)) = cycleOk E c := by
  obtain ⟨bs, rfl, rfl⟩ := frames_of_decode hw
  cases bs with
  | nil =>
    have h := all2_frames joinedRaw Ep [] [[]]
    simpa [cycleOk] using h
  | cons p bs =>
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit]
    have hr : (bs.map delimit).flatten ++ delimit p = ((bs ++ [p]).map delimit).flatten := by
      simp
    rw [hr, show delimit p ++ (bs.map delimit).flatten = ((p :: bs).map delimit).flatten by simp,
      all2_frames]
    have hrot : (decodeNat p :: bs.map decodeNat).rotate 1 = bs.map decodeNat ++ [decodeNat p] := by
      simp [List.rotate_cons_succ]
    simp only [cycleOk, hrot, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.length_cons,
      List.length_append, List.length_nil, Nat.zero_add, decide_true]
    rw [← List.map_cons, ← List.map_singleton (f := decodeNat), ← List.map_append, List.zip_map,
      List.all_map]
    congr 1
    funext q
    obtain ⟨q₁, q₂⟩ := q
    simp [joinedRaw_eq hE]

/-- On a decodable instance and certificate, the raw check passes exactly when the certificate is
the canonical encoding of its decoded vertex list and that list passes `check`. -/
private theorem checkRaw_iff {x w : List Bool} {i : LongestCycleInstance} {c : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = true ↔ w = bitEncode c ∧ check i c = true := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  change some (decodeNat (firstFrame x)) = some n at hN
  change some (decodeNat (afterFrame (afterFrame x))) = some K at hK
  simp only [Option.some.injEq] at hN hK
  have hcol : bitDecode (α := LongestCycleInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
        some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hE]
    change ((some (decodeNat (firstFrame x))).bind fun a =>
      (some (E, decodeNat (firstFrame x))).map fun b => (a, b)) = _
    simp [hN]
  have hgc : GraphColoring.Verification.gcCheck
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x))
      (firstFrame (afterFrame x)) = GraphColoring.Verification.ok n n E E := by
    simp [GraphColoring.Verification.gcCheck, hcol, hE]
  have hbelow : allF (fun N v => decide (decodeNat v < decodeNat N)) (firstFrame x) w =
      c.all fun v => decide (v < n) := by
    rw [allF_decode hw (Q := fun v => decide (v < n))]
    intro b a hb
    change some (decodeNat b) = some a at hb
    simp only [Option.some.injEq] at hb
    simp [hb, hN]
  have hdel : bitDecode (α := List ℕ) (delimit [] ++ w) = some (0 :: c) := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hw]
    rfl
  have h2 : decodeNat [false, true] = 2 := rfl
  have h3 : 2 < c.length ↔ 3 ≤ c.length := Iff.rfl
  simp only [checkRaw, check, hgc, hbelow, frameLt_decode hdel, frameLt_decode hw, all2_eq hE hw,
    hK, h2, Bool.and_eq_true]
  rw [canonical_iff hw]
  simp only [decide_eq_true_eq, List.length_cons, Nat.lt_add_one_iff, h3]
  tauto

/-! ### The verifier is polynomial-time -/

-- Adapted from `ConjunctiveBooleanQueryMemNP.polyCheckRaw`. `hcount` and `hcanon` use the
-- multiplicity check as the private `polyCount` and `strip_iff` of `KAnonymityMemNP.lean` do.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  -- Each of the two frames of `delimit a ++ delimit b` occurs twice exactly when `a = b`.
  have hpair (a b : List Bool) :
      countCheck true (delimit a ++ delimit b) [true, true] = decide (a = b) := by
    rw [show delimit a ++ delimit b = ([a, b].map delimit).flatten by simp, countCheck,
      undelimitBlocks_flatten_delimit]
    by_cases h : a = b
    · subst h
      simp
    · simp [h, Ne.symm h, List.count_cons]
  have hcanon : IsPolyTime fun s =>
      (fun (_ p : List Bool) => decide (normalizeNat p = p)) (firstFrame s) (afterFrame s) := by
    have h := (polyPair (polyAppend (hA.comp polyDelimit)
      ((hA.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
        polyDelimit)) (polyConst [true, true])).comp (isPolyTime_countCheck true)
    convert h using 2 with s
    simp only [Function.comp_apply, hpair, eq_comm]
  have hcount : IsPolyTime fun s => countCheck false (W s) [true, true] :=
    (polyPair hW (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have hgc : IsPolyTime fun s => GraphColoring.Verification.gcCheck
      (delimit (firstFrame (X s)) ++ (delimit (firstFrame (afterFrame (X s))) ++ firstFrame (X s)))
      (firstFrame (afterFrame (X s))) :=
    (polyPair (polyPack hN (polyPack hE hN)) hE).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hBelow : IsPolyTime fun s =>
      (fun N v : List Bool => decide (decodeNat v < decodeNat N)) (firstFrame s) (afterFrame s) :=
    polyNatLt hA hF
  have hKle := polyFrameLt hK (polyPack (polyConst []) hW)
  have h3 := polyFrameLt (polyConst [false, true]) hW
  have hIs : IsPolyTime fun s => edgeIsRaw (firstFrame s) (afterFrame s) := by
    have h := combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
      (polyNatEq (hA.comp hA) (hF.comp hA))
    convert h using 2 with s
    simp only [edgeIsRaw, Function.comp_apply, Bool.decide_and]
  have hJoined : IsPolyTime fun s => joinedRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyAnyF hIs (polyPack (hA.comp hF) (hA.comp hA)) hF)
      (polyAnyF hIs (polyPack (hA.comp hA) (hA.comp hF)) hF)
  have hRot : IsPolyTime fun s => afterFrame (W s) ++ delimit (firstFrame (W s)) :=
    polyAppend (hW.comp hA) ((hW.comp hF).comp polyDelimit)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF hcanon (polyConst []) hW) hcount) hgc) (polyAllF hBelow hN hW))
    hKle) h3) (polyAll2 hJoined hE hW hRot)

/-- **The verifier.** A polynomial-time test on pairs of bit strings that accepts `(x, w)` exactly
when `x` decodes to an instance `i` and `w` is the canonical encoding of a vertex list `c` that
passes `check i c`. -/
private theorem exists_verifier : ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) = true ↔ ∃ i c, bitDecode (α := LongestCycleInstance) x = some i ∧
      w = bitEncode c ∧ check i c = true := by
  refine ⟨fun q => (bitDecode (α := LongestCycleInstance) q.1).isSome && checkRaw q.1 q.2, ?_,
    fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hX := polyFirstFrame.comp hu
    have hinst : PolyDecodable LongestCycleInstance :=
      polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        polyDecodable_nat)
    refine polyFromRaw (combine Bool.and (hinst _ hX) (polyCheckRaw hX (polyAfterFrame.comp hu)))
      fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · simp only [Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨i, hx⟩, h⟩
      -- The canonicity test reads every frame, so the certificate decodes.
      obtain ⟨c, hw⟩ : ∃ c : List ℕ, bitDecode w = some c := by
        have h₁ := h
        simp only [checkRaw, Bool.and_eq_true] at h₁
        have h₀ := h₁.1.1.1.1.1.1
        rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat]
        unfold allF at h₀
        cases hb : undelimitBlocks w with
        | none => simp [hb] at h₀
        | some bs => exact ⟨_, rfl⟩
      exact ⟨i, c, hx, (checkRaw_iff hx hw).mp h⟩
    · rintro ⟨i, c, hx, rfl, hc⟩
      exact ⟨⟨i, hx⟩, (checkRaw_iff hx (bitDecode_bitEncode c)).mpr ⟨rfl, hc⟩⟩

/-! ### The certificate is short -/

/-- Every vertex of a list that passes `cycleOk E` is an endpoint of an entry of `E`. -/
private theorem mem_ends_of_cycleOk {E : List (ℕ × ℕ)} {c : List ℕ} (h : cycleOk E c = true)
    {v : ℕ} (hv : v ∈ c) : v ∈ E.flatMap fun e => [e.1, e.2] := by
  cases c with
  | nil => simp at hv
  | cons a t =>
    have hrot : (a :: t).rotate 1 = t ++ [a] := by simp [List.rotate_cons_succ]
    simp only [cycleOk, hrot, List.isEmpty_cons, Bool.not_false, Bool.true_and,
      List.all_eq_true] at h
    have hfst : ((a :: t).zip (t ++ [a])).map Prod.fst = a :: t :=
      List.map_fst_zip (by simp)
    rw [← hfst] at hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    have hj := h p hp
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hj
    rcases hj with he | he
    · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
    · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩

/-- **The certificate is short.** A certificate that passes the check is at most `4 (|x| + 1)²`
bits long on an encoding `x` of the instance. -/
private theorem length_encode_le {x : List Bool} {i : LongestCycleInstance}
    (hx : bitDecode x = some i) {c : List ℕ} (hc : check i c = true) :
    (bitEncode c).length ≤ 4 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨-, hlt⟩, hnd⟩, -⟩, -⟩, hcyc⟩ := hc
  obtain ⟨Np, r, rfl, hNp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  change some (decodeNat Np) = some n at hNp
  simp only [Option.some.injEq] at hNp
  have hE : E.length ≤ (delimit Np ++ r).length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hends : c.length ≤ 2 * E.length := by
    have hsub := (hnd.subperm fun v hv => mem_ends_of_cycleOk hcyc hv).length_le
    simpa [List.length_flatMap, Nat.mul_comm] using hsub
  -- The size bound of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
  have hsize : ∀ v ∈ c, v.size ≤ (delimit Np ++ r).length + 1 := by
    intro v hv
    have h₁ : v.size ≤ n.size := Nat.size_le_size (hlt v hv).le
    have h₂ := Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, hNp] at h₂
    simp only [List.length_append, length_delimit]
    omega
  have hb := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le c _ hsize
  set X := (delimit Np ++ r).length
  have h₁ : c.length * (2 * (X + 1) + 1) ≤ (2 * X) * (2 * (X + 1) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

-- The argument follows `ConjunctiveBooleanQueryMemNP.conjunctiveBooleanQuery_mem_NP`.
/-- **LONGEST CYCLE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem longestCycle_mem_NP :
    longestCycleDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨R, hR, hRx⟩ := exists_verifier
  refine ⟨Polynomial.C 4 * (Polynomial.X + 1) ^ 2, R, hR, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  constructor
  · intro hx
    cases hd : bitDecode (α := LongestCycleInstance) x with
    | none => simp [longestCycleDec, hd] at hx
    | some i =>
      simp only [longestCycleDec, hd, decide_eq_true_eq] at hx
      obtain ⟨hw, cyc, hnd, hK, h3, hnext, hlast⟩ := hx
      have hc := check_complete hw hnd hK h3 hnext hlast
      exact ⟨bitEncode (cyc.map Fin.val), by exact_mod_cast length_encode_le hd hc,
        (hRx x _).mpr ⟨i, _, hd, rfl, hc⟩⟩
  · rintro ⟨w, -, hv⟩
    obtain ⟨i, c, hd, -, hc⟩ := (hRx x w).mp hv
    simpa [longestCycleDec, hd] using check_sound hc

end MetaMathlibExt.Complexity.NPComplete.LongestCycle
