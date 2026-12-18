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

The verifier reads these conditions on the raw input: the GRAPH COLORING check on the raw
instance `(n, E, n)` (`GraphColoring.Verification.isPolyTime_gcCheck`), the loops over frames and
comparisons of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, and the frame-multiplicity check
`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the certificate's entries
normalized by a finite-state scan mapped over its frames
(`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`).

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  long enough cycle, and the vertex list of such a cycle passes.
* The certificate is short: the vertices of a cycle are distinct endpoints of entries of `E`, so
  there are at most `2 |E|` of them, each below `n`; the vertex list has at most
  `4 (|x| + 1)²` bits on an encoding `x` (`length_encode_le`).
* `longestCycle_mem_NP`: LONGEST CYCLE belongs to NP.

The layout of the module (a check on decoded data with its soundness and completeness lemmas, its
raw form read with the loops of `FrameLoop`, `verify`, `checkRaw_eq`, `verify_of_decode`,
`polyCheckRaw`, `polyVerify`, the certificate bound and the proof of `longestCycle_mem_NP`) is
adapted from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. From the same module,
the raw tests `belowRaw`, `edgeMatchRaw` and `joinedRaw` are adapted from the comparison in
`tupleOkRaw`, from `pairEqRaw` and from `termTakesRaw`, `joinedRaw_eq` from `termTakesRaw_eq`, and
the lockstep check `all2 joinedRaw` of `checkRaw`, read by `all2_eq`, from `argsTakeRaw` and
`argsTakeRaw_eq`. The normalizing scan mapped over frames, the multiplicity argument for distinct
naturals and the polynomial-time bound of the multiplicity check are adapted from the private
`natStep`, `natFinish`, `scan_nat_aux`, `scan_nat`, `canonRows`, `countCheck_frames`, `canon_iff`
and `polyCount` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestCycle

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the vertices of a cycle, in order. -/
private abbrev Certificate := List ℕ

/-- Every vertex `u` of a nonempty list and the next one `v`, and the last vertex `u` and the first
one `v`, are joined by an entry `(u, v)` or `(v, u)` of the edge list `E`. -/
private def cycleOk (E : List (ℕ × ℕ)) : Certificate → Bool
  | [] => false
  | a :: t => ((a :: t).zip (t ++ [a])).all fun p => E.contains p || E.contains p.swap

/-- The check of a certificate against a decoded instance. -/
private def check (i : LongestCycleInstance) (c : Certificate) : Bool :=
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
    simp only [cycleOk, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, ne_eq,
      reduceCtorEq, not_false_eq_true, exists_true_left]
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
private theorem check_sound {i : LongestCycleInstance} {c : Certificate}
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

/-! ### The check on raw bit strings -/

-- `Cslib.Complexity.FramedCNF.normalizeNat` as a finite-state scan, so that `frameMap` can apply
-- it to every frame: copy each bit, and add a final `true` after a final `false`. `normStep`,
-- `normFinish`, `scan_norm_aux` and `scan_norm` are copies of the private `natStep`, `natFinish`,
-- `scan_nat_aux` and `scan_nat` of `KAnonymityMemNP.lean`.
private def normStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def normFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_norm_aux (p : List Bool) (q : Option Bool) :
    scan normStep normFinish q p = p ++ normFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, normStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_norm (p : List Bool) :
    scan normStep normFinish none p = Cslib.Complexity.FramedCNF.normalizeNat p := by
  rw [scan_norm_aux, Cslib.Complexity.FramedCNF.normalizeNat]
  cases h : p.getLast? with
  | none => simp [normFinish]
  | some b => cases b <;> simp [normFinish]

-- Adapted from the private `canonRows` of `KAnonymityMemNP.lean`, on one level of frames.
/-- The frames of a raw list with their binary naturals normalized. -/
private def normFrames : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap normStep normFinish none

/-- The raw GRAPH COLORING instance `(n, E, n)` of a raw instance `(n, E, K)`. -/
private def colorInstance (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

-- `belowRaw`, `edgeMatchRaw` and `joinedRaw` are adapted from the comparison in `tupleOkRaw`, from
-- `pairEqRaw` and from `termTakesRaw` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- A vertex `v` below `n`, read on `delimit N ++ v`. -/
private def belowRaw (N v : List Bool) : Bool := decide (decodeNat v < decodeNat N)

/-- An edge entry `e` equal to `(u, v)` or `(v, u)`, read on `delimit (delimit u ++ v) ++ e`. -/
private def edgeMatchRaw (c e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

/-- Vertices `u` and `v` joined by an entry of the edge list `E`, read on
`delimit E ++ delimit u ++ v`. -/
private def joinedRaw (E u v : List Bool) : Bool := anyF edgeMatchRaw (delimit u ++ v) E

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (colorInstance x) (firstFrame (afterFrame x)) &&
    allF belowRaw (firstFrame x) w &&
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (normFrames w)
      [true, true] &&
    frameLt (afterFrame (afterFrame x)) (delimit [] ++ w) && frameLt [false, true] w &&
    all2 joinedRaw (firstFrame (afterFrame x)) w (afterFrame w ++ delimit (firstFrame w))

-- Copy of `ConjunctiveBooleanQueryMemNP.verify`, docstring included, for this instance type.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := LongestCycleInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- The fact that the private `blocks_of_decode` of `FrameLoop.lean` states for any list codec, here
-- for lists of naturals and from public lemmas.
/-- A raw list of binary naturals that decodes is a sequence of frames. -/
private theorem frames_of_decode {w : List Bool} {c : List ℕ} (hw : bitDecode w = some c) :
    ∃ bs : List (List Bool), w = (bs.map delimit).flatten ∧ c = bs.map decodeNat := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hw
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, rfl⟩

-- Kept private: it is specific to lists of naturals. Its multiplicity argument is adapted from the
-- private `countCheck_frames` and `canon_iff` of `KAnonymityMemNP.lean`.
/-- On the frames of a decoded list of naturals, the multiplicity check of the normalized frames
tests that the naturals are distinct. -/
private theorem countCheck_normFrames {w : List Bool} {c : List ℕ} (hw : bitDecode w = some c) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (normFrames w) [true, true] =
      decide c.Nodup := by
  obtain ⟨bs, rfl, rfl⟩ := frames_of_decode hw
  have he : normFrames (bs.map delimit).flatten =
      (((bs.map decodeNat).map bitEncode).map delimit).flatten := by
    rw [normFrames, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
    simp only [scan_norm]
    exact (Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks bs).symm
  have hinj : Function.Injective (bitEncode : ℕ → List Bool) :=
    Computability.Encoding.encode_injective _
  rw [he, Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck,
    undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ (bs.map decodeNat).map bitEncode
    · have := h a ha; omega
    · rw [List.count_eq_zero_of_not_mem ha]; omega
  · intro h a _
    have := h a; omega

-- Adapted from `ConjunctiveBooleanQueryMemNP.termTakesRaw_eq`.
private theorem joinedRaw_eq {Ep : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Ep = some E)
    (u v : List Bool) :
    joinedRaw Ep u v =
      (E.contains (decodeNat u, decodeNat v) || E.contains (decodeNat v, decodeNat u)) := by
  rw [joinedRaw, anyF_decode hE (Q := fun e =>
    (decide (e.1 = decodeNat u) && decide (e.2 = decodeNat v)) ||
      (decide (e.1 = decodeNat v) && decide (e.2 = decodeNat u)))]
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.contains_iff_mem]
    constructor
    · rintro ⟨⟨e₁, e₂⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl he
      · exact Or.inr he
    · rintro (h | h)
      · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  · intro e f he
    obtain ⟨h₁, h₂⟩ := decode_pair_fields he
    change some (decodeNat (firstFrame e)) = some f.1 at h₁
    change some (decodeNat (afterFrame e)) = some f.2 at h₂
    simp only [Option.some.injEq] at h₁ h₂
    simp only [edgeMatchRaw, firstFrame_delimit, afterFrame_delimit, h₁, h₂]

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
    simp only [cycleOk, List.length_cons, List.length_append, List.length_nil, Nat.zero_add,
      decide_true, Bool.true_and]
    rw [← List.map_cons, ← List.map_singleton (f := decodeNat), ← List.map_append, List.zip_map,
      List.all_map]
    congr 1
    funext q
    obtain ⟨q₁, q₂⟩ := q
    simp [joinedRaw_eq hE]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : LongestCycleInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  change some (decodeNat (firstFrame x)) = some n at hN
  change some (decodeNat (afterFrame (afterFrame x))) = some K at hK
  simp only [Option.some.injEq] at hN hK
  have hcol : bitDecode (α := LongestCycleInstance) (colorInstance x) = some (n, E, n) := by
    simp only [colorInstance, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hE]
    change ((some (decodeNat (firstFrame x))).bind fun a =>
      (some (E, decodeNat (firstFrame x))).map fun b => (a, b)) = _
    simp [hN]
  have hgc : GraphColoring.Verification.gcCheck (colorInstance x) (firstFrame (afterFrame x)) =
      GraphColoring.Verification.ok n n E E := by
    simp [GraphColoring.Verification.gcCheck, hcol, hE]
  have hdel : bitDecode (α := List ℕ) (delimit [] ++ w) = some (0 :: c) := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hw]
    rfl
  simp only [checkRaw, check, hgc, countCheck_normFrames hw, frameLt_decode hdel,
    frameLt_decode hw, all2_eq hE hw, hK]
  rw [allF_decode hw (Q := fun v => decide (v < n))]
  · have h2 : decodeNat [false, true] = 2 := rfl
    have h3 : 2 < c.length ↔ 3 ≤ c.length := Iff.rfl
    simp only [List.length_cons, h2, Nat.lt_add_one_iff, h3]
  · intro b a hb
    change some (decodeNat b) = some a at hb
    simp only [Option.some.injEq] at hb
    simp [belowRaw, hb, hN]

private theorem verify_of_decode {x w : List Bool} {i : LongestCycleInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

-- Adapted from `ConjunctiveBooleanQueryMemNP.polyCheckRaw`, whose `hPair` and `hTakes` give
-- `hMatch` and `hJoined`. `hcount` is the private `polyCount` of `KAnonymityMemNP.lean` with its
-- arguments filled in, and `hgc` composes `isPolyTime_gcCheck` in the same way.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hgc : IsPolyTime fun s => GraphColoring.Verification.gcCheck (colorInstance (X s))
      (firstFrame (afterFrame (X s))) :=
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (polyPack hN (polyPack hE hN))
      hE).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hBelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) := polyNatLt hA hF
  have hcount : IsPolyTime fun s => Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck
      false (normFrames (W s)) [true, true] :=
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
      (hW.comp (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap normStep normFinish
        none))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  have hKle := polyFrameLt hK
    (polyPack (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hW)
  have h3 := polyFrameLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
    [false, true]) hW
  have hMatch : IsPolyTime fun s => edgeMatchRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hJoined : IsPolyTime fun s => joinedRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAnyF hMatch (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hRot : IsPolyTime fun s => afterFrame (W s) ++ delimit (firstFrame (W s)) :=
    polyAppend (hW.comp hA) ((hW.comp hF).comp polyDelimit)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hgc (polyAllF hBelow hN hW)) hcount) hKle) h3)
    (polyAll2 hJoined hE hW hRot)

-- Adapted from `ConjunctiveBooleanQueryMemNP.polyVerify`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable LongestCycleInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

/-- Every vertex of a list that passes `cycleOk E` is an endpoint of an entry of `E`. -/
private theorem mem_ends_of_cycleOk {E : List (ℕ × ℕ)} {c : List ℕ} (h : cycleOk E c = true)
    {v : ℕ} (hv : v ∈ c) : v ∈ E.flatMap fun e => [e.1, e.2] := by
  cases c with
  | nil => simp at hv
  | cons a t =>
    simp only [cycleOk, List.all_eq_true] at h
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
    (hx : bitDecode x = some i) {c : Certificate} (hc : check i c = true) :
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

-- The proof is adapted from `ConjunctiveBooleanQueryMemNP.conjunctiveBooleanQuery_mem_NP`.
/-- **LONGEST CYCLE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem longestCycle_mem_NP :
    longestCycleDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 4 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases hx : bitDecode (α := LongestCycleInstance) x with
  | none => simp [longestCycleDec, hx, verify]
  | some i =>
    simp only [longestCycleDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, cyc, hnd, hK, h3, hnext, hlast⟩
      have hc := check_complete hw hnd hK h3 hnext hlast
      refine ⟨bitEncode (cyc.map Fin.val), ?_, ?_⟩
      · exact_mod_cast length_encode_le hx hc
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.LongestCycle
