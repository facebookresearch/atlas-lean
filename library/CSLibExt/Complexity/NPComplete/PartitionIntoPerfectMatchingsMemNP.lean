/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PARTITION INTO PERFECT MATCHINGS belongs to NP

An instance `(n, E, K)` has the vertices `0, …, n - 1`. A certificate is a triple `(V, B, P)` of
lists of naturals: `V` lists the vertices `0, 1, …, n - 1` in order, and for each vertex `v` the
entry `B[v]` is the index of its block and `P[v]` its partner, the one neighbour of `v` in that
block. The check `check` asks that the edge list is well formed, that `0 < K ≤ n`, that `V` has
`n` entries, each below the next and the last below `n` (so `V[v] = v`), that each vertex `v` has
`B[v] < K`, is joined by an edge to `P[v]` and has `B[P[v]] = B[v]`, and that each edge `{a, b}`
with `B[a] = B[b]` has `P[a] = b` and `P[b] = a`. An entry past the end of `B` or `P` reads as `0`.

Every vertex of a yes-instance has a neighbour, so `n ≤ 2 |E|`: the certificate stays short
although `n` is written in binary.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  partition into at most `K` blocks, each inducing a perfect matching, and a well-formed instance
  with such a partition passes the certificate of the partition and of the partner of each vertex
  in its block, which has at most `40 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`); `checkRaw_eq` relates it to
  `check`. The edge list is checked by the GRAPH COLORING check
  `GraphColoring.Verification.ok`, coloring each vertex by its own number, which is
  `GraphColoring.Verification.gcCheck` on the raw input.
* `partitionIntoPerfectMatchings_mem_NP`: PARTITION INTO PERFECT MATCHINGS belongs to NP.

The proof follows that of `conjunctiveBooleanQuery_mem_NP` in `ConjunctiveBooleanQueryMemNP.lean`
(a check on decoded data, its raw form, soundness, completeness and a certificate bound); the main
proof writes out that module's private verifier and its polynomial-time proof `polyVerify`.
`MaximumLeafSpanningTreeMemNP.lean` also runs the GRAPH COLORING check on `(n, E, n)` and checks a
list of vertices against itself shifted by one frame.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification (ok gcCheck)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding (blocks_decode_sound bounded_nat_list_encode_length_le
  decode_list_nat decoded_middle_list_length_le decoded_pair_parts)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyBlocks polyDelimit polyPair
  unframeBits unframeBits_encode)

/-! ### The check on decoded instances -/

/-- The check of a certificate `(V, B, P)` against a decoded instance `(n, E, K)`, reading an
entry past the end of `B` or `P` as `0`: the GRAPH COLORING check passes on `E` with `n` vertices,
`n` colors and the color list `E`; `0 < K`; `K ≤ n`; `V` has `n` entries, as many as `V` without
its first entry and with `n` appended, and each entry of `V` is below the entry at the same
position of that list; each `v` in `V` has `B[v] < K`, an edge `(v, P[v])` or `(P[v], v)` in `E`
and `B[P[v]] = B[v]`; and each edge `(a, b)` in `E` has `B[a] ≠ B[b]`, or `P[a] = b` and
`P[b] = a`. -/
private def check : PartitionIntoPerfectMatchingsInstance → List ℕ × List ℕ × List ℕ → Bool
  | (n, E, K), (V, B, P) =>
    ok n n E E && decide (0 < K) && !decide (n < K) && decide (V.length = n) &&
      (decide (V.length = (V.tail ++ [n]).length) &&
        (V.zip (V.tail ++ [n])).all fun p => decide (p.1 < p.2)) &&
      V.all (fun v => decide (B.getD v 0 < K) &&
        E.any (fun e => decide (e.1 = v) && decide (e.2 = P.getD v 0) ||
          decide (e.1 = P.getD v 0) && decide (e.2 = v)) &&
        decide (B.getD (P.getD v 0) 0 = B.getD v 0)) &&
      E.all fun e => !decide (B.getD e.1 0 = B.getD e.2 0) ||
        decide (P.getD e.1 0 = e.2) && decide (P.getD e.2 0 = e.1)

/-- `n` entries, each below the next and the last below `n`, are `0, 1, …, n - 1`. -/
private theorem eq_range_of_zip {V : List ℕ} {n : ℕ} (hl : V.length = n)
    (h : ∀ p ∈ V.zip (V.tail ++ [n]), p.1 < p.2) : V = List.range n := by
  subst hl
  have hat : ∀ i (hi : i < V.length), V[i] < (V.tail ++ [V.length])[i]'(by simp; omega) := by
    intro i hi
    have := h _ (List.getElem_mem (by simp; omega : i < (V.zip (V.tail ++ [V.length])).length))
    rwa [List.getElem_zip] at this
  have hs : ∀ i (hi : i + 1 < V.length), V[i] < V[i + 1] := by
    intro i hi
    have := hat i (by omega)
    rwa [List.getElem_append_left (by simp; omega), List.getElem_tail] at this
  have hlast : ∀ i (hi : i < V.length), i + 1 = V.length → V[i] < V.length := by
    intro i hi he
    have := hat i hi
    rwa [List.getElem_append_right (by simp; omega), List.getElem_singleton] at this
  have hlo : ∀ i (hi : i < V.length), i ≤ V[i] := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := hs i hi
      omega
  have hhi : ∀ d i (hi : i < V.length), i + d + 1 = V.length → V[i] ≤ i := by
    intro d
    induction d with
    | zero =>
      intro i hi he
      have := hlast i hi he
      omega
    | succ d ih =>
      intro i hi he
      have := ih (i + 1) (by omega) (by omega)
      have := hs i (by omega)
      omega
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have := hlo i h₁
  have := hhi (V.length - i - 1) i h₁ (by omega)
  simp only [List.getElem_range]
  omega

/-- The vertex list `0, 1, …, n - 1` passes the increasing check. -/
private theorem range_zip (n : ℕ) :
    ∀ p ∈ (List.range n).zip ((List.range n).tail ++ [n]), p.1 < p.2 := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  simp only [List.length_zip, List.length_append, List.length_tail, List.length_range,
    List.length_singleton] at hi
  rw [List.getElem_zip]
  dsimp only
  rw [List.getElem_range]
  by_cases h : i + 1 < n
  · rw [List.getElem_append_left (by simp; omega), List.getElem_tail, List.getElem_range]
    omega
  · rw [List.getElem_append_right (by simp; omega), List.getElem_singleton]
    omega

/-- A well-formed edge list passes the GRAPH COLORING check with each vertex colored by its own
number. -/
private theorem ok_self {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    ok n n E E = true := by
  have hr : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map E id
  simp only [ok, hr, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_map]
  refine ⟨⟨by tauto, ?_⟩, ?_⟩
  · rintro r ⟨e, he, rfl⟩
    obtain ⟨h₁, h₂, h₃, -⟩ := hE.2 e he
    exact (GraphColoring.Verification.single_iff _ _ _).2 ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
  · -- Adapted from the end of the proof of `GraphColoring.Verification.complete`.
    rw [GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine hE.1.imp_of_mem fun {e f} he hf hne => ?_
    rw [GraphColoring.Verification.pairOk_iff]
    dsimp only
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hE.2 e he).2.2.2 ?_, id, id, id, id⟩
    rwa [show (e.2, e.1) = f from Prod.ext h.2 h.1]

/-- **Soundness.** A passing certificate gives a well-formed instance whose vertices split into at
most `K` blocks, each inducing a perfect matching. -/
private theorem check_sound {i : PartitionIntoPerfectMatchingsInstance}
    {c : List ℕ × List ℕ × List ℕ} (h : check i c = true) :
    WellFormed i ∧ PartitionIntoPerfectMatchingsFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨V, B, P⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, Bool.or_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨⟨hok, hK⟩, hKn⟩, hVl⟩, -, hinc⟩, hV⟩, hE⟩ := h
  have hwf := (GraphColoring.Verification.sound hok).1
  obtain rfl := eq_range_of_zip hVl hinc
  refine ⟨⟨hwf, hK, hKn⟩, K, le_rfl,
    fun v => ⟨B.getD v 0, (hV v (List.mem_range.2 v.isLt)).1.1⟩, fun j u hu => ?_⟩
  simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hu
  obtain ⟨⟨-, e, he, hpe⟩, hBP⟩ := hV u (List.mem_range.2 u.isLt)
  have hp : P.getD u 0 < n := by
    obtain ⟨h₁, h₂, -⟩ := hwf.2 e he
    rcases hpe with ⟨-, hq⟩ | ⟨hq, -⟩
    · exact hq ▸ h₂
    · exact hq ▸ h₁
  refine ⟨⟨P.getD u 0, hp⟩, ?_, fun y hy => ?_⟩
  · beta_reduce
    rw [SimpleGraph.Subgraph.induce_adj]
    refine ⟨hu, ?_, SimpleGraph.Subgraph.top_adj.2 ((SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, ?_⟩)⟩
    · rw [Set.mem_ofPred_eq, ← hu]
      exact Fin.ext hBP
    · intro hup
      have he' := (hwf.2 e he).2.2.1
      rcases hpe with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact he' (h₁.trans ((congrArg Fin.val hup).trans h₂.symm))
      · exact he' (h₁.trans ((congrArg Fin.val hup).symm.trans h₂.symm))
    · rcases hpe with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · left
        convert he using 1
        exact Prod.ext h₁.symm h₂.symm
      · right
        convert he using 1
        exact Prod.ext h₁.symm h₂.symm
  · beta_reduce at hy
    rw [SimpleGraph.Subgraph.induce_adj] at hy
    obtain ⟨-, hyj, hadj⟩ := hy
    obtain ⟨-, hy⟩ := (SimpleGraph.fromRel_adj _ _ _).1 (SimpleGraph.Subgraph.top_adj.1 hadj)
    have hb : B.getD u 0 = B.getD y 0 := congrArg Fin.val (hu.trans hyj.symm)
    rcases hy with hy | hy
    · rcases hE _ hy with h | h
      · exact absurd hb h
      · exact Fin.ext h.1.symm
    · rcases hE _ hy with h | h
      · exact absurd hb.symm h
      · exact Fin.ext h.2.symm

/-- The certificate made of the vertex list `0, 1, …, n - 1`, the block index `c v` of each vertex
`v` and its partner `p v`. -/
private def certificateOf {n k : ℕ} (c : Fin n → Fin k) (p : Fin n → Fin n) :
    List ℕ × List ℕ × List ℕ :=
  (List.range n, List.ofFn fun v => (c v : ℕ), List.ofFn fun v => (p v : ℕ))

/-- **Completeness.** A well-formed instance with a partition `c` into at most `K` blocks in which
each vertex `v` has the partner `p v` as its only neighbour in its block passes the certificate of
`c` and `p`. -/
private theorem check_complete {i : PartitionIntoPerfectMatchingsInstance} (hw : WellFormed i)
    {k : ℕ} (hk : k ≤ i.2.2) (c : Fin i.1 → Fin k) (p : Fin i.1 → Fin i.1)
    (hp : ∀ v, c (p v) = c v ∧ (Graph i).Adj v (p v))
    (hu : ∀ v y, c y = c v → (Graph i).Adj v y → y = p v) :
    check i (certificateOf c p) = true := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hwE, hK, hKn⟩ := hw
  dsimp only at c p hp hu hk hK hKn ⊢
  have hB : ∀ v : Fin n, (List.ofFn fun v => (c v : ℕ)).getD v 0 = c v := by
    intro v
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hP : ∀ v : Fin n, (List.ofFn fun v => (p v : ℕ)).getD v 0 = p v := by
    intro v
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hadj : ∀ u v : Fin n, (Graph (n, E, K)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  rw [show certificateOf c p = (List.range n, List.ofFn fun v => (c v : ℕ),
    List.ofFn fun v => (p v : ℕ)) from rfl]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨⟨ok_self hwE, hK⟩, hKn⟩, by simp⟩, ⟨by simp; omega, range_zip n⟩⟩, ?_⟩, ?_⟩
  · intro v hv
    have hv' : v < n := List.mem_range.1 hv
    obtain ⟨hpc, hpa⟩ := hp ⟨v, hv'⟩
    rw [hadj] at hpa
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hB ⟨v, hv'⟩]
      omega
    · rcases hpa.2 with h | h
      · exact ⟨_, h, Or.inl ⟨rfl, (hP ⟨v, hv'⟩).symm⟩⟩
      · exact ⟨_, h, Or.inr ⟨(hP ⟨v, hv'⟩).symm, rfl⟩⟩
    · rw [hP ⟨v, hv'⟩, hB, hB ⟨v, hv'⟩, hpc]
  · intro e he
    obtain ⟨h₁, h₂, h₃, -⟩ := hwE.2 e he
    by_cases hc : c ⟨e.1, h₁⟩ = c ⟨e.2, h₂⟩
    · right
      have ha : (Graph (n, E, K)).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ :=
        (hadj _ _).2 ⟨fun h => h₃ (congrArg Fin.val h), Or.inl he⟩
      rw [hP ⟨e.1, h₁⟩, hP ⟨e.2, h₂⟩, ← hu _ _ hc.symm ha, ← hu _ _ hc ha.symm]
      exact ⟨rfl, rfl⟩
    · left
      rw [hB ⟨e.1, h₁⟩, hB ⟨e.2, h₂⟩]
      exact fun h => hc (Fin.ext h)

/-! ### The check on raw bit strings -/

/-- The frame at a binary index of a raw list of naturals has the entry at that index as its
value, and `0` past the end. -/
private theorem decodeNat_frameAt {r : List Bool} {l : List ℕ} (h : bitDecode r = some l)
    (j : List Bool) : decodeNat (frameAt j r) = l.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [frameAt, hb]
  exact (List.getD_map bs [] decodeNat).symm

/-- The check of one vertex `v` on raw bit strings. Let `B`, `P` and `E` be the first three frames
of `c` and `K` the bits after them, as `firstFrame` and `afterFrame` read them; compare payloads by
their values as binary naturals, and read the frame of a list at an index past its end, or of a
list that is not a sequence of frames, as the empty payload, of value `0`. The check asks that the
frame of `B` at index `v` is below `K`, that `E` is a sequence of frames one of which has first
frame `v` and remaining bits the frame `p` of `P` at index `v`, or first frame `p` and remaining
bits `v`, and that the frame of `B` at index `p` equals the frame of `B` at index `v`. -/
private def vertexOkRaw (c v : List Bool) : Bool :=
  decide (decodeNat (frameAt v (firstFrame c)) <
      decodeNat (afterFrame (afterFrame (afterFrame c)))) &&
    anyF (fun k e => decide (decodeNat (firstFrame e) = decodeNat (firstFrame k)) &&
        decide (decodeNat (afterFrame e) = decodeNat (afterFrame k)) ||
      decide (decodeNat (firstFrame e) = decodeNat (afterFrame k)) &&
        decide (decodeNat (afterFrame e) = decodeNat (firstFrame k)))
      (delimit v ++ frameAt v (firstFrame (afterFrame c)))
      (firstFrame (afterFrame (afterFrame c))) &&
    decide (decodeNat (frameAt (frameAt v (firstFrame (afterFrame c))) (firstFrame c)) =
      decodeNat (frameAt v (firstFrame c)))

/-- The check of one edge `e` on raw bit strings. Let `B` be the first frame of `c` and `P` the bits
after it, and `a` the first frame of `e` and `b` the bits after it, as `firstFrame` and
`afterFrame` read them; compare payloads by their values as binary naturals, and read the frame
of a list at an index past its end, or of a list that is not a sequence of frames, as the empty
payload, of value `0`. The check asks that the frames of `B` at indices `a` and `b` differ, or
that the frame of `P` at index `a` equals `b` and the frame of `P` at index `b` equals `a`. -/
private def edgeOkRaw (c e : List Bool) : Bool :=
  !decide (decodeNat (frameAt (firstFrame e) (firstFrame c)) =
      decodeNat (frameAt (afterFrame e) (firstFrame c))) ||
    decide (decodeNat (frameAt (firstFrame e) (afterFrame c)) = decodeNat (afterFrame e)) &&
      decide (decodeNat (frameAt (afterFrame e) (afterFrame c)) = decodeNat (firstFrame e))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  gcCheck (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x))
      (firstFrame (afterFrame x)) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    !decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame x))) &&
    frameCountEq (firstFrame x) (firstFrame w) &&
    all2 (fun _ u v => decide (decodeNat u < decodeNat v)) [] (firstFrame w)
      (afterFrame (firstFrame w) ++ delimit (firstFrame x)) &&
    allF vertexOkRaw (delimit (firstFrame (afterFrame w)) ++ (delimit (afterFrame (afterFrame w)) ++
      (delimit (firstFrame (afterFrame x)) ++ afterFrame (afterFrame x)))) (firstFrame w) &&
    allF edgeOkRaw (afterFrame w) (firstFrame (afterFrame x))

/-! ### The raw check reads the decoded instance -/

private theorem all2_shift_eq {r : List Bool} {l : List ℕ} (h : bitDecode r = some l)
    (N : List Bool) :
    all2 (fun _ u v => decide (decodeNat u < decodeNat v)) [] r (afterFrame r ++ delimit N) =
      (decide (l.length = (l.tail ++ [decodeNat N]).length) &&
        (l.zip (l.tail ++ [decodeNat N])).all fun p => decide (p.1 < p.2)) := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  have hs : afterFrame (bs.map delimit).flatten ++ delimit N =
      ((bs.tail ++ [N]).map delimit).flatten := by
    cases bs <;> simp
  have e : (bs.map decodeNat).tail ++ [decodeNat N] = (bs.tail ++ [N]).map decodeNat := by
    simp [List.map_tail]
  rw [hs, all2_frames, e, List.zip_map, List.all_map, List.length_map, List.length_map]
  rfl

private theorem vertexOkRaw_eq {Br Pr Er Kr v : List Bool} {B P : List ℕ} {E : List (ℕ × ℕ)}
    (hB : bitDecode Br = some B) (hP : bitDecode Pr = some P) (hE : bitDecode Er = some E) :
    vertexOkRaw (delimit Br ++ (delimit Pr ++ (delimit Er ++ Kr))) v =
      (decide (B.getD (decodeNat v) 0 < decodeNat Kr) &&
        E.any (fun e => decide (e.1 = decodeNat v) && decide (e.2 = P.getD (decodeNat v) 0) ||
          decide (e.1 = P.getD (decodeNat v) 0) && decide (e.2 = decodeNat v)) &&
        decide (B.getD (P.getD (decodeNat v) 0) 0 = B.getD (decodeNat v) 0)) := by
  simp only [vertexOkRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_frameAt hB,
    decodeNat_frameAt hP]
  rw [anyF_decode hE]
  intro e a he
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  simp only [firstFrame_delimit, afterFrame_delimit, decodeNat_frameAt hP, Option.some.inj h₁,
    Option.some.inj h₂]

private theorem edgeOkRaw_eq {Br Pr e : List Bool} {B P : List ℕ} {a : ℕ × ℕ}
    (hB : bitDecode Br = some B) (hP : bitDecode Pr = some P) (he : bitDecode e = some a) :
    edgeOkRaw (delimit Br ++ Pr) e = (!decide (B.getD a.1 0 = B.getD a.2 0) ||
      decide (P.getD a.1 0 = a.2) && decide (P.getD a.2 0 = a.1)) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  simp only [edgeOkRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_frameAt hB,
    decodeNat_frameAt hP, Option.some.inj h₁, Option.some.inj h₂]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : PartitionIntoPerfectMatchingsInstance}
    {c : List ℕ × List ℕ × List ℕ} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨V, B, P⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hV, hw₁⟩ := decode_pair_fields hw
  obtain ⟨Br, Pr, hw₂, hB, hP⟩ := decoded_pair_parts hw₁
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hgc : gcCheck (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
      firstFrame x)) (firstFrame (afterFrame x)) = ok n n E E := by
    have hd : bitDecode (α := GraphColoring.GraphColoringInstance) (delimit (firstFrame x) ++
        (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) = some (n, E, n) := by
      simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, hN,
        hE]
    simp only [gcCheck, hd, hE]
  have hK0 : ∀ r : List Bool, (!r.isEmpty) = decide (0 < decodeNat r) := by
    intro r
    cases r with
    | nil => rfl
    | cons b r =>
      have : decodeNat (b :: r) ≠ 0 := fun h =>
        List.cons_ne_nil b r ((decodeNat_eq_zero_iff _).1 h)
      simp [Nat.pos_iff_ne_zero, this]
  have hverts : allF vertexOkRaw (delimit Br ++ (delimit Pr ++
      (delimit (firstFrame (afterFrame x)) ++ afterFrame (afterFrame x)))) (firstFrame w) =
      V.all fun v => decide (B.getD v 0 < K) &&
        E.any (fun e => decide (e.1 = v) && decide (e.2 = P.getD v 0) ||
          decide (e.1 = P.getD v 0) && decide (e.2 = v)) &&
        decide (B.getD (P.getD v 0) 0 = B.getD v 0) :=
    allF_decode hV fun b a hb => by rw [vertexOkRaw_eq hB hP hE, Option.some.inj hb, ek]
  have hedges : allF edgeOkRaw (delimit Br ++ Pr) (firstFrame (afterFrame x)) =
      E.all fun e => !decide (B.getD e.1 0 = B.getD e.2 0) ||
        decide (P.getD e.1 0 = e.2) && decide (P.getD e.2 0 = e.1) :=
    allF_decode hE fun e a he => edgeOkRaw_eq hB hP he
  simp only [checkRaw, check, hw₂, firstFrame_delimit, afterFrame_delimit, hgc, hK0, ek, en,
    frameCountEq_decode hV, all2_shift_eq hV, hverts, hedges]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- In `vertexOkRaw c v`, read on `s = delimit c ++ v`: the block and the partner of `v`.
  have hb : IsPolyTime fun s => frameAt (afterFrame s) (firstFrame (firstFrame s)) :=
    polyFrameAt hA (hF.comp hF)
  have hq : IsPolyTime fun s => frameAt (afterFrame s) (firstFrame (afterFrame (firstFrame s))) :=
    polyFrameAt hA ((hF.comp hA).comp hF)
  have hMatch : IsPolyTime fun s =>
      (decide (decodeNat (firstFrame (afterFrame s)) = decodeNat (firstFrame (firstFrame s))) &&
        decide (decodeNat (afterFrame (afterFrame s)) = decodeNat (afterFrame (firstFrame s))) ||
      decide (decodeNat (firstFrame (afterFrame s)) = decodeNat (afterFrame (firstFrame s))) &&
        decide (decodeNat (afterFrame (afterFrame s)) = decodeNat (firstFrame (firstFrame s)))) :=
    combine Bool.or (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
      (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hVert : IsPolyTime fun s => vertexOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (polyNatLt hb (((hF.comp hA).comp hA).comp hA))
      (polyAnyF hMatch (polyPack hA hq) (((hF.comp hA).comp hA).comp hF)))
      (polyNatEq (polyFrameAt hq (hF.comp hF)) hb)
  have hEdge : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (polyFrameAt (hA.comp hF) (hF.comp hF))
      (polyFrameAt (hA.comp hA) (hF.comp hF))))
      (combine Bool.and (polyNatEq (polyFrameAt (hA.comp hF) (hF.comp hA)) (hA.comp hA))
        (polyNatEq (polyFrameAt (hA.comp hA) (hF.comp hA)) (hA.comp hF)))
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hV := hW.comp hF
  have hgc := (polyPair (polyPack hN (polyPack hE hN)) hE).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hinc := polyAll2 (P := fun _ u v => decide (decodeNat u < decodeNat v))
    (polyNatLt (hA.comp hF) (hA.comp hA)) (polyConst []) hV
    (polyAppend (hV.comp hA) (hN.comp polyDelimit))
  have hverts := polyAllF hVert (polyPack ((hW.comp hA).comp hF)
    (polyPack ((hW.comp hA).comp hA) (polyPack hE hK))) hV
  have hedges := polyAllF hEdge (hW.comp hA) hE
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hgc (polyNotB (hK.comp polyIsEmpty))) (polyNotB (polyNatLt hN hK)))
    (polyFrameCountEq hN hV)) hinc) hverts) hedges

/-! ### The certificate is short -/

/-- If every vertex below `n` is an end of an edge of `E`, then `n ≤ 2 |E|`. -/
private theorem le_two_mul_length {n : ℕ} {E : List (ℕ × ℕ)}
    (h : ∀ v < n, ∃ e ∈ E, e.1 = v ∨ e.2 = v) : n ≤ 2 * E.length := by
  have hsub : Finset.range n ⊆ (E.flatMap fun e => [e.1, e.2]).toFinset := by
    intro v hv
    obtain ⟨e, he, hev⟩ := h v (Finset.mem_range.1 hv)
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨e, he, by tauto⟩
  have h₁ := Finset.card_le_card hsub
  rw [Finset.card_range] at h₁
  refine h₁.trans ((List.toFinset_card_le _).trans ?_)
  simp [List.length_flatMap, mul_comm]

/-- **The certificate is short.** On an encoding `x` of an instance `(n, E, K)` with `n ≤ 2 |E|`,
the certificate of block indices `c v < k ≤ n` and partners `p v` has at most `40 (|x| + 1)²`
bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : PartitionIntoPerfectMatchingsInstance}
    (hx : bitDecode x = some i) (hn : i.1 ≤ 2 * i.2.1.length) {k : ℕ} (hk : k ≤ i.1)
    (c : Fin i.1 → Fin k) (p : Fin i.1 → Fin i.1) :
    (bitEncode (certificateOf c p)).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  have hE := decoded_middle_list_length_le hx
  dsimp only at hn hk c p hE
  have h₁ := bounded_nat_list_encode_length_le
    (List.range n) n (by simp) (fun a ha => List.mem_range.1 ha)
  have h₂ := bounded_nat_list_encode_length_le
    (List.ofFn fun v => (c v : ℕ)) n (by simp) (by
      simp only [List.mem_ofFn, forall_exists_index]
      rintro _ v rfl
      exact (c v).isLt.trans_le hk)
  have h₃ := bounded_nat_list_encode_length_le
    (List.ofFn fun v => (p v : ℕ)) n (by simp) (by
      simp only [List.mem_ofFn, forall_exists_index]
      rintro _ v rfl
      exact (p v).isLt)
  change (delimit (bitEncode (List.range n)) ++ (delimit (bitEncode (List.ofFn fun v => (c v : ℕ)))
    ++ bitEncode (List.ofFn fun v => (p v : ℕ)))).length ≤ _
  simp only [List.length_append, length_delimit]
  have hm : n ≤ 2 * x.length := hn.trans (by omega)
  have h₄ : n * (2 * n + 1) ≤ 2 * x.length * (2 * (2 * x.length) + 1) :=
    Nat.mul_le_mul hm (by omega)
  nlinarith

/-- **PARTITION INTO PERFECT MATCHINGS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partitionIntoPerfectMatchings_mem_NP :
    partitionIntoPerfectMatchingsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2,
    fun q => (bitDecode (α := PartitionIntoPerfectMatchingsInstance) q.1).isSome &&
      (bitDecode (α := List ℕ × List ℕ × List ℕ) q.2).isSome && checkRaw q.1 q.2, ?_,
    fun x => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hX := polyFirstFrame.comp hu
    have hW := polyAfterFrame.comp hu
    have hinst : PolyDecodable PartitionIntoPerfectMatchingsInstance :=
      polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        polyDecodable_nat)
    have hcert : PolyDecodable (List ℕ × List ℕ × List ℕ) :=
      polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_list polyDecodable_nat))
    have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
    refine polyFromRaw h fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · cases hx : bitDecode (α := PartitionIntoPerfectMatchingsInstance) x with
    | none => simp [partitionIntoPerfectMatchingsDec, hx]
    | some i =>
      simp only [partitionIntoPerfectMatchingsDec, hx, decide_eq_true_eq, Option.isSome_some,
        Bool.true_and]
      constructor
      · rintro ⟨hw, k, hk, c, hc⟩
        have hm : ∀ v, ∃! y, ((⊤ : (Graph i).Subgraph).induce {u | c u = c v}).Adj v y :=
          fun v => hc (c v) (show v ∈ {u | c u = c v} from rfl)
        choose p hp using fun v => (hm v).exists
        have hp' : ∀ v, c (p v) = c v ∧ (Graph i).Adj v (p v) := by
          intro v
          have := hp v
          simp only [SimpleGraph.Subgraph.induce_adj, Set.mem_ofPred_eq,
            SimpleGraph.Subgraph.top_adj] at this
          exact ⟨this.2.1, this.2.2⟩
        have hu : ∀ v y, c y = c v → (Graph i).Adj v y → y = p v := by
          intro v y hy ha
          refine (hm v).unique ?_ (hp v)
          rw [SimpleGraph.Subgraph.induce_adj]
          exact ⟨rfl, hy, SimpleGraph.Subgraph.top_adj.2 ha⟩
        have hn : i.1 ≤ 2 * i.2.1.length := by
          refine le_two_mul_length fun v hv => ?_
          have ha := (hp' ⟨v, hv⟩).2
          simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at ha
          rcases ha.2 with h | h
          · exact ⟨_, h, Or.inl rfl⟩
          · exact ⟨_, h, Or.inr rfl⟩
        refine ⟨bitEncode (certificateOf c p), ?_, ?_⟩
        · simpa using length_certificateOf_le hx hn (hk.trans hw.2.2) c p
        · rw [bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
            checkRaw_eq hx (bitDecode_bitEncode _)]
          exact check_complete hw hk c p hp' hu
      · rintro ⟨w, -, hv⟩
        cases hw : bitDecode (α := List ℕ × List ℕ × List ℕ) w with
        | none => simp [hw] at hv
        | some c =>
          rw [hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
          exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings
