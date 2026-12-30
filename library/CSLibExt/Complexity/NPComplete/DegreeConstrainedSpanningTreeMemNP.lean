/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle
import CSLibExt.Complexity.NPComplete.ExactWeightCodewordMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameHelpers
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# DEGREE-CONSTRAINED SPANNING TREE belongs to NP

A certificate is a triple `(I, L₀, P)`: the positions `I` in the edge list `E` of the edges of a
spanning tree, the list `L₀` of the positions of the tree edges at the vertex `0`, and for every
other vertex `v` an entry `(v, t, p, L)`: a stage `t`, a parent `p` joined to `v` by a tree edge,
and the list `L` of the positions of the tree edges at `v`. The check `check i c` asks that the
instance `(n, E, K)` is well formed, that the positions of `I` are distinct and below `|E|` and that
there are `n - 1` of them, that the entries have distinct vertices other than `0` and that there are
`n - 1` of them, that the parent of each entry is `0` or has only entries of smaller stage, and that
every list `L` has at most `K` positions and contains every position of `I` whose edge has the
vertex of `L` as an endpoint.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance
  (the tree is the sublist of `E` of the edges at the positions of `I`; following parents from any
  vertex reaches `0`), and a well-formed feasible instance passes the certificate whose stages are
  the distances to `0` in its tree.
* The certificate is short: a feasible instance has `n - 1 ≤ |E|`, so the certificate has at most
  `40 (|x| + 1)³` bits on an encoding `x` (`length_certificate_le`).
* `verify`: the check on bit strings. Well-formedness is the check of the GRAPH COLORING verifier
  on the instance `(n, E, n)` with the edges as their own colors (`ok_self_of_wellFormed`,
  `GraphColoring.Verification.sound`, `GraphColoring.Verification.isPolyTime_gcCheck`). The rest
  is read with the polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, comparing vertices,
  positions and stages by the values of their binary payloads; positions and vertices are distinct
  when no canonical code occurs twice
  (`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`). `checkRaw_eq` relates the check on
  bit strings to `check`, and `polyVerify` makes the verifier polynomial-time.
* `degreeConstrainedSpanningTree_mem_NP`: DEGREE-CONSTRAINED SPANNING TREE belongs to NP.

Adapted code: the verifier scaffolding (`verify`, `verify_of_decode`,
`verify_of_decode_none_left`, `verify_of_decode_none_right`, `polyVerify` and the final proof)
follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- An entry `(v, t, p, L)` of a vertex `v`: its stage `t`, its parent `p` and the list `L` of the
positions of its tree edges. -/
private abbrev Entry := ℕ × ℕ × ℕ × List ℕ

/-- The certificate: the positions of the tree edges, the list of the positions of the tree edges
at `0`, and the entries of the other vertices. -/
private abbrev Certificate := List ℕ × List ℕ × List Entry

/-- The edge of `E` at position `j`, and `(0, 0)` past the end of `E`. -/
private def edgeAt (E : List (ℕ × ℕ)) (j : ℕ) : ℕ × ℕ := E.getD j (0, 0)

/-- The vertex `v` is an endpoint of `e`. -/
private def incident (e : ℕ × ℕ) (v : ℕ) : Bool := decide (e.1 = v) || decide (e.2 = v)

/-- The edge `e` joins `u` and `v`. -/
private def joins (e : ℕ × ℕ) (u v : ℕ) : Bool :=
  (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

/-- The list `L` has at most `K` positions and contains every position of `I` whose edge has `v`
as an endpoint. -/
private def degOk (E : List (ℕ × ℕ)) (I : List ℕ) (K v : ℕ) (L : List ℕ) : Bool :=
  !decide (K < L.length) &&
    I.all fun j => !incident (edgeAt E j) v || L.any fun l => decide (l = j)

/-- Every entry of the vertex `w` has a stage below `t`. -/
private def settled (P : List Entry) (w t : ℕ) : Bool :=
  P.all fun d => !decide (d.1 = w) || decide (d.2.1 < t)

/-- An entry `(v, t, p, L)`: `v ≠ 0`, a tree edge joins `v` and `p`, the parent `p` is `0` or has
only entries of stage below `t`, and `L` passes `degOk` for `v`. -/
private def entryOk (E : List (ℕ × ℕ)) (I : List ℕ) (K : ℕ) (P : List Entry) (d : Entry) : Bool :=
  !decide (d.1 = 0) && I.any (fun j => joins (edgeAt E j) d.1 d.2.2.1) &&
    (decide (d.2.2.1 = 0) || settled P d.2.2.1 d.2.1) && degOk E I K d.1 d.2.2.2

/-- The check of a certificate against a decoded instance. -/
private def check (i : DegreeConstrainedSpanningTreeInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 i.2.1 && !decide (i.1 = 0) &&
    c.1.all (fun j => decide (j < i.2.1.length)) && decide c.1.Nodup &&
    decide (c.1.length + 1 = i.1) && degOk i.2.1 c.1 i.2.2 0 c.2.1 &&
    decide (c.1.length = c.2.2.length) && decide (c.2.2.map Prod.fst).Nodup &&
    c.2.2.all (entryOk i.2.1 c.1 i.2.2 c.2.2)

/-! ### Well-formedness through the GRAPH COLORING check -/

/-- With the edges as their own colors and `n` colors, the GRAPH COLORING check passes on an edge
list with no repeated entry in which every edge has distinct endpoints below `n` and a reversal
that is not in the list. -/
private theorem ok_self_of_wellFormed (n K : ℕ) (E : List (ℕ × ℕ))
    (h : GraphColoring.WellFormed (n, E, K)) : GraphColoring.Verification.ok n n E E = true := by
  have hrecs : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map E id
  have hpair : ∀ e f : ℕ × ℕ,
      GraphColoring.Verification.pairOk (e.1, e.2, e.1, e.2) (f.1, f.2, f.1, f.2) = true ↔
        e ≠ f ∧ e ≠ f.swap := by
    intro e f
    rw [GraphColoring.Verification.pairOk_iff]
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨f₁, f₂⟩ := f
    simp only [ne_eq, Prod.mk.injEq, Prod.swap_prod_mk]
    tauto
  obtain ⟨hnd, hs⟩ := h
  simp only [GraphColoring.Verification.ok, hrecs, Bool.and_eq_true, beq_self_eq_true,
    Bool.true_and, List.all_map, List.all_eq_true, Function.comp_apply,
    GraphColoring.Verification.single_iff, GraphColoring.Verification.allPairs_iff,
    List.pairwise_map, hpair]
  have hnK : (n == 0 || n != 0) = true := by cases n <;> rfl
  simp only [hnK, true_and]
  refine ⟨fun e he => ⟨(hs e he).1, (hs e he).2.1, (hs e he).1, (hs e he).2.1, (hs e he).2.2.1,
    (hs e he).2.2.1⟩, ?_⟩
  refine (List.Nodup.pairwise_of_forall_ne hnd fun e he f hf hef => ?_)
  refine ⟨hef, fun h => (hs f hf).2.2.2 ?_⟩
  rw [show (f.2, f.1) = f.swap from rfl, ← h]
  exact he

/-! ### Soundness -/

private theorem incident_iff (e : ℕ × ℕ) (v : ℕ) : incident e v = true ↔ e.1 = v ∨ e.2 = v := by
  simp [incident]

private theorem joins_iff (e : ℕ × ℕ) (u v : ℕ) : joins e u v = true ↔ e = (u, v) ∨ e = (v, u) := by
  obtain ⟨a, b⟩ := e
  simp [joins]

private theorem settled_iff (P : List Entry) (w t : ℕ) :
    settled P w t = true ↔ ∀ d ∈ P, d.1 = w → d.2.1 < t := by
  simp only [settled, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  exact forall₂_congr fun d _ => by tauto

private theorem degOk_iff (E : List (ℕ × ℕ)) (I : List ℕ) (K v : ℕ) (L : List ℕ) :
    degOk E I K v L = true ↔ L.length ≤ K ∧ ∀ j ∈ I, incident (edgeAt E j) v = true → j ∈ L := by
  simp only [degOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine and_congr Iff.rfl (forall₂_congr fun j _ => ?_)
  constructor
  · rintro (h | ⟨l, hl, rfl⟩) hi
    · simp [h] at hi
    · exact hl
  · intro h
    by_cases hi : incident (edgeAt E j) v = true
    · exact Or.inr ⟨j, h hi, rfl⟩
    · exact Or.inl (by simpa using hi)

private theorem entryOk_iff (E : List (ℕ × ℕ)) (I : List ℕ) (K : ℕ) (P : List Entry) (d : Entry) :
    entryOk E I K P d = true ↔ d.1 ≠ 0 ∧ (∃ j ∈ I, joins (edgeAt E j) d.1 d.2.2.1 = true) ∧
      (d.2.2.1 = 0 ∨ settled P d.2.2.1 d.2.1 = true) ∧ degOk E I K d.1 d.2.2.2 = true := by
  simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

-- An edge of `E` at a position below `|E|`.
private theorem edgeAt_mem {E : List (ℕ × ℕ)} {j : ℕ} (h : j < E.length) : edgeAt E j ∈ E := by
  simp [edgeAt, h]

private theorem graph_adj_iff {n : ℕ} {T : List (ℕ × ℕ)} (a b : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n T).Adj a b ↔
      a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ T ∨ ((b : ℕ), (a : ℕ)) ∈ T) := by
  simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

-- The incident entries of a sublist all of whose entries are incident are at most as many as the
-- incident entries of the list.
private theorem length_le_countP_of_sublist {T D : List (ℕ × ℕ)} {p : ℕ × ℕ → Bool}
    (hD : D.Sublist T) (hp : ∀ e ∈ D, p e = true) : D.length ≤ T.countP p :=
  (List.countP_eq_length.mpr hp).symm.le.trans hD.countP_le

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : DegreeConstrainedSpanningTreeInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ DegreeConstrainedSpanningTreeFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨I, L₀, P⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hok, hn0⟩, hIlt⟩, hInd⟩, hIlen₀⟩, hdeg₀⟩, hPlen₀⟩, hPnd⟩, hent⟩ := h
  have hgw : GraphColoring.WellFormed (n, E, K) := (GraphColoring.Verification.sound hok).1
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hIlen : I.length = n - 1 := by omega
  have hPlen : P.length = n - 1 := by omega
  have hEnd : E.Nodup := hgw.1
  have hEw : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hgw.2 e he).1, (hgw.2 e he).2.1, (hgw.2 e he).2.2.1⟩
  refine ⟨⟨hn, hEnd, hgw.2⟩, ?_⟩
  -- The tree: the edges of `E` at the positions of `I`, in the order of `E`.
  let S : List (ℕ × ℕ) := I.map (edgeAt E)
  let T : List (ℕ × ℕ) := E.filter fun e => decide (e ∈ S)
  have hSE : ∀ e ∈ S, e ∈ E := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    exact edgeAt_mem (hIlt j hj)
  have hmemT : ∀ e, e ∈ T ↔ e ∈ S := by
    intro e
    simp only [T, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSE e h, h⟩⟩
  have hSnd : S.Nodup := by
    refine List.Nodup.map_on (fun j hj j' hj' hjj => ?_) hInd
    exact (List.Nodup.getD_inj (hIlt j hj) (hIlt j' hj') hEnd).mp hjj
  have hTnd : T.Nodup := hEnd.filter _
  have hTlen : T.length = n - 1 := by
    rw [← List.toFinset_card_of_nodup hTnd, ← hIlen, ← List.length_map (edgeAt E) (as := I),
      ← List.toFinset_card_of_nodup hSnd]
    congr 1
    ext e
    simp only [List.mem_toFinset]
    exact hmemT e
  -- Every entry has a vertex `v` with `0 < v < n`, and a tree edge joins `v` and its parent.
  have hpar : ∀ d ∈ P, d.1 ≠ 0 ∧ ∃ hv : d.1 < n, ∃ hp : d.2.2.1 < n,
      (Cslib.Complexity.Karp.edgeGraph n T).Adj ⟨d.1, hv⟩ ⟨d.2.2.1, hp⟩ := by
    intro d hd
    obtain ⟨h0, ⟨j, hj, hjoin⟩, -, -⟩ := (entryOk_iff E I K P d).mp (hent d hd)
    have hmem : edgeAt E j ∈ T := (hmemT _).mpr (List.mem_map_of_mem hj)
    have hw := hEw _ (edgeAt_mem (hIlt j hj))
    refine ⟨h0, ?_⟩
    rcases (joins_iff _ _ _).mp hjoin with he | he
    · rw [he] at hmem hw
      exact ⟨hw.1, hw.2.1, (graph_adj_iff _ _).mpr
        ⟨fun h => hw.2.2 (congrArg Fin.val h), Or.inl hmem⟩⟩
    · rw [he] at hmem hw
      exact ⟨hw.2.1, hw.1, (graph_adj_iff _ _).mpr
        ⟨fun h => hw.2.2 (congrArg Fin.val h).symm, Or.inr hmem⟩⟩
  -- The entries have the vertices `1, …, n - 1`: distinct, in that range and `n - 1` in number.
  have hcover : ∀ v, 0 < v → v < n → v ∈ P.map Prod.fst := by
    intro v hv0 hvn
    have hsub : (P.map Prod.fst).toFinset ⊆ Finset.Ico 1 n := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      obtain ⟨h0, hv, -⟩ := hpar d hd
      simp only [Finset.mem_Ico]
      exact ⟨Nat.pos_of_ne_zero h0, hv⟩
    have hcard : (Finset.Ico 1 n).card ≤ (P.map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hPnd, List.length_map, hPlen, Nat.card_Ico]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hv : v ∈ Finset.Ico 1 n := by
      simp only [Finset.mem_Ico]
      omega
    rw [← heq] at hv
    simpa using hv
  refine ⟨T, List.filter_sublist, hTnd, hTlen, ?_, ?_⟩
  · -- Connectivity: following parents from any vertex reaches `0`, by strong induction on the
    -- stages.
    let r : Fin n := ⟨0, hn⟩
    have key : ∀ t (x : Fin n), (∀ d ∈ P, d.1 = (x : ℕ) → d.2.1 < t) →
        (Cslib.Complexity.Karp.edgeGraph n T).Reachable x r := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro x hx
        by_cases hx0 : (x : ℕ) = 0
        · have : x = r := Fin.ext hx0
          rw [this]
        · obtain ⟨d, hd, hdx⟩ := List.mem_map.mp (hcover x (Nat.pos_of_ne_zero hx0) x.isLt)
          have htd := hx d hd hdx
          obtain ⟨-, hv, hp, hadj⟩ := hpar d hd
          obtain ⟨-, -, hps, -⟩ := (entryOk_iff E I K P d).mp (hent d hd)
          have hpr : (Cslib.Complexity.Karp.edgeGraph n T).Reachable ⟨d.2.2.1, hp⟩ r := by
            rcases hps with h0 | hs
            · have : (⟨d.2.2.1, hp⟩ : Fin n) = r := Fin.ext h0
              rw [this]
            · exact ih _ htd _ fun d' hd' h' => (settled_iff P _ _).mp hs d' hd' h'
          have hxd : x = ⟨d.1, hv⟩ := Fin.ext hdx.symm
          rw [hxd]
          exact hadj.reachable.trans hpr
    have hreach : ∀ x : Fin n, (Cslib.Complexity.Karp.edgeGraph n T).Reachable x r := fun x =>
      key ((P.map fun d => d.2.1).sum + 1) x fun d hd _ =>
        Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem hd))
    have : Nonempty (Fin n) := ⟨r⟩
    exact ⟨fun a b => (hreach a).trans (hreach b).symm⟩
  · -- Degrees: the tree edges at `v` have distinct positions in the list of `v`.
    rintro v hvn ⟨D, hD, hDlen, hDinc⟩
    obtain ⟨L, hL⟩ : ∃ L, degOk E I K v L = true := by
      by_cases hv0 : v = 0
      · exact ⟨L₀, hv0 ▸ hdeg₀⟩
      · obtain ⟨d, hd, hdv⟩ := List.mem_map.mp (hcover v (Nat.pos_of_ne_zero hv0) hvn)
        exact ⟨d.2.2.2, hdv ▸ ((entryOk_iff E I K P d).mp (hent d hd)).2.2.2⟩
    obtain ⟨hLK, hLall⟩ := (degOk_iff E I K v L).mp hL
    have hidx : ∀ e ∈ T, incident e v = true → E.idxOf e ∈ L := by
      intro e he hinc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((hmemT e).mp he)
      have hjE := hIlt j hj
      have : E.idxOf (edgeAt E j) = j := by
        simp only [edgeAt, List.getD_eq_getElem _ _ hjE]
        exact hEnd.idxOf_getElem j hjE
      rw [this]
      exact hLall j hj hinc
    have hmapnd : ((T.filter fun e => incident e v).map E.idxOf).Nodup := by
      refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (hTnd.filter _)
      have hxE : x ∈ E := (List.filter_sublist.subset (List.mem_of_mem_filter hx))
      exact (List.idxOf_inj hxE).mp hxy
    have hcount : T.countP (fun e => incident e v) ≤ L.length := by
      rw [List.countP_eq_length_filter, ← List.length_map (f := E.idxOf),
        ← List.toFinset_card_of_nodup hmapnd]
      refine (Finset.card_le_card fun j hj => ?_).trans (List.toFinset_card_le L)
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hj ⊢
      obtain ⟨e, ⟨he, hinc⟩, rfl⟩ := hj
      exact hidx e he hinc
    have hle := length_le_countP_of_sublist hD (p := fun e => incident e v)
      fun e he => (incident_iff e v).mpr (hDinc e he)
    dsimp only at hDlen
    omega

/-! ### Completeness -/

/-- The bounds on a certificate that make it short: with `M = |E| + 1`, it has at most `M`
positions, entries and list entries per list, and all its numbers are below `M`. -/
private def Bounded (M : ℕ) (c : Certificate) : Prop :=
  (c.1.length ≤ M ∧ ∀ j ∈ c.1, j < M) ∧ (c.2.1.length ≤ M ∧ ∀ j ∈ c.2.1, j < M) ∧
    c.2.2.length ≤ M ∧ ∀ d ∈ c.2.2, d.1 < M ∧ d.2.1 < M ∧ d.2.2.1 < M ∧ d.2.2.2.length ≤ M ∧
      ∀ j ∈ d.2.2.2, j < M

/-- **Completeness.** A well-formed feasible instance passes a certificate within the bounds
`Bounded` for `M = |E| + 1`: the positions of the edges of a spanning tree `T`, and for every vertex
other than `0` its distance to `0` in `T`, a neighbor closer to `0` and the positions of its tree
edges. -/
private theorem check_complete {i : DegreeConstrainedSpanningTreeInstance} (hw : WellFormed i)
    (hf : DegreeConstrainedSpanningTreeFeasible i) :
    ∃ c : Certificate, check i c = true ∧ Bounded (i.2.1.length + 1) c := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, hEnd, hEw⟩ := hw
  obtain ⟨T, hTsub, hTnd, hTlen, hconn, hdeg⟩ := hf
  dsimp only at hn hEnd hEw hTsub hTlen hconn hdeg ⊢
  have hTE : ∀ e ∈ T, e ∈ E := fun e he => hTsub.subset he
  have hnE : n ≤ E.length + 1 := by
    have := hTsub.length_le
    omega
  let I : List ℕ := T.map E.idxOf
  have hIlt : ∀ j ∈ I, j < E.length := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
    exact List.idxOf_lt_length_of_mem (hTE e he)
  have hedge : ∀ e ∈ T, edgeAt E (E.idxOf e) = e := by
    intro e he
    have hlt := List.idxOf_lt_length_of_mem (hTE e he)
    simp only [edgeAt, List.getD_eq_getElem _ _ hlt]
    exact List.getElem_idxOf hlt
  have hInd : I.Nodup := hTnd.map_on fun x hx y _ h => (List.idxOf_inj (hTE x hx)).mp h
  have hIlen : I.length = n - 1 := by simp [I, hTlen]
  -- The list of the positions of the tree edges at `v`.
  let Lof : ℕ → List ℕ := fun v => I.filter fun j => incident (edgeAt E j) v
  have hLof : ∀ v < n, degOk E I K v (Lof v) = true := by
    intro v hv
    rw [degOk_iff]
    refine ⟨?_, fun j hj hinc => List.mem_filter.mpr ⟨hj, hinc⟩⟩
    have hmap : Lof v = (T.filter fun e => incident e v).map E.idxOf := by
      simp only [Lof, I, List.filter_map]
      congr 1
      exact List.filter_congr fun e he => by simp only [Function.comp_apply, hedge e he]
    rw [hmap, List.length_map]
    by_contra hlt
    refine hdeg v hv ⟨(T.filter fun e => incident e v).take (K + 1),
      (List.take_sublist _ _).trans List.filter_sublist, by simp only [List.length_take]; omega,
      fun e he => ?_⟩
    have hm := List.mem_of_mem_take he
    exact (incident_iff e v).mp (List.mem_filter.mp hm).2
  have hLsub : ∀ v, ∀ j ∈ Lof v, j ∈ I := fun v j hj => List.mem_of_mem_filter hj
  -- Parents: a neighbor one step closer to `0` (`SimpleGraph.exists_parent`).
  let r : Fin n := ⟨0, hn⟩
  have hparent : ∀ x : Fin n, ∃ p : Fin n, x ≠ r →
      (Cslib.Complexity.Karp.edgeGraph n T).Adj x p ∧
        (Cslib.Complexity.Karp.edgeGraph n T).dist r p <
          (Cslib.Complexity.Karp.edgeGraph n T).dist r x := by
    intro x
    by_cases hx : x = r
    · exact ⟨x, fun h => absurd hx h⟩
    · obtain ⟨p, hadj, hd⟩ := SimpleGraph.exists_parent hconn hx
      exact ⟨p, fun _ => ⟨hadj, by omega⟩⟩
  choose par hpar using hparent
  have hdist : ∀ x : Fin n, (Cslib.Complexity.Karp.edgeGraph n T).dist r x < n := by
    intro x
    obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist r x
    have := hp.length_lt
    simp only [Fintype.card_fin] at this
    omega
  let V : List (Fin n) := (List.finRange n).erase r
  have hVnd : V.Nodup := (List.nodup_finRange n).erase r
  have hVlen : V.length = n - 1 := by
    rw [List.length_erase_of_mem (List.mem_finRange r), List.length_finRange]
  have hmemV : ∀ x, x ∈ V ↔ x ≠ r := by
    intro x
    rw [(List.nodup_finRange n).mem_erase_iff]
    simp
  let P : List Entry := V.map fun x : Fin n =>
    ((x : ℕ), (Cslib.Complexity.Karp.edgeGraph n T).dist r x, (par x : ℕ), Lof x)
  refine ⟨(I, Lof 0, P), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨ok_self_of_wellFormed n K E ⟨hEnd, hEw⟩, by omega⟩, hIlt⟩, hInd⟩, by omega⟩,
      hLof 0 hn⟩, by simp [P, hVlen, hIlen]⟩, ?_⟩, ?_⟩
    · simp only [P, List.map_map]
      exact hVnd.map Fin.val_injective
    · intro d hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      have hxr := (hmemV x).mp hx
      obtain ⟨hadj, hlt⟩ := hpar x hxr
      rw [entryOk_iff]
      refine ⟨fun h => hxr (Fin.ext h), ?_, ?_, hLof x x.isLt⟩
      · rcases ((graph_adj_iff _ _).mp hadj).2 with he | he
        · exact ⟨E.idxOf _, List.mem_map_of_mem he, by rw [hedge _ he, joins_iff]; exact Or.inl rfl⟩
        · exact ⟨E.idxOf _, List.mem_map_of_mem he, by rw [hedge _ he, joins_iff]; exact Or.inr rfl⟩
      · by_cases hp0 : (par x : ℕ) = 0
        · exact Or.inl hp0
        · refine Or.inr ((settled_iff P _ _).mpr fun d' hd' h' => ?_)
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hd'
          have hy : y = par x := Fin.ext h'
          subst hy
          exact hlt
  · dsimp only [Bounded]
    refine ⟨⟨by omega, fun j hj => by have := hIlt j hj; omega⟩,
      ⟨(List.length_filter_le _ _).trans (by omega), fun j hj => by
        have := hIlt j (hLsub 0 j hj); omega⟩,
      by simp only [P, List.length_map, hVlen]; omega, fun d hd => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hd
    dsimp only
    refine ⟨by have := x.isLt; omega, by have := hdist x; omega, by have := (par x).isLt; omega,
      (List.length_filter_le _ _).trans (by omega), fun j hj => by
        have := hIlt j (hLsub x j hj); omega⟩

/-! ### The certificate is short -/

-- Entries whose numbers are below `M` and whose lists have at most `M` numbers below `M` have at
-- most `(2 M + 1) (2 M + 6) + 1` bits each.
private theorem length_encode_entries_le (P : List Entry) (M : ℕ)
    (h : ∀ d ∈ P, d.1 < M ∧ d.2.1 < M ∧ d.2.2.1 < M ∧ d.2.2.2.length ≤ M ∧
      ∀ j ∈ d.2.2.2, j < M) :
    (bitEncode P).length ≤ P.length * ((2 * M + 1) * (2 * M + 6) + 1) := by
  have hpow : M < 2 ^ M := Nat.lt_two_pow_self
  induction P with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons d P ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h d (by simp)
    have hc := ih fun d' hd' => h d' (by simp [hd'])
    have hL := bounded_nat_list_encode_length_le d.2.2.2 M h₄ h₅
    have s₁ : (bitEncode d.1).length ≤ M := by
      have e : (bitEncode d.1).length = (d.1).size := BinaryNatEncoding.length_encodeNat d.1
      rw [e]
      exact Nat.size_le.mpr (h₁.trans hpow)
    have s₂ : (bitEncode d.2.1).length ≤ M := by
      have e : (bitEncode d.2.1).length = (d.2.1).size := BinaryNatEncoding.length_encodeNat d.2.1
      rw [e]
      exact Nat.size_le.mpr (h₂.trans hpow)
    have s₃ : (bitEncode d.2.2.1).length ≤ M := by
      have e : (bitEncode d.2.2.1).length = (d.2.2.1).size :=
        BinaryNatEncoding.length_encodeNat d.2.2.1
      rw [e]
      exact Nat.size_le.mpr (h₃.trans hpow)
    change (delimit (delimit (bitEncode d.1) ++ (delimit (bitEncode d.2.1) ++
      (delimit (bitEncode d.2.2.1) ++ bitEncode d.2.2.2))) ++ bitEncode P).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    nlinarith

/-- **The certificate is short.** On an encoding `x` of an instance `(n, E, K)`, a certificate
within the bounds `Bounded` for `M = |E| + 1` has at most `40 (|x| + 1)³` bits. -/
private theorem length_certificate_le {x : List Bool} {i : DegreeConstrainedSpanningTreeInstance}
    (hx : bitDecode x = some i) {c : Certificate} (hb : Bounded (i.2.1.length + 1) c) :
    (bitEncode c).length ≤ 40 * (x.length + 1) ^ 3 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨I, L₀, P⟩ := c
  obtain ⟨⟨hI₁, hI₂⟩, ⟨hL₁, hL₂⟩, hP₁, hP₂⟩ := hb
  dsimp only at hI₁ hI₂ hL₁ hL₂ hP₁ hP₂
  have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
  have eI := bounded_nat_list_encode_length_le I _ hI₁ hI₂
  have eL := bounded_nat_list_encode_length_le L₀ _ hL₁ hL₂
  have eP := length_encode_entries_le P _ hP₂
  change (delimit (bitEncode I) ++ (delimit (bitEncode L₀) ++ bitEncode P)).length ≤ _
  simp only [List.length_append, length_delimit]
  set M := E.length + 1
  set Y := x.length + 1
  have hM : M ≤ Y := by omega
  have hY : 1 ≤ Y := by omega
  have h₁ : M * (2 * M + 1) ≤ Y * (2 * Y + 1) := Nat.mul_le_mul hM (by omega)
  have h₂ : (2 * M + 1) * (2 * M + 6) + 1 ≤ (2 * Y + 1) * (2 * Y + 6) + 1 := by
    have := Nat.mul_le_mul (show 2 * M + 1 ≤ 2 * Y + 1 by omega)
      (show 2 * M + 6 ≤ 2 * Y + 6 by omega)
    omega
  have h₃ : P.length * ((2 * M + 1) * (2 * M + 6) + 1) ≤
      Y * ((2 * Y + 1) * (2 * Y + 6) + 1) := Nat.mul_le_mul (hP₁.trans hM) h₂
  have hY2 : Y ≤ Y ^ 2 := by nlinarith
  have hY3 : Y ^ 2 ≤ Y ^ 3 := by nlinarith
  nlinarith

/-! ### The check on raw bit strings -/

/-- The GRAPH COLORING instance `(n, E, n)`, read on a raw instance `(n, E, K)`. -/
private def wfInst (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

/-- A position `j` below the number of frames of `E`, read on `E` and `j`. -/
private def ltRaw (E j : List Bool) : Bool := frameLt j E

/-- A number `f` equal to `a`, read on `a` and `f`. -/
private def eqRaw (a f : List Bool) : Bool := decide (decodeNat f = decodeNat a)

/-- The vertex `v` is an endpoint of the raw edge `e`. -/
private def incRaw (e v : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat v) || decide (decodeNat (afterFrame e) = decodeNat v)

/-- A position `j` whose edge does not have `v` as an endpoint or that is in `L`, read on
`delimit E ++ delimit v ++ L` and `j`. -/
private def degItemRaw (c j : List Bool) : Bool :=
  !incRaw (frameAt j (firstFrame c)) (firstFrame (afterFrame c)) ||
    anyF eqRaw j (afterFrame (afterFrame c))

/-- The degree condition `degOk` of a list `L` for a vertex `v`, read on
`delimit K ++ delimit E ++ delimit I ++ delimit v ++ L`. -/
private def degRaw (c : List Bool) : Bool :=
  !frameLt (firstFrame c) (afterFrame (afterFrame (afterFrame (afterFrame c)))) &&
    allF degItemRaw (delimit (firstFrame (afterFrame c)) ++
      (delimit (firstFrame (afterFrame (afterFrame (afterFrame c)))) ++
        afterFrame (afterFrame (afterFrame (afterFrame c)))))
      (firstFrame (afterFrame (afterFrame c)))

/-- A position `j` whose edge joins `u` and `p`, read on `delimit E ++ delimit u ++ p` and `j`. -/
private def joinRaw (c j : List Bool) : Bool :=
  (decide (decodeNat (firstFrame (frameAt j (firstFrame c))) =
      decodeNat (firstFrame (afterFrame c))) &&
    decide (decodeNat (afterFrame (frameAt j (firstFrame c))) =
      decodeNat (afterFrame (afterFrame c)))) ||
  (decide (decodeNat (firstFrame (frameAt j (firstFrame c))) =
      decodeNat (afterFrame (afterFrame c))) &&
    decide (decodeNat (afterFrame (frameAt j (firstFrame c))) =
      decodeNat (firstFrame (afterFrame c))))

/-- An entry `d` of a vertex other than `w`, or with a stage below `t`, read on `delimit w ++ t`. -/
private def settledRaw (wt d : List Bool) : Bool :=
  !decide (decodeNat (firstFrame d) = decodeNat (firstFrame wt)) ||
    decide (decodeNat (firstFrame (afterFrame d)) < decodeNat (afterFrame wt))

/-- An entry `d = (v, t, p, L)`, read on `delimit K ++ delimit E ++ delimit I ++ P` and `d`. -/
private def entryRaw (c d : List Bool) : Bool :=
  !(firstFrame d).isEmpty &&
    anyF joinRaw (delimit (firstFrame (afterFrame c)) ++
      (delimit (firstFrame d) ++ firstFrame (afterFrame (afterFrame d))))
      (firstFrame (afterFrame (afterFrame c))) &&
    ((firstFrame (afterFrame (afterFrame d))).isEmpty ||
      allF settledRaw (delimit (firstFrame (afterFrame (afterFrame d))) ++
        firstFrame (afterFrame d)) (afterFrame (afterFrame (afterFrame c)))) &&
    degRaw (delimit (firstFrame c) ++ (delimit (firstFrame (afterFrame c)) ++
      (delimit (firstFrame (afterFrame (afterFrame c))) ++
        (delimit (firstFrame d) ++ afterFrame (afterFrame (afterFrame d))))))

open ExactWeightCodeword (natCodes vertStep vertFinish)

-- The canonical codes of the vertices of the entries of a raw certificate, one frame each.
private def vertCodes (w : List Bool) : List Bool :=
  FrameMap.frameMap vertStep vertFinish (false, false, none) w

/-- The check on a raw instance `x = delimit n ++ delimit E ++ K` and a raw certificate
`w = delimit I ++ delimit L₀ ++ P`. -/
private def checkRaw (x w : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (wfInst x) (firstFrame (afterFrame x)) &&
    !(firstFrame x).isEmpty &&
    allF ltRaw (firstFrame (afterFrame x)) (firstFrame w) &&
    FrameCount.countCheck false (natCodes (firstFrame w)) [true, true] &&
    frameCountEq (firstFrame x) (delimit [] ++ firstFrame w) &&
    degRaw (delimit (afterFrame (afterFrame x)) ++ (delimit (firstFrame (afterFrame x)) ++
      (delimit (firstFrame w) ++ (delimit [] ++ firstFrame (afterFrame w))))) &&
    all2 (fun _ _ _ => true) [] (firstFrame w) (afterFrame (afterFrame w)) &&
    FrameCount.countCheck false (vertCodes (afterFrame (afterFrame w))) [true, true] &&
    allF entryRaw (delimit (afterFrame (afterFrame x)) ++ (delimit (firstFrame (afterFrame x)) ++
      (delimit (firstFrame w) ++ afterFrame (afterFrame w)))) (afterFrame (afterFrame w))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DegreeConstrainedSpanningTreeInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

open EdgeMatchingPuzzle (list_parts)
open MetaMathlibExt.ComplexityTheory.PolyTime (decodeNat_of_decode)
open FrameHelpers (isEmpty_eq)
open ExactWeightCodeword (natCodes_eq scan_vertStep_done scan_vertStep_frame)

-- The endpoints of the raw edge at a binary position of a raw edge list: those of `edgeAt`.
private theorem edge_frameAt {Ep : List Bool} {E : List (ℕ × ℕ)} (h : bitDecode Ep = some E)
    (j : List Bool) : decodeNat (firstFrame (frameAt j Ep)) = (edgeAt E (decodeNat j)).1 ∧
      decodeNat (afterFrame (frameAt j Ep)) = (edgeAt E (decodeNat j)).2 := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  simp only [frameAt, undelimitBlocks_flatten_delimit, edgeAt]
  generalize decodeNat j = k
  clear h
  induction hf generalizing k with
  | nil =>
    have hz : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).mpr rfl
    simp [hz]
  | cons hp _ ih =>
    cases k with
    | zero =>
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
      simpa using ⟨decodeNat_of_decode h₁, decodeNat_of_decode h₂⟩
    | succ k => simpa using ih k

private theorem degRaw_eq {Kp Ep Ip vp Lp : List Bool} {E : List (ℕ × ℕ)} {I L : List ℕ}
    (hE : bitDecode Ep = some E) (hI : bitDecode Ip = some I) (hL : bitDecode Lp = some L) :
    degRaw (delimit Kp ++ (delimit Ep ++ (delimit Ip ++ (delimit vp ++ Lp)))) =
      degOk E I (decodeNat Kp) (decodeNat vp) L := by
  simp only [degRaw, degOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hL]
  congr 1
  refine allF_decode hI fun jp jv hj => ?_
  have hj' := decodeNat_of_decode hj
  obtain ⟨e₁, e₂⟩ := edge_frameAt hE jp
  have hany : anyF eqRaw jp Lp = L.any fun l => decide (l = jv) := by
    refine anyF_decode hL fun lp lv hl => ?_
    rw [eqRaw, decodeNat_of_decode hl, hj']
  rw [degItemRaw, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit, afterFrame_delimit,
    hany, incRaw, e₁, e₂, hj', incident]

private theorem settledRaw_eq (wp tp : List Bool) {Pp : List Bool} {P : List Entry}
    (hP : bitDecode Pp = some P) :
    allF settledRaw (delimit wp ++ tp) Pp = settled P (decodeNat wp) (decodeNat tp) := by
  rw [settled, allF_decode hP]
  intro d dd hd
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hd
  obtain ⟨h₃, -⟩ := decode_pair_fields h₂
  simp only [settledRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_of_decode h₁,
    decodeNat_of_decode h₃]

private theorem joinRaw_eq (up pp : List Bool) {Ep Ip : List Bool} {E : List (ℕ × ℕ)}
    {I : List ℕ} (hE : bitDecode Ep = some E) (hI : bitDecode Ip = some I) :
    anyF joinRaw (delimit Ep ++ (delimit up ++ pp)) Ip =
      I.any fun j => joins (edgeAt E j) (decodeNat up) (decodeNat pp) := by
  refine anyF_decode hI fun jp jv hj => ?_
  obtain ⟨e₁, e₂⟩ := edge_frameAt hE jp
  rw [decodeNat_of_decode hj] at e₁ e₂
  simp only [joinRaw, firstFrame_delimit, afterFrame_delimit, e₁, e₂, joins]

private theorem entryRaw_eq {Kp Ep Ip Pp d : List Bool} {E : List (ℕ × ℕ)} {I : List ℕ}
    {P : List Entry} {dd : Entry} (hE : bitDecode Ep = some E) (hI : bitDecode Ip = some I)
    (hP : bitDecode Pp = some P) (hd : bitDecode d = some dd) :
    entryRaw (delimit Kp ++ (delimit Ep ++ (delimit Ip ++ Pp))) d =
      entryOk E I (decodeNat Kp) P dd := by
  obtain ⟨v, t, q, L⟩ := dd
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hd
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
  simp only [entryRaw, firstFrame_delimit, afterFrame_delimit, isEmpty_eq,
    joinRaw_eq _ _ hE hI, settledRaw_eq _ _ hP, degRaw_eq hE hI h₆, entryOk,
    decodeNat_of_decode h₁, decodeNat_of_decode h₃, decodeNat_of_decode h₅]

-- The scan sends a raw entry to the canonical binary code of its vertex.
private theorem scan_vertStep_entry {p : List Bool} {d : Entry} (h : bitDecode p = some d) :
    scan vertStep vertFinish (false, false, none) p = encodeNat d.1 := by
  obtain ⟨q, rest, rfl, hq, -⟩ := decoded_pair_parts h
  have hv : decodeNat q = d.1 := Option.some.inj hq
  rw [scan_vertStep_frame, scan_vertStep_done, ← hv,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  cases hl : q.getLast? with
  | none => simp [vertFinish, Cslib.Complexity.FramedCNF.normalizeNat, hl]
  | some b => cases b <;> simp [vertFinish, Cslib.Complexity.FramedCNF.normalizeNat, hl]

private theorem vertCodes_eq {Pp : List Bool} {P : List Entry} (h : bitDecode Pp = some P) :
    vertCodes Pp = (P.map fun d => delimit (encodeNat d.1)).flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  rw [vertCodes, FrameMap.frameMap_frames]
  congr 1
  clear h
  induction hf with
  | nil => rfl
  | cons hd _ ih => simp [scan_vertStep_entry hd, ih]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DegreeConstrainedSpanningTreeInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨I, L₀, P⟩ := c
  obtain ⟨hN, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  obtain ⟨hI, hLP⟩ := decode_pair_fields hw
  obtain ⟨hL, hP⟩ := decode_pair_fields hLP
  have en := decodeNat_of_decode hN
  have eK := decodeNat_of_decode hK
  have hinst :
      bitDecode (α := GraphColoring.GraphColoringInstance) (wfInst x) = some (n, E, n) := by
    rw [wfInst, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp only [Option.bind_some, hN]
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp [hE, hN]
  have hgc : GraphColoring.Verification.gcCheck (wfInst x) (firstFrame (afterFrame x)) =
      GraphColoring.Verification.ok n n E E := by
    simp [GraphColoring.Verification.gcCheck, hinst, hE]
  have hz : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).mpr rfl
  have hI0 : bitDecode (α := List ℕ) (delimit [] ++ firstFrame w) = some (0 :: I) := by
    rw [decode_list_delimit, hI]
    change (some (decodeNat [])).bind (fun a => (some I).map (a :: ·)) = _
    simp [hz]
  have hall : all2 (fun _ _ _ => true) [] (firstFrame w) (afterFrame (afterFrame w)) =
      decide (I.length = P.length) := by
    rw [all2_decode (Q := fun _ _ => true) hI hP fun _ _ _ _ _ _ => rfl]
    simp
  have hlt : allF ltRaw (firstFrame (afterFrame x)) (firstFrame w) =
      I.all fun j => decide (j < E.length) := by
    refine allF_decode hI fun jp jv hj => ?_
    rw [ltRaw, frameLt_decode hE, decodeNat_of_decode hj]
  have hent : allF entryRaw (delimit (afterFrame (afterFrame x)) ++
      (delimit (firstFrame (afterFrame x)) ++ (delimit (firstFrame w) ++
        afterFrame (afterFrame w)))) (afterFrame (afterFrame w)) =
      P.all (entryOk E I K P) := by
    refine allF_decode hP fun d dd hd => ?_
    rw [entryRaw_eq hE hI hP hd, eK]
  simp only [checkRaw, check, hgc, isEmpty_eq, en, hlt, natCodes_eq hI,
    frameCountEq_decode hI0, List.length_cons, hall, degRaw_eq hE hI hL, eK, hz, vertCodes_eq hP,
    hent, ← FrameRows.countCheck_bitEncode, PolyRaw.encode_list, List.map_map, Function.comp_def,
    BinaryNatEncoding.bitEncode_nat]

private theorem verify_of_decode {x w : List Bool} {i : DegreeConstrainedSpanningTreeInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := DegreeConstrainedSpanningTreeInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyDegRaw : IsPolyTime degRaw := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  -- The fields of the context `delimit E ++ delimit v ++ L` of a position `j`.
  have he : IsPolyTime fun s => frameAt (afterFrame s) (firstFrame (firstFrame s)) :=
    polyFrameAt hA (hF.comp hF)
  have hv : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
  have hL : IsPolyTime fun s => afterFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hA
  have hItem : IsPolyTime fun s => degItemRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (combine Bool.or (polyNatEq (he.comp hF) hv)
      (polyNatEq (he.comp hA) hv))) (polyAnyF hEq hA hL)
  have hK := hF
  have hE := hA.comp hF
  have hI := (hA.comp hA).comp hF
  have hv' := ((hA.comp hA).comp hA).comp hF
  have hL' := ((hA.comp hA).comp hA).comp hA
  exact combine Bool.and (polyNotB (polyFrameLt hK hL'))
    (polyAllF hItem (polyPack hE (polyPack hv' hL')) hI)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (afterFrame s) := polyFrameLt hA hF
  have hSettled : IsPolyTime fun s => settledRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hA.comp hF) (hF.comp hF)))
      (polyNatLt ((hA.comp hA).comp hF) (hF.comp hA))
  -- The fields of the context `delimit E ++ delimit u ++ p` of a position `j`.
  have hje : IsPolyTime fun s => frameAt (afterFrame s) (firstFrame (firstFrame s)) :=
    polyFrameAt hA (hF.comp hF)
  have hju : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
  have hjp : IsPolyTime fun s => afterFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hA
  have hJoin : IsPolyTime fun s => joinRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq (hje.comp hF) hju) (polyNatEq (hje.comp hA) hjp))
      (combine Bool.and (polyNatEq (hje.comp hF) hjp) (polyNatEq (hje.comp hA) hju))
  -- The fields of the context `delimit K ++ delimit E ++ delimit I ++ P` and of an entry `d`.
  have cK : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have cE : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
  have cI : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (firstFrame s))) :=
    ((hF.comp hA).comp hA).comp hF
  have cP : IsPolyTime fun s => afterFrame (afterFrame (afterFrame (firstFrame s))) :=
    ((hF.comp hA).comp hA).comp hA
  have dv : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have dt : IsPolyTime fun s => firstFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hF
  have dp : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (afterFrame s))) :=
    ((hA.comp hA).comp hA).comp hF
  have dL : IsPolyTime fun s => afterFrame (afterFrame (afterFrame (afterFrame s))) :=
    ((hA.comp hA).comp hA).comp hA
  have hEntry : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNotB (dv.comp polyIsEmpty))
      (polyAnyF hJoin (polyPack cE (polyPack dv dp)) cI))
      (combine Bool.or (dp.comp polyIsEmpty) (polyAllF hSettled (polyPack dp dt) cP)))
      ((polyPack cK (polyPack cE (polyPack cI (polyPack dv dL)))).comp polyDegRaw)
  have hN := hX.comp hF
  have hEx := (hX.comp hA).comp hF
  have hKx := (hX.comp hA).comp hA
  have hI := hW.comp hF
  have hL₀ := (hW.comp hA).comp hF
  have hP := (hW.comp hA).comp hA
  have hgc : IsPolyTime fun s =>
      GraphColoring.Verification.gcCheck (wfInst (X s)) (firstFrame (afterFrame (X s))) :=
    (polyPair (polyPack hN (polyPack hEx hN)) hEx).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hc2 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true]
  have hnil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hc0 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (delimit [])
  have htrue : IsPolyTime fun s => (fun _ _ _ => true : List Bool → List Bool → List Bool → Bool)
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    hnil.comp polyIsEmpty
  have hdI : IsPolyTime fun s =>
      FrameCount.countCheck false (natCodes (firstFrame (W s))) [true, true] :=
    (polyPair (hI.comp (FrameMap.polyFrameMap _ _ _)) hc2).comp
      (FrameCount.isPolyTime_countCheck false)
  have hdP : IsPolyTime fun s =>
      FrameCount.countCheck false (vertCodes (afterFrame (afterFrame (W s)))) [true, true] :=
    (polyPair (hP.comp (FrameMap.polyFrameMap _ _ _)) hc2).comp
      (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and hgc (polyNotB (hN.comp polyIsEmpty)))
      (polyAllF hLt hEx hI)) hdI) (polyFrameCountEq hN (polyAppend hc0 hI)))
    ((polyPack hKx (polyPack hEx (polyPack hI (polyPack hnil hL₀)))).comp polyDegRaw))
    (polyAll2 htrue hnil hI hP)) hdP)
    (polyAllF hEntry (polyPack hKx (polyPack hEx (polyPack hI hP))) hP)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable DegreeConstrainedSpanningTreeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_nat
            (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **DEGREE-CONSTRAINED SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem degreeConstrainedSpanningTree_mem_NP :
    degreeConstrainedSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DegreeConstrainedSpanningTreeInstance) x with
  | none =>
    simp [degreeConstrainedSpanningTreeDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [degreeConstrainedSpanningTreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hb⟩ := check_complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using length_certificate_le hx hb
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTree
