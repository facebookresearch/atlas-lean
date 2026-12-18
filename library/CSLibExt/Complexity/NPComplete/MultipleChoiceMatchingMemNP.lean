/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MULTIPLE CHOICE MATCHING belongs to NP

A certificate for an instance `(n, E, K)` has two parts.

* A certificate of the GRAPH COLORING check `GraphColoring.Verification.gcCheck` on the instance
  `(n, E', n)`, where `E'` lists the endpoint pairs `(u, v)` of the triples `(u, v, c)` of `E`, in
  order. That instance is well formed exactly when the edge list of `(n, E, K)` satisfies the
  conditions of `WellFormed` other than `0 < K`, and every graph on `n` vertices is `n`-colorable,
  so a certificate exists exactly when those conditions hold. A finite-state transducer
  (`reduce`) writes the encoding of `(n, E', n)` from that of `(n, E, K)`.
* The matching, as a list of triples `(c, u, v)`, and a list of owner pairs `(w, c)`. The check
  `check` asks that `0 < K`, that there are exactly `K` triples, that `(u, v, c)` belongs to `E`
  for each triple `(c, u, v)`, that the classes `c` of the triples are pairwise distinct (the
  normalized class payloads are compared by the frame-multiplicity machine
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`), that `(u, c)` and `(v, c)` are
  owner pairs for each triple `(c, u, v)`, and that any two owner pairs with the same vertex have
  the same class.

On a well-formed instance, two triples that share a vertex `w` have their classes paired with `w`,
so their classes are equal and they are the same entry of the list: the triples are the edges of
a matching with exactly `K` edges and at most one edge of each class.

* `check_sound`, `check_complete`: on a well-formed instance, a passing certificate gives a
  feasible instance, and a feasible instance passes the certificate built from a matching, whose
  encoding has at most `32 (|x| + 1)²` bits on an encoding `x` (`length_certificate_le`).
* `verify`: the verifier on bit strings, with `checkRaw` read on the raw input with the
  polynomial-time loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`
  (`polyVerify`); `checkRaw_eq` relates it to `check`.
* `multipleChoiceMatching_mem_NP`: MULTIPLE CHOICE MATCHING belongs to NP.

The GRAPH COLORING glue (`reduce` and the lemmas that read its output) is private here; sibling
membership proofs carry the same glue.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Decoding helpers -/

private theorem decodeNat_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

/-- A pair decodes from a framed first component and the bits after it. -/
private theorem decode_delimit_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  dsimp only
  rw [hp, hr]

/-- A list decodes frame by frame. -/
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-! ### Well-formedness through the GRAPH COLORING check -/

-- One transition of the scan that reads an edge triple `delimit u ++ (delimit v ++ c)` and writes
-- the endpoint pair `delimit u ++ v`. The state `some (s, m)` is inside the first frame (`s` false)
-- or the second one (`s` true), before a marker bit (`m` false) or a payload bit (`m` true);
-- `none` is after the second frame.
private def projStep : Option (Bool × Bool) → Bool → Option (Bool × Bool) × List Bool
  | some (false, false), b => (if b then some (false, true) else some (true, false), [b])
  | some (false, true), b => (some (false, false), [b])
  | some (true, false), b => (if b then some (true, true) else none, [])
  | some (true, true), b => (some (true, false), [b])
  | none, _ => (none, [])

private theorem scan_projStep (p q r : List Bool) :
    scan projStep (fun _ => []) (some (false, false)) (delimit p ++ (delimit q ++ r)) =
      delimit p ++ q := by
  have tail : ∀ r, scan projStep (fun _ => []) none r = [] := by
    intro r
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan, projStep] using ih
  have second : ∀ q, scan projStep (fun _ => []) (some (true, false)) (delimit q ++ r) = q := by
    intro q
    induction q with
    | nil => simp [delimit, scan, projStep, tail]
    | cons b q ih => simp [delimit, scan, projStep, ih]
  induction p with
  | nil => simp [delimit, scan, projStep, second]
  | cons b p ih => simp [delimit, scan, projStep, ih]

/-- The endpoint pairs of the edge triples of a raw edge list, framed. -/
private def projEdges : List Bool → List Bool :=
  FrameMap.frameMap projStep (fun _ => []) (some (false, false))

/-- The GRAPH COLORING instance `(n, E', n)`, read on the encoding of `(n, E, K)`. -/
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (projEdges (firstFrame (afterFrame x))) ++ firstFrame x)

private theorem polyReduce : IsPolyTime reduce :=
  polyPack polyFirstFrame (polyPack ((polyAfterFrame.comp polyFirstFrame).comp
    (FrameMap.polyFrameMap projStep (fun _ => []) (some (false, false)))) polyFirstFrame)

private theorem decode_projEdges {Er : List Bool} {E : List (ℕ × ℕ × ℕ)}
    (h : bitDecode Er = some E) :
    bitDecode (α := List (ℕ × ℕ)) (projEdges Er) = some (E.map fun e => (e.1, e.2.1)) := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  clear h
  rw [projEdges, FrameMap.frameMap_frames]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [show (bs.map fun p => delimit (scan projStep (fun _ => []) (some (false, false)) p)) =
      (bs.map fun p => scan projStep (fun _ => []) (some (false, false)) p).map delimit by
    simp, undelimitBlocks_flatten_delimit, Option.bind_some]
  induction hf with
  | nil => rfl
  | @cons b e bs E hb _ ih =>
    obtain ⟨u, v, c⟩ := e
    obtain ⟨U, r, rfl, hU, hr⟩ := decoded_pair_parts hb
    obtain ⟨V, C, rfl, hV, -⟩ := decoded_pair_parts hr
    simp [List.mapM_cons, scan_projStep, ih, decode_delimit_pair hU hV]

private theorem decode_reduce {x : List Bool} {i : MultipleChoiceMatchingInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) =
      some (i.1, edgeList i, i.1) := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨Np, r, rfl, hN, hr⟩ := decoded_pair_parts hx
  obtain ⟨Ep, Kp, rfl, hE, -⟩ := decoded_pair_parts hr
  simp only [reduce, firstFrame_delimit, afterFrame_delimit]
  exact decode_delimit_pair hN (decode_delimit_pair (decode_projEdges hE) hN)

private theorem wellFormed_iff (i : MultipleChoiceMatchingInstance) :
    WellFormed i ↔ GraphColoring.WellFormed (i.1, edgeList i, i.1) ∧ 0 < i.2.2 :=
  ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

private theorem gc_sound {x w : List Bool} {i : MultipleChoiceMatchingInstance}
    (hx : bitDecode x = some i) (h : GraphColoring.Verification.gcCheck (reduce x) w = true) :
    GraphColoring.WellFormed (i.1, edgeList i, i.1) := by
  unfold GraphColoring.Verification.gcCheck at h
  rw [decode_reduce hx] at h
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none => simp [hw] at h
  | some cs =>
    rw [hw] at h
    exact (GraphColoring.Verification.sound h).1

private theorem gc_complete {x : List Bool} {i : MultipleChoiceMatchingInstance}
    (hx : bitDecode x = some i) (hw : GraphColoring.WellFormed (i.1, edgeList i, i.1)) :
    ∃ w : List Bool, w.length ≤ 15 * ((reduce x).length + 1) ^ 2 ∧
      GraphColoring.Verification.gcCheck (reduce x) w = true := by
  have hc : GraphColoring.GraphColoringFeasible (i.1, edgeList i, i.1) := by
    have h := (GraphColoring.Graph (i.1, edgeList i, i.1)).colorable_of_fintype
    simpa [GraphColoring.GraphColoringFeasible] using h
  have hd : GraphColoring.graphColoringDec (reduce x) = true := by
    unfold GraphColoring.graphColoringDec
    rw [decode_reduce hx]
    simpa using And.intro hw hc
  obtain ⟨w, hl, hg⟩ := (GraphColoring.Verification.graphColoringDec_iff _).mp hd
  rw [GraphColoring.Verification.eval_witnessBound] at hl
  exact ⟨w, hl, hg⟩

/-! ### The matching certificate on decoded instances -/

/-- The certificate: the matching as triples `(c, u, v)`, the edge `{u, v}` of class `c`, and
owner pairs `(w, c)`. -/
private abbrev Certificate := List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)

/-- The triple `(c, u, v)` names a listed edge: `(u, v, c)` belongs to `E`. -/
private def listed (E : List (ℕ × ℕ × ℕ)) (m : ℕ × ℕ × ℕ) : Bool :=
  E.any fun e => decide (e.1 = m.2.1) && decide (e.2.1 = m.2.2) && decide (e.2.2 = m.1)

/-- `(w, c)` is an owner pair of `V`. -/
private def owner (V : List (ℕ × ℕ)) (w c : ℕ) : Bool :=
  V.any fun p => decide (p.1 = w) && decide (p.2 = c)

/-- Both endpoints of the triple `(c, u, v)` are paired with its class `c`. -/
private def ownedEnds (V : List (ℕ × ℕ)) (m : ℕ × ℕ × ℕ) : Bool :=
  owner V m.2.1 m.1 && owner V m.2.2 m.1

/-- Owner pairs with the same vertex have the same class. -/
private def ownersOk (V : List (ℕ × ℕ)) : Bool :=
  V.all fun p => V.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MultipleChoiceMatchingInstance) (c : Certificate) : Bool :=
  decide (0 < i.2.2) && decide (c.1.length = i.2.2) && c.1.all (listed i.2.1) &&
    decide (c.1.map Prod.fst).Nodup && c.1.all (ownedEnds c.2) && ownersOk c.2

/-- On a well-formed instance, two listed triples with the same endpoints, in either order, are
equal. -/
private theorem eq_of_endpoints {i : MultipleChoiceMatchingInstance} (hw : WellFormed i)
    {e e' : ℕ × ℕ × ℕ} (he : e ∈ i.2.1) (he' : e' ∈ i.2.1)
    (h : (e.1 = e'.1 ∧ e.2.1 = e'.2.1) ∨ (e.1 = e'.2.1 ∧ e.2.1 = e'.1)) : e = e' := by
  have hp : (e.1, e.2.1) ∈ edgeList i := List.mem_map_of_mem he
  have hp' : (e'.1, e'.2.1) ∈ edgeList i := List.mem_map_of_mem he'
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact List.inj_on_of_nodup_map hw.1 he he' (by simp [h₁, h₂])
  · rw [h₁, h₂] at hp
    exact absurd hp (hw.2.1 _ hp').2.2.2

/-- **Soundness.** On a well-formed instance, a passing certificate gives a feasible instance. -/
private theorem check_sound {i : MultipleChoiceMatchingInstance} (hw : WellFormed i)
    {c : Certificate} (h : check i c = true) : MultipleChoiceMatchingFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨M, V⟩ := c
  simp only [check, listed, ownedEnds, owner, ownersOk, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨-, hlen⟩, hlist⟩, hnd⟩, hown⟩, hcons⟩ := h
  have hedge : ∀ m ∈ M, (m.2.1, m.2.2, m.1) ∈ E := by
    intro m hm
    obtain ⟨e, he, ⟨h₁, h₂⟩, h₃⟩ := hlist m hm
    have : e = (m.2.1, m.2.2, m.1) := by
      obtain ⟨a, b, d⟩ := e
      simp_all
    exact this ▸ he
  have hrange : ∀ m ∈ M, m.2.1 < n ∧ m.2.2 < n ∧ m.2.1 ≠ m.2.2 := by
    intro m hm
    have hp : (m.2.1, m.2.2) ∈ edgeList (n, E, K) := List.mem_map_of_mem (hedge m hm)
    obtain ⟨h₁, h₂, h₃, -⟩ := hw.2.1 _ hp
    exact ⟨h₁, h₂, h₃⟩
  have hcls : ∀ m ∈ M, ∀ m' ∈ M, m.1 = m'.1 → m = m' := fun m hm m' hm' =>
    List.inj_on_of_nodup_map hnd hm hm'
  have howner : ∀ m ∈ M, ∀ a, (a = m.2.1 ∨ a = m.2.2) → ∃ p ∈ V, p.1 = a ∧ p.2 = m.1 := by
    intro m hm a ha
    rcases ha with rfl | rfl
    · exact (hown m hm).1
    · exact (hown m hm).2
  have hshare : ∀ m ∈ M, ∀ m' ∈ M, ∀ a, (a = m.2.1 ∨ a = m.2.2) →
      (a = m'.2.1 ∨ a = m'.2.2) → m = m' := by
    intro m hm m' hm' a ha ha'
    obtain ⟨p, hp, hp₁, hp₂⟩ := howner m hm a ha
    obtain ⟨q, hq, hq₁, hq₂⟩ := howner m' hm' a ha'
    rcases hcons p hp q hq with h | h
    · exact absurd (hp₁.trans hq₁.symm) h
    · exact hcls m hm m' hm' (by rw [← hp₂, ← hq₂, h])
  -- The subgraph whose edges are those of the triples.
  let S : (Graph (n, E, K)).Subgraph :=
    { verts := {a | ∃ m ∈ M, a.val = m.2.1 ∨ a.val = m.2.2}
      Adj := fun a b => ∃ m ∈ M,
        (a.val = m.2.1 ∧ b.val = m.2.2) ∨ (a.val = m.2.2 ∧ b.val = m.2.1)
      adj_sub := by
        rintro a b ⟨m, hm, h⟩
        have hp : (m.2.1, m.2.2) ∈ edgeList (n, E, K) := List.mem_map_of_mem (hedge m hm)
        have hne := (hrange m hm).2.2
        change (SimpleGraph.fromRel _).Adj a b
        rw [SimpleGraph.fromRel_adj]
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · refine ⟨fun hab => hne ?_, Or.inl ?_⟩
          · rw [← h₁, ← h₂, hab]
          · rw [h₁, h₂]
            exact hp
        · refine ⟨fun hab => hne ?_, Or.inr ?_⟩
          · rw [← h₁, ← h₂, hab]
          · rw [h₁, h₂]
            exact hp
      edge_vert := by
        rintro a b ⟨m, hm, h | h⟩
        · exact ⟨m, hm, Or.inl h.1⟩
        · exact ⟨m, hm, Or.inr h.1⟩
      symm := ⟨by
        rintro a b ⟨m, hm, h | h⟩
        · exact ⟨m, hm, Or.inr ⟨h.2, h.1⟩⟩
        · exact ⟨m, hm, Or.inl ⟨h.2, h.1⟩⟩⟩ }
  have hmatch : S.IsMatching := by
    rintro a ⟨m, hm, ha⟩
    have hr := hrange m hm
    have huniq : ∀ b b' : Fin n, S.Adj a b → S.Adj a b' → b = b' := by
      rintro b b' ⟨m₁, hm₁, h₁⟩ ⟨m₂, hm₂, h₂⟩
      have e₁ : m₁ = m₂ := hshare m₁ hm₁ m₂ hm₂ a.val
        (by rcases h₁ with h | h <;> simp [h.1]) (by rcases h₂ with h | h <;> simp [h.1])
      subst e₁
      have hr₁ := (hrange m₁ hm₁).2.2
      apply Fin.ext
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · rw [h₁.2, h₂.2]
      · exact absurd (h₁.1.symm.trans h₂.1) hr₁
      · exact absurd (h₂.1.symm.trans h₁.1) hr₁
      · rw [h₁.2, h₂.2]
    rcases ha with ha | ha
    · exact ⟨⟨m.2.2, hr.2.1⟩, ⟨m, hm, Or.inl ⟨ha, rfl⟩⟩,
        fun b hb => huniq b _ hb ⟨m, hm, Or.inl ⟨ha, rfl⟩⟩⟩
    · exact ⟨⟨m.2.1, hr.1⟩, ⟨m, hm, Or.inr ⟨ha, rfl⟩⟩,
        fun b hb => huniq b _ hb ⟨m, hm, Or.inr ⟨ha, rfl⟩⟩⟩
  -- The edge set of `S` is in bijection with the triples.
  have himage : Sym2.map Fin.val '' S.edgeSet =
      ↑(M.map fun m => s(m.2.1, m.2.2)).toFinset := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      induction y using Sym2.ind with
      | _ a b =>
        obtain ⟨m, hm, h⟩ := (S.mem_edgeSet).mp hy
        refine ⟨m, hm, ?_⟩
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [h₁, h₂]
        · rw [Sym2.map_mk, h₁, h₂]
          exact Sym2.eq_swap
    · rintro ⟨m, hm, rfl⟩
      have hr := hrange m hm
      exact ⟨s(⟨m.2.1, hr.1⟩, ⟨m.2.2, hr.2.1⟩), (S.mem_edgeSet).mpr ⟨m, hm, Or.inl ⟨rfl, rfl⟩⟩,
        rfl⟩
  have hnodup : (M.map fun m => s(m.2.1, m.2.2)).Nodup := by
    refine List.Nodup.map_on (fun m hm m' hm' he => ?_) (List.Nodup.of_map Prod.fst hnd)
    rcases Sym2.eq_iff.mp he with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact hshare m hm m' hm' m.2.1 (Or.inl rfl) (Or.inl h₁)
    · exact hshare m hm m' hm' m.2.1 (Or.inl rfl) (Or.inr h₁)
  have hcard : S.edgeSet.ncard = K := by
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective), himage,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
  refine ⟨S, hmatch, hcard.ge, ?_⟩
  rintro e he e' he' hc ⟨hu, hv, m, hm, hme⟩ ⟨hu', hv', m', hm', hme'⟩
  have h₁ : e = (m.2.1, m.2.2, m.1) := eq_of_endpoints hw he (hedge m hm) (by simpa using hme)
  have h₂ : e' = (m'.2.1, m'.2.2, m'.1) :=
    eq_of_endpoints hw he' (hedge m' hm') (by simpa using hme')
  have e₃ : m = m' := hcls m hm m' hm' (by rw [h₁, h₂] at hc; exact hc)
  rw [h₁, h₂, e₃]

/-- **Completeness.** A well-formed feasible instance passes the certificate built from a
matching: its first `K` edges as triples, with both endpoints of each paired with its class. -/
private theorem check_complete {i : MultipleChoiceMatchingInstance} (hw : WellFormed i)
    (hf : MultipleChoiceMatchingFeasible i) :
    ∃ c : Certificate, check i c = true ∧ c.1.length = i.2.2 ∧ c.1.length ≤ i.2.1.length ∧
      (∀ m ∈ c.1, (m.2.1, m.2.2, m.1) ∈ i.2.1) ∧
      c.2 = c.1.flatMap fun m => [(m.2.1, m.1), (m.2.2, m.1)] := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, hS, hK, hcl⟩ := hf
  dsimp only at hK hcl ⊢
  -- The listed edges that lie in the matching.
  let adj : ℕ × ℕ × ℕ → Prop := fun e =>
    ∃ (hu : e.1 < n) (hv : e.2.1 < n), S.Adj ⟨e.1, hu⟩ ⟨e.2.1, hv⟩
  let L := E.filter fun e => decide (adj e)
  have hL : ∀ e ∈ L, e ∈ E ∧ adj e := by
    intro e he
    simpa [L] using he
  have hKL : K ≤ L.length := by
    refine hK.trans ?_
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)]
    refine (Set.ncard_le_ncard (t := ↑(L.map fun e => s(e.1, e.2.1)).toFinset) ?_).trans ?_
    · rintro z ⟨y, hy, rfl⟩
      induction y using Sym2.ind with
      | _ a b =>
        have hab := (S.mem_edgeSet).mp hy
        have hG := S.adj_sub hab
        change (SimpleGraph.fromRel _).Adj a b at hG
        rw [SimpleGraph.fromRel_adj] at hG
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, Sym2.map_mk]
        rcases hG.2 with h | h
        · obtain ⟨e, he, hee⟩ := List.mem_map.mp h
          simp only [Prod.mk.injEq] at hee
          obtain ⟨h₁, h₂⟩ := hee
          have ea : ∀ hu : e.1 < n, (⟨e.1, hu⟩ : Fin n) = a := fun _ => Fin.ext h₁
          have eb : ∀ hv : e.2.1 < n, (⟨e.2.1, hv⟩ : Fin n) = b := fun _ => Fin.ext h₂
          refine ⟨e, ?_, by rw [h₁, h₂]⟩
          simp only [L, List.mem_filter, decide_eq_true_eq]
          exact ⟨he, by rw [h₁]; exact a.isLt, by rw [h₂]; exact b.isLt,
            by rw [ea, eb]; exact hab⟩
        · obtain ⟨e, he, hee⟩ := List.mem_map.mp h
          simp only [Prod.mk.injEq] at hee
          obtain ⟨h₁, h₂⟩ := hee
          have eb : ∀ hu : e.1 < n, (⟨e.1, hu⟩ : Fin n) = b := fun _ => Fin.ext h₁
          have ea : ∀ hv : e.2.1 < n, (⟨e.2.1, hv⟩ : Fin n) = a := fun _ => Fin.ext h₂
          refine ⟨e, ?_, by rw [h₁, h₂]; exact Sym2.eq_swap⟩
          simp only [L, List.mem_filter, decide_eq_true_eq]
          exact ⟨he, by rw [h₁]; exact b.isLt, by rw [h₂]; exact a.isLt,
            by rw [ea, eb]; exact hab.symm⟩
    · rw [Set.ncard_coe_finset]
      exact (List.toFinset_card_le _).trans (by simp)
  -- Two listed edges of the matching that share a vertex are equal.
  have huniq : ∀ (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n),
      S.Adj ⟨a, ha⟩ ⟨b, hb⟩ → S.Adj ⟨a, ha⟩ ⟨c, hc⟩ → b = c := by
    intro a b c ha hb hc h₁ h₂
    exact congrArg Fin.val ((hS (S.edge_vert h₁)).unique h₁ h₂)
  have hmove : ∀ (a a' b : ℕ) (ha : a < n) (ha' : a' < n) (hb : b < n), a = a' →
      S.Adj ⟨a, ha⟩ ⟨b, hb⟩ → S.Adj ⟨a', ha'⟩ ⟨b, hb⟩ := by
    intro a a' b ha ha' hb h hab
    subst h
    exact hab
  have hshare : ∀ e ∈ L, ∀ e' ∈ L, ∀ a, (a = e.1 ∨ a = e.2.1) → (a = e'.1 ∨ a = e'.2.1) →
      e = e' := by
    intro e he e' he' a ha ha'
    obtain ⟨heE, hu, hv, hadj⟩ := hL e he
    obtain ⟨heE', hu', hv', hadj'⟩ := hL e' he'
    apply eq_of_endpoints hw heE heE'
    rcases ha with rfl | rfl <;> rcases ha' with h | h
    · exact Or.inl ⟨h, huniq _ _ _ hu hv hv' hadj (hmove _ _ _ hu' hu hv' h.symm hadj')⟩
    · exact Or.inr ⟨h, huniq _ _ _ hu hv hu' hadj (hmove _ _ _ hv' hu hu' h.symm hadj'.symm)⟩
    · exact Or.inr ⟨huniq _ _ _ hv hu hv' hadj.symm (hmove _ _ _ hu' hv hv' h.symm hadj'), h⟩
    · exact Or.inl ⟨huniq _ _ _ hv hu hu' hadj.symm
        (hmove _ _ _ hv' hv hu' h.symm hadj'.symm), h⟩
  let M := (L.take K).map fun e => (e.2.2, e.1, e.2.1)
  have hM : ∀ m ∈ M, ∃ e ∈ L, m = (e.2.2, e.1, e.2.1) := by
    intro m hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    exact ⟨e, List.mem_of_mem_take he, rfl⟩
  have hlenM : M.length = K := by simp [M, hKL]
  have hLE : L.length ≤ E.length := List.length_filter_le _ _
  refine ⟨(M, M.flatMap fun m => [(m.2.1, m.1), (m.2.2, m.1)]), ?_, hlenM, ?_, ?_, rfl⟩
  · simp only [check, listed, ownedEnds, owner, ownersOk, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨hw.2.2, hlenM⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro m hm
      obtain ⟨e, he, rfl⟩ := hM m hm
      exact ⟨e, (hL e he).1, ⟨rfl, rfl⟩, rfl⟩
    · have hLnd : L.Nodup := List.Nodup.filter _ (List.Nodup.of_map _ hw.1)
      have hcls : (L.map fun e => e.2.2).Nodup := by
        refine List.Nodup.map_on (fun e he e' he' hc => ?_) hLnd
        exact hcl e (hL e he).1 e' (hL e' he').1 hc (hL e he).2 (hL e' he').2
      have he : M.map Prod.fst = (L.map fun e => e.2.2).take K := by
        simp only [M, List.map_map, List.map_take]
        rfl
      rw [he]
      exact hcls.sublist (List.take_sublist _ _)
    · intro m hm
      refine ⟨⟨(m.2.1, m.1), ?_, rfl, rfl⟩, ⟨(m.2.2, m.1), ?_, rfl, rfl⟩⟩ <;>
        exact List.mem_flatMap.mpr ⟨m, hm, by simp⟩
    · intro p hp q hq
      obtain ⟨m, hm, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨m', hm', hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨e, he, rfl⟩ := hM m hm
      obtain ⟨e', he', rfl⟩ := hM m' hm'
      by_cases hpq : p.1 = q.1
      · right
        have hpe : p.2 = e.2.2 ∧ (p.1 = e.1 ∨ p.1 = e.2.1) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> simp
        have hqe : q.2 = e'.2.2 ∧ (q.1 = e'.1 ∨ q.1 = e'.2.1) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> simp
        have e₁ : e = e' := hshare e he e' he' p.1 hpe.2 (hpq ▸ hqe.2)
        rw [hpe.1, hqe.1, e₁]
      · exact Or.inl hpq
  · rw [hlenM]
    exact hKL.trans hLE
  · intro m hm
    obtain ⟨e, he, rfl⟩ := hM m hm
    exact (hL e he).1

/-! ### The check on raw bit strings -/

/-- A matching triple `m`, raw `delimit c ++ (delimit u ++ v)`, names the edge triple `e`, raw
`delimit u ++ (delimit v ++ c)`; read on `delimit m ++ e`. -/
private def listedRaw1 (m e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame (afterFrame m))) &&
    decide (decodeNat (firstFrame (afterFrame e)) = decodeNat (afterFrame (afterFrame m))) &&
    decide (decodeNat (afterFrame (afterFrame e)) = decodeNat (firstFrame m))

/-- A matching triple `m` names a listed edge of the raw edge list `Er`. -/
private def listedRaw (Er m : List Bool) : Bool :=
  anyF listedRaw1 m Er

/-- An owner pair `p` equal to the pair `k`; read on `delimit k ++ p`. -/
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

/-- Both endpoints of a matching triple `m` are paired with its class in the raw owner list
`Vr`. -/
private def ownedEndsRaw (Vr m : List Bool) : Bool :=
  anyF pairEqRaw (delimit (firstFrame (afterFrame m)) ++ firstFrame m) Vr &&
    anyF pairEqRaw (delimit (afterFrame (afterFrame m)) ++ firstFrame m) Vr

/-- Two owner pairs `p` and `q` that have the same class when they have the same vertex; read on
`delimit p ++ q`. -/
private def consistentRaw (p q : List Bool) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ||
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

-- One transition of the scan that keeps the payload of the first frame of its input.
private def firstStep : Option Bool → Bool → Option Bool × List Bool
  | none, _ => (none, [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, [b])

private theorem scan_firstStep (p r : List Bool) :
    scan firstStep (fun _ => []) (some false) (delimit p ++ r) = p := by
  have tail : ∀ r, scan firstStep (fun _ => []) none r = [] := by
    intro r
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan, firstStep] using ih
  induction p with
  | nil => simp [delimit, scan, firstStep, tail]
  | cons b p ih => simp [delimit, scan, firstStep, ih]

-- The bits that close a frame whose payload is read as a binary natural number and normalized:
-- one more payload bit `true` after a last payload bit `false`.
private def normClose (l : Option Bool) : List Bool :=
  (if l = some false then [true, true] else []) ++ [false]

private theorem blocks_normClose (ps : List (List Bool)) :
    blocks [] (fun b => [true, b]) normClose (ps.map delimit).flatten =
      (ps.map fun p => delimit (Cslib.Complexity.FramedCNF.normalizeNat p)).flatten := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [blocks_frame, ih, List.nil_append]
    congr 1
    unfold Cslib.Complexity.FramedCNF.normalizeNat normClose
    split_ifs
    · rw [FrameMap.delimit_append]
      rfl
    · have h := FrameMap.delimit_append p []
      rw [List.append_nil] at h
      rw [h]
      rfl

/-- The classes of the matching triples of a raw list `Mr`, normalized and framed. -/
private def classFrames (Mr : List Bool) : List Bool :=
  blocks [] (fun b => [true, b]) normClose
    (FrameMap.frameMap firstStep (fun _ => []) (some false) Mr)

/-- The check on a raw instance `x` and a raw matching certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    frameCountEq (afterFrame (afterFrame x)) (firstFrame w) &&
    allF listedRaw (firstFrame (afterFrame x)) (firstFrame w) &&
    FrameCount.countCheck false (classFrames (firstFrame w)) [true, true] &&
    allF ownedEndsRaw (afterFrame w) (firstFrame w) &&
    allF (fun V p => allF consistentRaw p V) (afterFrame w) (afterFrame w)

/-- **The verifier.** The instance decodes, the GRAPH COLORING check passes on `reduce`, the
matching certificate decodes, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MultipleChoiceMatchingInstance) q.1).isSome &&
    GraphColoring.Verification.gcCheck (reduce q.1) (firstFrame q.2) &&
    (bitDecode (α := Certificate) (afterFrame q.2)).isSome && checkRaw q.1 (afterFrame q.2)

/-! ### The raw check reads the decoded instance -/

private theorem listedRaw_eq (Er mr : List Bool) {E : List (ℕ × ℕ × ℕ)} {m : ℕ × ℕ × ℕ}
    (hE : bitDecode Er = some E) (hm : bitDecode mr = some m) : listedRaw Er mr = listed E m := by
  obtain ⟨c, u, v⟩ := m
  obtain ⟨hc, hm₁⟩ := decode_pair_fields hm
  obtain ⟨hu, hv⟩ := decode_pair_fields hm₁
  simp only [listedRaw, listed]
  rw [anyF_decode hE]
  intro er e he
  obtain ⟨a, b, d⟩ := e
  obtain ⟨ha, he₁⟩ := decode_pair_fields he
  obtain ⟨hb, hd⟩ := decode_pair_fields he₁
  simp only [listedRaw1, decodeNat_of_decode ha, decodeNat_of_decode hb, decodeNat_of_decode hd,
    decodeNat_of_decode hc, decodeNat_of_decode hu, decodeNat_of_decode hv]

private theorem ownedEndsRaw_eq (Vr mr : List Bool) {V : List (ℕ × ℕ)} {m : ℕ × ℕ × ℕ}
    (hV : bitDecode Vr = some V) (hm : bitDecode mr = some m) :
    ownedEndsRaw Vr mr = ownedEnds V m := by
  obtain ⟨c, u, v⟩ := m
  obtain ⟨hc, hm₁⟩ := decode_pair_fields hm
  obtain ⟨hu, hv⟩ := decode_pair_fields hm₁
  have key (k : List Bool) (w : ℕ) (hk₁ : decodeNat (firstFrame k) = w)
      (hk₂ : decodeNat (afterFrame k) = c) :
      anyF pairEqRaw k Vr = owner V w c := by
    rw [owner, anyF_decode hV]
    intro pr y hp
    obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
    simp only [pairEqRaw, decodeNat_of_decode hp₁, decodeNat_of_decode hp₂, hk₁, hk₂]
  simp only [ownedEndsRaw, ownedEnds]
  rw [key _ u (by simp [decodeNat_of_decode hu]) (by simp [decodeNat_of_decode hc]),
    key _ v (by simp [decodeNat_of_decode hv]) (by simp [decodeNat_of_decode hc])]

private theorem consistent_eq {p q : List Bool} {x y : ℕ × ℕ} (hp : bitDecode p = some x)
    (hq : bitDecode q = some y) :
    consistentRaw p q = (!decide (x.1 = y.1) || decide (x.2 = y.2)) := by
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
  simp only [consistentRaw, decodeNat_of_decode hp₁, decodeNat_of_decode hp₂,
    decodeNat_of_decode hq₁, decodeNat_of_decode hq₂]

private theorem classCheck_eq {Mr : List Bool} {M : List (ℕ × ℕ × ℕ)}
    (h : bitDecode Mr = some M) :
    FrameCount.countCheck false (classFrames Mr) [true, true] = decide (M.map Prod.fst).Nodup := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  clear h
  have hc : (bs.map fun p => Cslib.Complexity.FramedCNF.normalizeNat
      (scan firstStep (fun _ => []) (some false) p)) = (M.map Prod.fst).map encodeNat := by
    induction hf with
    | nil => rfl
    | @cons b m bs M hb _ ih =>
      obtain ⟨c, uv⟩ := m
      obtain ⟨C, r, rfl, hC, -⟩ := decoded_pair_parts hb
      simp only [List.map_cons]
      rw [ih, scan_firstStep, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        decodeNat_of_decode hC]
  rw [classFrames, FrameMap.frameMap_frames,
    show (bs.map fun p => delimit (scan firstStep (fun _ => []) (some false) p)) =
      (bs.map fun p => scan firstStep (fun _ => []) (some false) p).map delimit by simp,
    blocks_normClose, List.map_map,
    show (Function.comp (fun p => delimit (Cslib.Complexity.FramedCNF.normalizeNat p))
      fun p => scan firstStep (fun _ => []) (some false) p) =
      delimit ∘ fun p => Cslib.Complexity.FramedCNF.normalizeNat
        (scan firstStep (fun _ => []) (some false) p) from rfl,
    ← List.map_map, hc]
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, decide_eq_true_eq,
    ← List.nodup_map_iff (Function.LeftInverse.injective decode_encodeNat)]
  generalize (M.map Prod.fst).map encodeNat = L
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, not_le, List.length_cons,
    List.length_nil]
  rw [List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ L
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MultipleChoiceMatchingInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨M, V⟩ := c
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hM, hV⟩ := decode_pair_fields hw
  simp only [checkRaw, check]
  rw [frameCountEq_decode hM, decodeNat_of_decode hK,
    allF_decode hM (fun m t hm => listedRaw_eq _ m hE hm), classCheck_eq hM,
    allF_decode hM (fun m t hm => ownedEndsRaw_eq _ m hV hm),
    allF_decode hV (fun p y hp => by
      rw [allF_decode hV (fun q z hq => consistent_eq hp hq)])]
  rfl

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hL1 : IsPolyTime fun s => listedRaw1 (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (polyNatEq (hA.comp hF) ((hF.comp hA).comp hF))
      (polyNatEq ((hA.comp hA).comp hF) ((hF.comp hA).comp hA)))
      (polyNatEq ((hA.comp hA).comp hA) (hF.comp hF))
  have hL : IsPolyTime fun s => listedRaw (firstFrame s) (afterFrame s) := polyAnyF hL1 hA hF
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hOwn : IsPolyTime fun s => ownedEndsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF hPair (polyPack ((hA.comp hA).comp hF) (hA.comp hF)) hF)
      (polyAnyF hPair (polyPack ((hA.comp hA).comp hA) (hA.comp hF)) hF)
  have hCons : IsPolyTime fun s => consistentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))
      (polyNatEq (hF.comp hA) (hA.comp hA))
  have hRow : IsPolyTime fun s => allF consistentRaw (afterFrame s) (firstFrame s) :=
    polyAllF hCons hA hF
  have hClass : IsPolyTime classFrames :=
    (FrameMap.polyFrameMap firstStep (fun _ => []) (some false)).comp (polyBlocks _ _ _)
  have hK := (hX.comp hA).comp hA
  have hE := (hX.comp hA).comp hF
  have hM := hW.comp hF
  have hV := hW.comp hA
  have h₀ := polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hK
  have h₁ := polyFrameCountEq hK hM
  have h₂ := polyAllF hL hE hM
  have h₃ := (polyPair (hM.comp hClass)
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)
  have h₄ := polyAllF hOwn hV hM
  have h₅ := polyAllF (P := fun V p => allF consistentRaw p V) hRow hV hV
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and h₀ h₁) h₂) h₃) h₄) h₅

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MultipleChoiceMatchingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hgc := (polyPair (hX.comp polyReduce) (hW.comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX) hgc)
    (hcert _ (hW.comp polyAfterFrame))) (polyCheckRaw hX (hW.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- The encoding of a list whose entries have encodings of at most `B` bits. -/
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (L : List α) (B : ℕ)
    (h : ∀ a ∈ L, (bitEncode a).length ≤ B) :
    (bitEncode L).length ≤ L.length * (2 * B + 1) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    have ha := h a (by simp)
    have hL := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode L).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    nlinarith

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, a certificate made
of at most `|E|` triples of listed edges, with both endpoints of each paired with its class, is
at most `32 (|x| + 1)²` bits long. -/
private theorem length_certificate_le {x : List Bool} {i : MultipleChoiceMatchingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {c : Certificate}
    (hlen : c.1.length ≤ i.2.1.length) (hmem : ∀ m ∈ c.1, (m.2.1, m.2.2, m.1) ∈ i.2.1)
    (hV : c.2 = c.1.flatMap fun m => [(m.2.1, m.1), (m.2.2, m.1)]) :
    (bitEncode c).length ≤ 32 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨M, V⟩ := c
  dsimp only at hlen hmem hV
  subst hV
  obtain ⟨Np, r, rfl, hN, hr⟩ := decoded_pair_parts hx
  obtain ⟨Ep, Kp, rfl, hE, -⟩ := decoded_pair_parts hr
  have hEl : E.length ≤ Ep.length := decoded_list_length_le hE
  have hn : n.size ≤ Np.length + 1 := decodeNat_of_decode hN ▸ size_decodeNat_le Np
  -- The class of every listed edge has fewer bits than the raw edge list.
  have hsum : (E.map fun e => e.2.2.size + 1).sum ≤ Ep.length := by
    refine sum_le_of_decode _ (fun b e he => ?_) hE
    obtain ⟨u, v, c⟩ := e
    obtain ⟨U, r, rfl, -, hr⟩ := decoded_pair_parts he
    obtain ⟨V, C, rfl, -, hC⟩ := decoded_pair_parts hr
    have := decodeNat_of_decode hC ▸ size_decodeNat_le C
    simp only [List.length_append, length_delimit]
    omega
  have hcls : ∀ e ∈ E, e.2.2.size + 1 ≤ Ep.length := fun e he =>
    (List.le_sum_of_mem (List.mem_map_of_mem he)).trans hsum
  have hS : (delimit Np ++ (delimit Ep ++ Kp)).length =
      2 * Np.length + 1 + (2 * Ep.length + 1 + Kp.length) := by
    simp only [List.length_append, length_delimit]
  set S := (delimit Np ++ (delimit Ep ++ Kp)).length
  have hsize : ∀ m ∈ M, m.1.size ≤ S ∧ m.2.1.size ≤ S ∧ m.2.2.size ≤ S := by
    intro m hm
    have he := hmem m hm
    have hp : (m.2.1, m.2.2) ∈ edgeList (n, E, K) := List.mem_map_of_mem he
    obtain ⟨h₁, h₂, -⟩ := hw.2.1 _ hp
    have hc := hcls _ he
    have hs₁ := Nat.size_le_size h₁.le
    have hs₂ := Nat.size_le_size h₂.le
    dsimp only at hc hs₁ hs₂
    omega
  have hM₁ : (bitEncode M).length ≤ M.length * (2 * (5 * S + 2) + 1) := by
    refine length_encode_list_le M _ fun m hm => ?_
    obtain ⟨h₁, h₂, h₃⟩ := hsize m hm
    change (delimit (bitEncode m.1) ++ (delimit (bitEncode m.2.1) ++ bitEncode m.2.2)).length ≤ _
    simp only [List.length_append, length_delimit,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    omega
  have hV₁ : (bitEncode (M.flatMap fun m => [(m.2.1, m.1), (m.2.2, m.1)])).length ≤
      (M.flatMap fun m => [(m.2.1, m.1), (m.2.2, m.1)]).length * (2 * (3 * S + 1) + 1) := by
    refine length_encode_list_le _ _ fun p hp => ?_
    obtain ⟨m, hm, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨h₁, h₂, h₃⟩ := hsize m hm
    have hp' : p.1.size ≤ S ∧ p.2.size ≤ S := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨h₂, h₁⟩
      · exact ⟨h₃, h₁⟩
    change (delimit (bitEncode p.1) ++ bitEncode p.2).length ≤ _
    simp only [List.length_append, length_delimit,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    omega
  have hVl : ∀ L : List (ℕ × ℕ × ℕ),
      (L.flatMap fun m => [(m.2.1, m.1), (m.2.2, m.1)]).length = 2 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons m L ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
      omega
  have hML : M.length ≤ S := by omega
  have hMS := Nat.mul_le_mul_right S hML
  change (delimit (bitEncode M) ++ bitEncode (M.flatMap _)).length ≤ _
  rw [hVl] at hV₁
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **MULTIPLE CHOICE MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipleChoiceMatching_mem_NP :
    multipleChoiceMatchingDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨q, hq⟩ := polyReduce.length_bound
  refine ⟨Polynomial.C 30 * (q + 1) ^ 2 + Polynomial.C 33 * (Polynomial.X + 1) ^ 2, verify,
    polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MultipleChoiceMatchingInstance) x with
  | none => simp [multipleChoiceMatchingDec, hx, verify]
  | some i =>
    simp only [multipleChoiceMatchingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w₁, hl₁, hg⟩ := gc_complete hx ((wellFormed_iff i).mp hw).1
      obtain ⟨c, hc, -, hlen, hmem, hV⟩ := check_complete hw hf
      refine ⟨delimit w₁ ++ bitEncode c, ?_, ?_⟩
      · have hb := length_certificate_le hx hw hlen hmem hV
        have hr : ((reduce x).length + 1) ^ 2 ≤ (q.eval x.length + 1) ^ 2 :=
          Nat.pow_le_pow_left (by have := hq x; omega) 2
        have h₁ : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        linarith
      · simp [verify, hx, hg, checkRaw_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨-, hg⟩, hcd⟩, hchk⟩ := hv
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hcd
      rw [checkRaw_eq hx hc] at hchk
      have hK : 0 < i.2.2 := by
        have h := hchk
        simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1.1.1.1
      have hw : WellFormed i := (wellFormed_iff i).mpr ⟨gc_sound hx hg, hK⟩
      exact ⟨hw, check_sound hw hchk⟩

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching
