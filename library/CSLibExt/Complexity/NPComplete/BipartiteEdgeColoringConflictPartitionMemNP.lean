/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartitionDefs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# BIPARTITE EDGE COLORING WITH CONFLICT PARTITION belongs to NP

A certificate `w` for an instance `((n, es, K), labels)` packs two raw parts `delimit w₁ ++ w₂`:

* The verifier `verify` checks `(undelimit w).isSome`, so the outer self-delimiting frame around
  `w₁` must be complete. In particular, on an edgeless yes-instance the packed witness is `[false]`
  (`delimit [] ++ []`), while unframed inputs such as `[]` and `[true]` are rejected.
* `w₁` is a sparse `2`-coloring certificate for `(n, es, 2)` checked by
  `GraphColoring.Verification.gcCheck`. Passing `gcCheck` establishes that `es` is a simple edge
  list on `Fin n` (`EdgeColoring.WellFormed`, in particular `es.Nodup`) and that
  `edgeGraph n es` is `2`-colorable (`SimpleGraph.IsBipartite`), even when `n` is large.
* `w₂` encodes a list of edge records `((u, v), (lbl, col))` aligned position by position with
  `es` and `labels`, with each color `col < K`. Because `es.Nodup` holds from the first check,
  distinct positions correspond to distinct pairs `(u, v)`, so checking pairwise that distinct
  edges sharing an endpoint or a partition label receive distinct colors verifies feasibility.

All parts of the verifier are built in polynomial time from
`GraphColoring.Verification.isPolyTime_gcCheck`,
`Cslib.Complexity.PolynomialEncoding.FrameLoop` and
`Cslib.Complexity.PolynomialEncoding.StreamScan`. The problem definition and literature references
live in `CSLibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartitionDefs`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The edge-coloring check on decoded instances -/

-- A record `((u, v), (lbl, col))`: an edge `(u, v)`, its partition label `lbl`, and its color
-- `col`.
abbrev EdgeRec := (ℕ × ℕ) × (ℕ × ℕ)

/-- Two records pass when they carry the same ordered edge, or carry neither a shared endpoint nor
a shared partition label, or carry distinct colors. -/
private def pairOk (r s : EdgeRec) : Bool :=
  (decide (r.1.1 = s.1.1) && decide (r.1.2 = s.1.2)) ||
  !(decide (r.1.1 = s.1.1) || decide (r.1.1 = s.1.2) ||
    decide (r.1.2 = s.1.1) || decide (r.1.2 = s.1.2) ||
    decide (r.2.1 = s.2.1)) ||
  !decide (r.2.2 = s.2.2)

/-- The edge-coloring and conflict-partition check on decoded data. -/
private def checkColoring (i : BipartiteEdgeColoringConflictPartitionInstance)
    (rs : List EdgeRec) : Bool :=
  decide (0 < i.1.2.2) &&
  (decide (i.1.2.1.length = rs.length) &&
    (i.1.2.1.zip rs).all fun p => decide (p.1.1 = p.2.1.1) && decide (p.1.2 = p.2.1.2)) &&
  (decide (i.2.length = rs.length) &&
    (i.2.zip rs).all fun p => decide (p.1 = p.2.2.1)) &&
  rs.all (fun r => decide (r.2.2 < i.1.2.2)) &&
  rs.all fun r => rs.all fun s => pairOk r s

private theorem getElem_of_zip_all {α β : Type} (P : α → β → Prop) [∀ a b, Decidable (P a b)]
    {xs : List α} {ys : List β} (hlen : xs.length = ys.length)
    (h : (xs.zip ys).all (fun p => decide (P p.1 p.2)) = true) {a : ℕ} (ha : a < xs.length) :
    P xs[a] ys[a] := by
  have hmem : (xs[a], ys[a]'(hlen ▸ ha)) ∈ xs.zip ys := by
    rw [List.mem_iff_getElem]
    exact ⟨a, by simp [← hlen, ha], by simp⟩
  have := (List.all_eq_true.mp h) _ hmem
  simpa using this

/-- **Soundness of the edge-coloring check.** Given a simple bipartite graph on `Fin n`, a passing
record list gives full well-formedness and a feasible conflict-free edge coloring. -/
private theorem checkColoring_sound {i : BipartiteEdgeColoringConflictPartitionInstance}
    {rs : List EdgeRec} (hw1 : EdgeColoring.WellFormed i.1)
    (hbip : (Cslib.Complexity.Karp.edgeGraph i.1.1 i.1.2.1).IsBipartite)
    (h : checkColoring i rs = true) :
    WellFormed i ∧ BipartiteEdgeColoringConflictPartitionFeasible i := by
  obtain ⟨⟨n, es, K⟩, labels⟩ := i
  simp only [checkColoring, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hK, ⟨hElen, hEzip⟩⟩, ⟨hLlen, hLzip⟩⟩, hbound⟩, hpair⟩ := h
  have hEeq : ∀ a (ha : a < es.length), es[a] = (rs[a]'(hElen ▸ ha)).1 := by
    intro a ha
    have := getElem_of_zip_all (fun e (r : EdgeRec) => e.1 = r.1.1 ∧ e.2 = r.1.2) hElen
      (by simpa [Bool.and_eq_true] using hEzip) ha
    exact Prod.ext this.1 this.2
  have hLeq : ∀ a (ha : a < labels.length), labels[a] = (rs[a]'(hLlen ▸ ha)).2.1 := by
    intro a ha
    exact getElem_of_zip_all (fun l (r : EdgeRec) => l = r.2.1) hLlen hLzip ha
  refine ⟨⟨hw1, hbip, hLlen.trans hElen.symm, hK⟩, rs.map (fun r => r.2.2), ?_, ?_, ?_⟩
  · simp [hElen]
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    simpa using List.all_eq_true.mp hbound r hr
  · intro a ha b hb hab hconf
    have ha' : a < rs.length := hElen ▸ ha
    have hb' : b < rs.length := hElen ▸ hb
    have haL : a < labels.length := hLlen ▸ ha'
    have hbL : b < labels.length := hLlen ▸ hb'
    have hne : es[a] ≠ es[b] := fun heq => hab ((hw1.1.getElem_inj_iff).mp heq)
    have hrne : rs[a].1 ≠ rs[b].1 := by rwa [← hEeq a ha, ← hEeq b hb]
    have hok := List.all_eq_true.mp (List.all_eq_true.mp hpair rs[a] (List.getElem_mem ha'))
      rs[b] (List.getElem_mem hb')
    have hgetEa : es.getD a (0, 0) = rs[a].1 := by rw [List.getD_eq_getElem _ _ ha, hEeq a ha]
    have hgetEb : es.getD b (0, 0) = rs[b].1 := by rw [List.getD_eq_getElem _ _ hb, hEeq b hb]
    have hgetLa : labels.getD a 0 = rs[a].2.1 := by rw [List.getD_eq_getElem _ _ haL, hLeq a haL]
    have hgetLb : labels.getD b 0 = rs[b].2.1 := by rw [List.getD_eq_getElem _ _ hbL, hLeq b hbL]
    have hgetCa : (rs.map fun r => r.2.2).getD a 0 = rs[a].2.2 := by
      rw [List.getD_eq_getElem _ _ (by simp [ha'])]
      simp
    have hgetCb : (rs.map fun r => r.2.2).getD b 0 = rs[b].2.2 := by
      rw [List.getD_eq_getElem _ _ (by simp [hb'])]
      simp
    rw [hgetEa, hgetEb, hgetLa, hgetLb] at hconf
    rw [hgetCa, hgetCb]
    simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_eq_false_eq_eq_false_and_eq_false] at hok
    rcases hok with (⟨h1, h2⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩) | hcol
    · exact absurd (Prod.ext h1 h2) hrne
    · rcases hconf with hc | hc | hc | hc | hc
      · exact absurd hc h1
      · exact absurd hc h2
      · exact absurd hc h3
      · exact absurd hc h4
      · exact absurd hc h5
    · exact hcol

/-- The record list built from an edge list, partition labels and a coloring. -/
private def recsOf (es : List (ℕ × ℕ)) (labels coloring : List ℕ) : List EdgeRec :=
  es.zip (labels.zip coloring)

private theorem length_recsOf {es : List (ℕ × ℕ)} {labels coloring : List ℕ}
    (hL : labels.length = es.length) (hC : coloring.length = es.length) :
    (recsOf es labels coloring).length = es.length := by
  simp [recsOf, hL, hC]

private theorem getElem_recsOf {es : List (ℕ × ℕ)} {labels coloring : List ℕ}
    (hL : labels.length = es.length) (hC : coloring.length = es.length)
    {a : ℕ} (ha : a < es.length) :
    (recsOf es labels coloring)[a]'(by rw [length_recsOf hL hC]; exact ha) =
      (es[a], (labels[a]'(hL ▸ ha), coloring[a]'(hC ▸ ha))) := by
  simp [recsOf]

/-- **Completeness of the edge-coloring check.** A well-formed feasible instance passes
`checkColoring` on `recsOf es labels coloring`. -/
private theorem checkColoring_complete {i : BipartiteEdgeColoringConflictPartitionInstance}
    (hw : WellFormed i) {coloring : List ℕ}
    (hClen : coloring.length = i.1.2.1.length) (hCbound : ∀ c ∈ coloring, c < i.1.2.2)
    (hCconf : ∀ a < i.1.2.1.length, ∀ b < i.1.2.1.length, a ≠ b →
      ((i.1.2.1.getD a (0, 0)).1 = (i.1.2.1.getD b (0, 0)).1 ∨
        (i.1.2.1.getD a (0, 0)).1 = (i.1.2.1.getD b (0, 0)).2 ∨
        (i.1.2.1.getD a (0, 0)).2 = (i.1.2.1.getD b (0, 0)).1 ∨
        (i.1.2.1.getD a (0, 0)).2 = (i.1.2.1.getD b (0, 0)).2 ∨
        i.2.getD a 0 = i.2.getD b 0) →
      coloring.getD a 0 ≠ coloring.getD b 0) :
    checkColoring i (recsOf i.1.2.1 i.2 coloring) = true := by
  obtain ⟨⟨n, es, K⟩, labels⟩ := i
  obtain ⟨-, -, hLlen, hK⟩ := hw
  dsimp only at hClen hCbound hCconf hLlen hK ⊢
  set rs := recsOf es labels coloring
  have hrsLen : rs.length = es.length := length_recsOf hLlen hClen
  simp only [checkColoring, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hK, ⟨hrsLen.symm, ?_⟩⟩, ⟨hLlen.trans hrsLen.symm, ?_⟩⟩, ?_⟩, ?_⟩
  · intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    have haE : a < es.length := by simp [hrsLen] at ha; omega
    simp [rs, getElem_recsOf hLlen hClen haE]
  · intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    have haE : a < es.length := by simp [hLlen, hrsLen] at ha; omega
    simp [rs, getElem_recsOf hLlen hClen haE]
  · intro r hr
    rw [List.mem_iff_getElem] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    have haE : a < es.length := hrsLen ▸ ha
    rw [getElem_recsOf hLlen hClen haE]
    exact hCbound _ (List.getElem_mem (hClen ▸ haE))
  · intro r hr s hs
    rw [List.mem_iff_getElem] at hr hs
    obtain ⟨a, ha, rfl⟩ := hr
    obtain ⟨b, hb, rfl⟩ := hs
    have haE : a < es.length := hrsLen ▸ ha
    have hbE : b < es.length := hrsLen ▸ hb
    rw [getElem_recsOf hLlen hClen haE, getElem_recsOf hLlen hClen hbE]
    by_cases hab : a = b
    · subst hab; simp [pairOk]
    · simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_eq_false_eq_eq_false_and_eq_false]
      by_cases hconf :
          es[a].1 = es[b].1 ∨ es[a].1 = es[b].2 ∨ es[a].2 = es[b].1 ∨ es[a].2 = es[b].2 ∨
            labels[a]'(hLlen ▸ haE) = labels[b]'(hLlen ▸ hbE)
      · right
        have hc := hCconf a haE b hbE hab (by
          simpa only [List.getD_eq_getElem _ _ haE, List.getD_eq_getElem _ _ hbE,
            List.getD_eq_getElem _ _ (hLlen ▸ haE), List.getD_eq_getElem _ _ (hLlen ▸ hbE)]
            using hconf)
        simpa only [List.getD_eq_getElem _ _ (hClen ▸ haE),
          List.getD_eq_getElem _ _ (hClen ▸ hbE)] using hc
      · left; right
        push Not at hconf
        exact ⟨⟨⟨⟨hconf.1, hconf.2.1⟩, hconf.2.2.1⟩, hconf.2.2.2.1⟩, hconf.2.2.2.2⟩

/-! ### The verifier on raw bit strings -/

-- Raw encoding of the 2-coloring instance `(n, es, 2)` extracted from an instance bit string.
def graph2 (x : List Bool) : List Bool :=
  delimit (firstFrame (firstFrame x)) ++
    (delimit (firstFrame (afterFrame (firstFrame x))) ++ bitEncode (2 : ℕ))

def edgeEqRaw (_ e r : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame (firstFrame r))) &&
  decide (decodeNat (afterFrame e) = decodeNat (afterFrame (firstFrame r)))

def labelEqRaw (_ l r : List Bool) : Bool :=
  decide (decodeNat l = decodeNat (firstFrame (afterFrame r)))

def colorLtRaw (k r : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame r)) < decodeNat k)

def pairOkRaw (r s : List Bool) : Bool :=
  (decide (decodeNat (firstFrame (firstFrame r)) = decodeNat (firstFrame (firstFrame s))) &&
   decide (decodeNat (afterFrame (firstFrame r)) = decodeNat (afterFrame (firstFrame s)))) ||
  !(decide (decodeNat (firstFrame (firstFrame r)) = decodeNat (firstFrame (firstFrame s))) ||
    decide (decodeNat (firstFrame (firstFrame r)) = decodeNat (afterFrame (firstFrame s))) ||
    decide (decodeNat (afterFrame (firstFrame r)) = decodeNat (firstFrame (firstFrame s))) ||
    decide (decodeNat (afterFrame (firstFrame r)) = decodeNat (afterFrame (firstFrame s))) ||
    decide (decodeNat (firstFrame (afterFrame r)) = decodeNat (firstFrame (afterFrame s)))) ||
  !decide (decodeNat (afterFrame (afterFrame r)) = decodeNat (afterFrame (afterFrame s)))

def checkColoringRaw (x w₂ : List Bool) : Bool :=
  !(afterFrame (afterFrame (firstFrame x))).isEmpty &&
  all2 edgeEqRaw [] (firstFrame (afterFrame (firstFrame x))) w₂ &&
  all2 labelEqRaw [] (afterFrame x) w₂ &&
  allF colorLtRaw (afterFrame (afterFrame (firstFrame x))) w₂ &&
  allF (fun w r => allF pairOkRaw r w) w₂ w₂

-- The verifier. Given an instance bit string `q.1` and a certificate bit string `q.2`, accepts when
-- `q.1` decodes as an instance, `q.2` begins with a complete self-delimiting frame
-- (`(undelimit q.2).isSome`, packing `delimit w₁ ++ w₂`), `w₂ = afterFrame q.2` decodes as a list
-- of edge records, `w₁ = firstFrame q.2` passes `GraphColoring.Verification.gcCheck` on
-- `(n, es, 2)`, and `w₂` passes the conflict-partition edge-coloring check on `q.1`.
def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BipartiteEdgeColoringConflictPartitionInstance) q.1).isSome &&
  (undelimit q.2).isSome &&
  (bitDecode (α := List EdgeRec) (afterFrame q.2)).isSome &&
  GraphColoring.Verification.gcCheck (graph2 q.1) (firstFrame q.2) &&
  checkColoringRaw q.1 (afterFrame q.2)

/-! ### Relating the raw verifier to decoded data -/

private theorem bitDecode_graph2 {x : List Bool}
    {i : BipartiteEdgeColoringConflictPartitionInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (graph2 x) =
      some (i.1.1, i.1.2.1, 2) := by
  obtain ⟨⟨n, es, K⟩, labels⟩ := i
  obtain ⟨hinst, -⟩ := decode_pair_fields hx
  obtain ⟨hN, hEK⟩ := decode_pair_fields hinst
  obtain ⟨hE, -⟩ := decode_pair_fields hEK
  have h2 : bitDecode (α := ℕ) (bitEncode (2 : ℕ)) = some 2 := bitDecode_bitEncode 2
  simp only [graph2, bitDecode, BitstringEncoding.toEncoding, undelimit_delimit] at hN hE h2 ⊢
  simp only [hN, hE, h2]

private theorem pairOkRaw_eq {r s : List Bool} {a b : EdgeRec}
    (hr : bitDecode r = some a) (hs : bitDecode s = some b) :
    pairOkRaw r s = pairOk a b := by
  obtain ⟨⟨ru, rv⟩, ⟨rl, rc⟩⟩ := a
  obtain ⟨⟨su, sv⟩, ⟨sl, sc⟩⟩ := b
  obtain ⟨hr1, hr2⟩ := decode_pair_fields hr
  obtain ⟨hru, hrv⟩ := decode_pair_fields hr1
  obtain ⟨hrl, hrc⟩ := decode_pair_fields hr2
  obtain ⟨hs1, hs2⟩ := decode_pair_fields hs
  obtain ⟨hsu, hsv⟩ := decode_pair_fields hs1
  obtain ⟨hsl, hsc⟩ := decode_pair_fields hs2
  simp only [pairOkRaw, pairOk, Option.some.inj hru, Option.some.inj hrv, Option.some.inj hrl,
    Option.some.inj hrc, Option.some.inj hsu, Option.some.inj hsv, Option.some.inj hsl,
    Option.some.inj hsc]

private theorem checkColoringRaw_eq {x w₂ : List Bool}
    {i : BipartiteEdgeColoringConflictPartitionInstance} {rs : List EdgeRec}
    (hx : bitDecode x = some i) (hw₂ : bitDecode w₂ = some rs) :
    checkColoringRaw x w₂ = checkColoring i rs := by
  obtain ⟨⟨n, es, K⟩, labels⟩ := i
  obtain ⟨hinst, hL⟩ := decode_pair_fields hx
  obtain ⟨-, hEK⟩ := decode_pair_fields hinst
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  have eK : decodeNat (afterFrame (afterFrame (firstFrame x))) = K := Option.some.inj hK
  have hKpos : (!(afterFrame (afterFrame (firstFrame x))).isEmpty) = decide (0 < K) := by
    rw [← eK, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
  simp only [checkColoringRaw, checkColoring]
  rw [hKpos,
    all2_decode (Q := fun e r => decide (e.1 = r.1.1) && decide (e.2 = r.1.2)) hE hw₂
      (fun eb rb e r heb hrb => by
        obtain ⟨eu, ev⟩ := e
        obtain ⟨⟨ru, rv⟩, ⟨rl, rc⟩⟩ := r
        obtain ⟨heu, hev⟩ := decode_pair_fields heb
        obtain ⟨hr1, -⟩ := decode_pair_fields hrb
        obtain ⟨hru, hrv⟩ := decode_pair_fields hr1
        simp only [edgeEqRaw, Option.some.inj heu, Option.some.inj hev,
          Option.some.inj hru, Option.some.inj hrv]),
    all2_decode (Q := fun l r => decide (l = r.2.1)) hL hw₂
      (fun lb rb l r hlb hrb => by
        obtain ⟨⟨ru, rv⟩, ⟨rl, rc⟩⟩ := r
        obtain ⟨-, hr2⟩ := decode_pair_fields hrb
        obtain ⟨hrl, -⟩ := decode_pair_fields hr2
        simp only [labelEqRaw, Option.some.inj hlb, Option.some.inj hrl]),
    allF_decode (Q := fun r => decide (r.2.2 < K)) hw₂
      (fun rb r hrb => by
        obtain ⟨⟨ru, rv⟩, ⟨rl, rc⟩⟩ := r
        obtain ⟨-, hr2⟩ := decode_pair_fields hrb
        obtain ⟨-, hrc⟩ := decode_pair_fields hr2
        simp only [colorLtRaw, Option.some.inj hrc, eK]),
    allF_decode (Q := fun r => rs.all fun s => pairOk r s) hw₂
      (fun rb r hrb => by
        rw [allF_decode (Q := fun s => pairOk r s) hw₂ (fun sb s hsb => pairOkRaw_eq hrb hsb)])]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckColoringRaw {X W₂ : List Bool → List Bool}
    (hX : IsPolyTime X) (hW₂ : IsPolyTime W₂) :
    IsPolyTime fun s => checkColoringRaw (X s) (W₂ s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEarg : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hRarg : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  have hEdge : IsPolyTime fun s =>
      edgeEqRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and
      (polyNatEq (hEarg.comp hF) ((hRarg.comp hF).comp hF))
      (polyNatEq (hEarg.comp hA) ((hRarg.comp hF).comp hA))
  have hLabel : IsPolyTime fun s =>
      labelEqRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq hEarg ((hRarg.comp hA).comp hF)
  have hColorLt : IsPolyTime fun s => colorLtRaw (firstFrame s) (afterFrame s) :=
    polyNatLt ((hA.comp hA).comp hA) hF
  have hru := (hF.comp hF).comp hF
  have hrv := (hF.comp hF).comp hA
  have hrl := (hF.comp hA).comp hF
  have hrc := (hF.comp hA).comp hA
  have hsu := (hA.comp hF).comp hF
  have hsv := (hA.comp hF).comp hA
  have hsl := (hA.comp hA).comp hF
  have hsc := (hA.comp hA).comp hA
  have hPairOk : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.or
        (combine Bool.and (polyNatEq hru hsu) (polyNatEq hrv hsv))
        (polyNotB (combine Bool.or
          (combine Bool.or
            (combine Bool.or
              (combine Bool.or (polyNatEq hru hsu) (polyNatEq hru hsv))
              (polyNatEq hrv hsu))
            (polyNatEq hrv hsv))
          (polyNatEq hrl hsl))))
      (polyNotB (polyNatEq hrc hsc))
  have hRow : IsPolyTime fun s => allF pairOkRaw (afterFrame s) (firstFrame s) :=
    polyAllF hPairOk hA hF
  have hInst := hX.comp hF
  have hE := (hInst.comp hA).comp hF
  have hK := (hInst.comp hA).comp hA
  have hL := hX.comp hA
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (polyNotB (hK.comp polyIsEmpty))
          (polyAll2 hEdge (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hE hW₂))
        (polyAll2 hLabel (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hL hW₂))
      (polyAllF hColorLt hK hW₂))
    (polyAllF (P := fun w r => allF pairOkRaw r w) hRow hW₂ hW₂)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hW₁ := hW.comp polyFirstFrame
  have hW₂ := hW.comp polyAfterFrame
  have hG2 : IsPolyTime fun s => graph2 (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits
      (firstFrame s)) :=
    polyPack ((hX.comp polyFirstFrame).comp polyFirstFrame)
      (polyPack (((hX.comp polyFirstFrame).comp polyAfterFrame).comp polyFirstFrame)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (bitEncode (2 : ℕ))))
  have hGC : IsPolyTime fun s =>
      GraphColoring.Verification.gcCheck
        (graph2 (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (firstFrame s)))
        (firstFrame (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (afterFrame s))) :=
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hG2 hW₁).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hInst : PolyDecodable BipartiteEdgeColoringConflictPartitionInstance :=
    polyDecodable_prod
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
          polyDecodable_nat))
      (polyDecodable_list polyDecodable_nat)
  have hRecs : PolyDecodable (List EdgeRec) :=
    polyDecodable_list
      (polyDecodable_prod
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and (hInst _ hX)
          (hW.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyUndelimitIsSome))
        (hRecs _ hW₂))
      hGC)
    (polyCheckColoringRaw hX hW₂)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_graph2_le (x : List Bool) : (graph2 x).length ≤ x.length + 4 := by
  have h₁ := length_frames x
  have h₂ := length_frames (firstFrame x)
  have h₃ := length_frames (afterFrame (firstFrame x))
  have h2 : (bitEncode (2 : ℕ)).length = 2 := by decide
  simp only [graph2, List.length_append, length_delimit, h2]
  omega

private theorem mem_nat_size_le_of_decode {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) {a : ℕ} (ha : a ∈ as) :
    a.size ≤ x.length + 1 := by
  have hsum : (as.map fun m : ℕ => m.size - 1).sum ≤ x.length :=
    sum_le_of_decode (fun m : ℕ => m.size - 1) (fun b m hb => by
      have hm : decodeNat b = m := Option.some.inj hb
      have hsize : (decodeNat b).size ≤ b.length + 1 := by
        rw [← BinaryNatEncoding.length_encodeNat,
          ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
        exact Cslib.Complexity.FramedCNF.length_normalizeNat_le b
      rw [← hm]
      omega) h
  have hle : a.size - 1 ≤ (as.map fun m : ℕ => m.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem ha)
  omega

private theorem length_bitEncode_recs_le (rs : List EdgeRec) (M : ℕ)
    (h : ∀ r ∈ rs, r.1.1.size ≤ M ∧ r.1.2.size ≤ M ∧ r.2.1.size ≤ M ∧ r.2.2.size ≤ M) :
    (bitEncode rs).length ≤ rs.length * (18 * M + 9) := by
  induction rs with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih fun s hs => h s (by simp [hs])
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit,
      BinaryNatEncoding.bitEncode_pair_nat_length, List.length_cons, Nat.add_mul]
    omega

/-- **BIPARTITE EDGE COLORING WITH CONFLICT PARTITION belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem bipartiteEdgeColoringConflictPartition_mem_NP :
    bipartiteEdgeColoringConflictPartitionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 760 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BipartiteEdgeColoringConflictPartitionInstance) x with
  | none =>
    simp [bipartiteEdgeColoringConflictPartitionDec, hx, verify]
  | some i =>
    simp only [bipartiteEdgeColoringConflictPartitionDec, hx, decide_eq_true_eq]
    obtain ⟨⟨n, es, K⟩, labels⟩ := i
    have hg2 : bitDecode (α := GraphColoring.GraphColoringInstance) (graph2 x) =
        some (n, es, 2) := bitDecode_graph2 hx
    constructor
    · rintro ⟨hw, coloring, hClen, hCbound, hCconf⟩
      have hgcDec : GraphColoring.graphColoringDec (graph2 x) = true := by
        simp only [GraphColoring.graphColoringDec, hg2, decide_eq_true_eq]
        exact ⟨hw.1, hw.2.1⟩
      obtain ⟨w₁, hw₁Len, hw₁Ok⟩ :=
        (GraphColoring.Verification.graphColoringDec_iff (graph2 x)).mp hgcDec
      rw [GraphColoring.Verification.eval_witnessBound] at hw₁Len
      let rs := recsOf es labels coloring
      let w₂ := bitEncode rs
      refine ⟨delimit w₁ ++ w₂, ?_, ?_⟩
      · obtain ⟨instP, Lp, hxeq, hinstP, hLp⟩ :=
          Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
        obtain ⟨Np, EKP, hinstEq, hNp, hEKP⟩ :=
          Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hinstP
        obtain ⟨Ep, Kp, hEKEq, hEp, hKp⟩ :=
          Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hEKP
        have hlenX : Np.length ≤ x.length ∧ Ep.length ≤ x.length ∧
            Kp.length ≤ x.length ∧ Lp.length ≤ x.length := by
          subst hxeq hinstEq hEKEq
          simp only [List.length_append, length_delimit]
          omega
        have hNsize : n.size ≤ x.length + 1 := by
          have he : decodeNat Np = n := Option.some.inj hNp
          rw [← he, ← BinaryNatEncoding.length_encodeNat,
            ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
          exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le Np).trans (by omega)
        have hKsize : K.size ≤ x.length + 1 := by
          have he : decodeNat Kp = K := Option.some.inj hKp
          rw [← he, ← BinaryNatEncoding.length_encodeNat,
            ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
          exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le Kp).trans (by omega)
        have hesLen : es.length ≤ x.length :=
          (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp).trans hlenX.2.1
        have hrsLen : rs.length = es.length := length_recsOf hw.2.2.1 hClen
        have hrecSize : ∀ r ∈ rs,
            r.1.1.size ≤ x.length + 1 ∧ r.1.2.size ≤ x.length + 1 ∧
            r.2.1.size ≤ x.length + 1 ∧ r.2.2.size ≤ x.length + 1 := by
          intro r hr
          rw [List.mem_iff_getElem] at hr
          obtain ⟨a, ha, rfl⟩ := hr
          have haE : a < es.length := hrsLen ▸ ha
          rw [getElem_recsOf hw.2.2.1 hClen haE]
          have heMem := hw.1.2 _ (List.getElem_mem haE)
          have hlMem := mem_nat_size_le_of_decode hLp (List.getElem_mem (hw.2.2.1 ▸ haE))
          have hcMem := hCbound _ (List.getElem_mem (hClen ▸ haE))
          exact ⟨(Nat.size_le_size heMem.1.le).trans hNsize,
            (Nat.size_le_size heMem.2.1.le).trans hNsize,
            hlMem.trans (by omega),
            (Nat.size_le_size hcMem.le).trans hKsize⟩
        have hw₂Len : w₂.length ≤ x.length * (18 * (x.length + 1) + 9) := by
          have := length_bitEncode_recs_le rs (x.length + 1) hrecSize
          rw [hrsLen] at this
          exact this.trans (Nat.mul_le_mul_right _ hesLen)
        have hg2Len := length_graph2_le x
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · simp only [verify, hx, Option.isSome_some, undelimit_delimit, firstFrame_delimit,
          afterFrame_delimit, w₂, bitDecode_bitEncode, hw₁Ok, Bool.true_and]
        rw [checkColoringRaw_eq hx (bitDecode_bitEncode rs)]
        exact checkColoring_complete hw hClen hCbound hCconf
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨-, hdec⟩, hgc⟩, hcol⟩ := hv
      obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp hdec
      have hgcDec : GraphColoring.graphColoringDec (graph2 x) = true := by
        cases hcs : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
        | none => simp [GraphColoring.Verification.gcCheck, hg2, hcs] at hgc
        | some cs =>
          have hok : GraphColoring.Verification.ok n 2 es cs = true := by
            simpa [GraphColoring.Verification.gcCheck, hg2, hcs] using hgc
          simpa [GraphColoring.graphColoringDec, hg2] using GraphColoring.Verification.sound hok
      simp only [GraphColoring.graphColoringDec, hg2, decide_eq_true_eq] at hgcDec
      rw [checkColoringRaw_eq hx hrs] at hcol
      exact checkColoring_sound hgcDec.1 hgcDec.2 hcol

end MetaMathlibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartition
