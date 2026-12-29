/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.DeriveFintype

/-!
# SAT reduces to 2-DIMENSIONAL CONSECUTIVE SETS

This module proves `satDec_polyManyOneRed_twoDimensionalConsecutiveSets`: SAT has a
polynomial-time many-one reduction to 2-DIMENSIONAL CONSECUTIVE SETS.

The reduction and proof below are derived here, starting from the SAT-to-3-COLOR reduction
`Cslib.Complexity.Karp.reduceCol` composed with `GraphColoring.Transducer.convF`. Given a loop-free
graph on `n` vertices with edge list `es`, `convF` outputs the binary encoding of a triple
`(n + 3 * |es|, gad n es, 3)` in which each original edge `(u, v)` at index `j` produces a
six-edge block whose first edge is `(u, c)` and sixth edge is `(c + 2, v)`, where `c = n + 3 * j`
is fresh for that edge.

Write `vtx x = 8 * x + 5` so that all graph vertices and fresh counters avoid the five anchor
symbols `0, 1, 2, 3, 4` and have binary encoding `[true, false, true] ++ encodeNat x` (valid even
at `x = 0`). The constructed instance has alphabet size `vtx (n + 3 * |es|)` and subsets:

* seven anchor subsets `[0, 1], [1, 2], [2, 3], [3, 4], [0, 1, 2], [1, 2, 3], [2, 3, 4]`, which
  force `|g 4 - g 0| = 4` in every feasible assignment `g`;
* for each edge `(u, v)` with fresh counter `c = n + 3 * j`, the five-element subset
  `[0, 4, vtx u, vtx c, vtx v]`, which forces `g (vtx u)` and `g (vtx v)` to be distinct values in
  the three-element open interval between `g 0` and `g 4`.

Conversely, a proper 3-coloring `f : ℕ → Fin 3` extends to a feasible assignment by setting
`g i = i` on anchors `i < 5`, `g (vtx u) = (f u).val + 1` on original vertices, and
`g (vtx c) = 4 - (f u).val - (f v).val` on each edge's fresh symbol.

On well-formed outputs of `convF ∘ reduceCol`, a single 21-state finite-state scan
(`extractSets`) extracts `[0, 4, vtx u, vtx c, vtx v]` from each six-edge gadget block, so the
entire map is polynomial-time by `StreamScan.polyScan` and `FrameLoop` composition.

For the underlying NP-hardness result of 2-DIMENSIONAL CONSECUTIVE SETS:
[M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness* (problem SR19)][garey1979computers] (not read; unverified);
[W. Lipski, Jr., *One more polynomial complete consecutive retrieval problem*
(pp. 91-93)][lipski1977consecutive] (not read; unverified).

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness* (problem SR19)][garey1979computers] (not read; unverified)
* [W. Lipski, Jr., *One more polynomial complete consecutive retrieval problem*
  (pp. 91-93)][lipski1977consecutive] (not read; unverified)
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSets

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (delimit_append)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness
  (gad gadget reduceCol_range convF_encodeE)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Transducer
  (convF isPolyTime_convF)

/-! ### Combinatorial construction and correctness -/

private def vtx (x : ℕ) : ℕ := 8 * x + 5

private def anchors : List (List ℕ) :=
  [[0, 1], [1, 2], [2, 3], [3, 4], [0, 1, 2], [1, 2, 3], [2, 3, 4]]

private def edgeSets : ℕ → List (ℕ × ℕ) → List (List ℕ)
  | _, [] => []
  | c, (u, v) :: es => [0, 4, vtx u, vtx c, vtx v] :: edgeSets (c + 3) es

private def target (n : ℕ) (es : List (ℕ × ℕ)) : TwoDimensionalConsecutiveSetsInstance :=
  (vtx (n + 3 * es.length), anchors ++ edgeSets n es)

private theorem edgeSets_wf {n : ℕ} :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c →
      (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      ∀ S ∈ edgeSets c es, S.Nodup ∧ ∀ x ∈ S, x < vtx (c + 3 * es.length)
  | [], _, _, _, _, hS => by simp [edgeSets] at hS
  | (u, v) :: es, c, hc, hb, S, hS => by
    have huv := hb (u, v) (by simp)
    simp only at huv
    simp only [edgeSets, List.mem_cons] at hS
    rcases hS with rfl | hS
    · refine ⟨?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_or, not_false_eq_true, and_true, vtx]
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
          ⟨by omega, by omega⟩, by omega⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp only [vtx, List.length_cons] <;> omega
    · obtain ⟨hnd, hlt⟩ := edgeSets_wf es (c + 3) (by omega)
        (fun e he => hb e (List.mem_cons_of_mem _ he)) S hS
      refine ⟨hnd, fun x hx => ?_⟩
      have := hlt x hx
      simp only [List.length_cons, vtx] at this ⊢
      omega

private theorem target_wellFormed {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (target n es) := by
  have ha5 : ∀ S ∈ anchors, S.Nodup ∧ ∀ x ∈ S, x < 5 := by decide
  intro S hS
  rcases List.mem_append.mp hS with hS | hS
  · obtain ⟨hnd, hlt⟩ := ha5 S hS
    exact ⟨hnd, fun x hx => by have := hlt x hx; dsimp only [target, vtx]; omega⟩
  · exact edgeSets_wf es n le_rfl hb S hS

private def extAssign (f : ℕ → Fin 3) : ℕ → List (ℕ × ℕ) → ℕ → ℕ
  | _, [] => fun x => if x < 5 then x else (f ((x - 5) / 8)).val + 1
  | c, (u, v) :: es => fun x =>
      if x = vtx c then 4 - (f u).val - (f v).val else extAssign f (c + 3) es x

private theorem extAssign_lt_five (f : ℕ → Fin 3) :
    ∀ (es : List (ℕ × ℕ)) (c x : ℕ), x < 5 → extAssign f c es x = x
  | [], _, x, hx => by simp [extAssign, hx]
  | (_, _) :: es, c, x, hx => by
    have hne : x ≠ vtx c := by unfold vtx; omega
    simp only [extAssign, hne, ite_false]
    exact extAssign_lt_five f es (c + 3) x hx

private theorem extAssign_vtx_lt (f : ℕ → Fin 3) :
    ∀ (es : List (ℕ × ℕ)) (c u : ℕ), u < c → extAssign f c es (vtx u) = (f u).val + 1
  | [], _, u, _ => by
    have h1 : ¬ 8 * u + 5 < 5 := by omega
    simp [extAssign, vtx, h1]
  | (_, _) :: es, c, u, hu => by
    have hne : vtx u ≠ vtx c := by unfold vtx; omega
    simp only [extAssign, hne, ite_false]
    exact extAssign_vtx_lt f es (c + 3) u (by omega)

private theorem edgeSets_mem_ne {n : ℕ} :
    ∀ (es : List (ℕ × ℕ)) (c k : ℕ), k < c → n ≤ k →
      (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      ∀ S ∈ edgeSets c es, ∀ x ∈ S, x ≠ vtx k
  | [], _, _, _, _, _, _, hS => by simp [edgeSets] at hS
  | (u, v) :: es, c, k, hkc, hnk, hb, S, hS => by
    have huv := hb (u, v) (by simp)
    simp only at huv
    simp only [edgeSets, List.mem_cons] at hS
    rcases hS with rfl | hS
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> unfold vtx <;> omega
    · exact edgeSets_mem_ne es (c + 3) k (by omega) hnk
        (fun e he => hb e (List.mem_cons_of_mem _ he)) S hS

private theorem extAssign_edgeSets {n : ℕ} (f : ℕ → Fin 3) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c →
      (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) → ColProper f es →
      ∀ S ∈ edgeSets c es,
        (∀ x ∈ S, ∀ y ∈ S, extAssign f c es x = extAssign f c es y → x = y) ∧
        ∃ l : ℕ, ∀ x ∈ S, l ≤ extAssign f c es x ∧ extAssign f c es x < l + S.length
  | [], _, _, _, _, _, hS => by simp [edgeSets] at hS
  | (u, v) :: es, c, hc, hb, hf, S, hS => by
    have huv := hb (u, v) (by simp)
    simp only at huv
    have hcol : (f u).val ≠ (f v).val := fun h => hf (u, v) (by simp) (Fin.ext h)
    have hfu : (f u).val < 3 := (f u).isLt
    have hfv : (f v).val < 3 := (f v).isLt
    simp only [edgeSets, List.mem_cons] at hS
    rcases hS with rfl | hS
    · have g0 : extAssign f c ((u, v) :: es) 0 = 0 := extAssign_lt_five f _ c 0 (by decide)
      have g4 : extAssign f c ((u, v) :: es) 4 = 4 := extAssign_lt_five f _ c 4 (by decide)
      have gu : extAssign f c ((u, v) :: es) (vtx u) = (f u).val + 1 :=
        extAssign_vtx_lt f _ c u (by omega)
      have gc : extAssign f c ((u, v) :: es) (vtx c) = 4 - (f u).val - (f v).val := by
        simp [extAssign]
      have gv : extAssign f c ((u, v) :: es) (vtx v) = (f v).val + 1 :=
        extAssign_vtx_lt f _ c v (by omega)
      refine ⟨?_, 0, ?_⟩
      · intro x hx y hy hxy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl | rfl <;>
          simp only [g0, g4, gu, gc, gv] at hxy <;> first | rfl | omega
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          simp only [g0, g4, gu, gc, gv, List.length_cons, List.length_nil] <;> omega
    · obtain ⟨hinj, l, hl⟩ := extAssign_edgeSets f es (c + 3) (by omega)
        (fun e he => hb e (List.mem_cons_of_mem _ he))
        (fun e he => hf e (List.mem_cons_of_mem _ he)) S hS
      have hne : ∀ x ∈ S, x ≠ vtx c := edgeSets_mem_ne es (c + 3) c (by omega) hc
        (fun e he => ⟨(hb e (List.mem_cons_of_mem _ he)).1,
          (hb e (List.mem_cons_of_mem _ he)).2.1⟩) S hS
      have heq : ∀ x ∈ S, extAssign f c ((u, v) :: es) x = extAssign f (c + 3) es x :=
        fun x hx => by simp [extAssign, hne x hx]
      refine ⟨fun x hx y hy hxy => hinj x hx y hy ?_, l, fun x hx => ?_⟩
      · rwa [← heq x hx, ← heq y hy]
      · rw [heq x hx]
        exact hl x hx

private theorem feasible_of_coloring {n : ℕ} {es : List (ℕ × ℕ)} {f : ℕ → Fin 3}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hf : ColProper f es) :
    TwoDimensionalConsecutiveSetsFeasible (target n es) := by
  have ha5 : ∀ S ∈ anchors, (∀ x ∈ S, x < 5) ∧ ∃ l < 5, ∀ x ∈ S, l ≤ x ∧ x < l + S.length := by
    decide
  refine ⟨extAssign f n es, fun S hS => ?_⟩
  rcases List.mem_append.mp hS with hS | hS
  · obtain ⟨hlt, l, -, hl⟩ := ha5 S hS
    refine ⟨fun x hx y hy hxy => ?_, l, fun x hx => ?_⟩
    · rwa [extAssign_lt_five f es n x (hlt x hx), extAssign_lt_five f es n y (hlt y hy)] at hxy
    · rw [extAssign_lt_five f es n x (hlt x hx)]
      exact hl x hx
  · exact extAssign_edgeSets f es n le_rfl hb hf S hS

private theorem mem_edgeSets_of_mem :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ) {e : ℕ × ℕ}, e ∈ es →
      ∃ d, [0, 4, vtx e.1, vtx d, vtx e.2] ∈ edgeSets c es
  | [], _, _, he => by simp at he
  | (u, v) :: es, c, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨c, by simp [edgeSets]⟩
    · obtain ⟨d, hd⟩ := mem_edgeSets_of_mem es (c + 3) he
      exact ⟨d, List.mem_cons_of_mem _ hd⟩

private theorem coloring_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : TwoDimensionalConsecutiveSetsFeasible (target n es)) :
    ∃ f : ℕ → Fin 3, ColProper f es := by
  obtain ⟨g, hg⟩ := h
  have step (a b : ℕ) (hS : [a, b] ∈ anchors) (hab : a ≠ b) :
      g a + 1 = g b ∨ g b + 1 = g a := by
    obtain ⟨hinj, l, hl⟩ := hg [a, b] (List.mem_append_left _ hS)
    have hne : g a ≠ g b := fun e => hab (hinj a (by simp) b (by simp) e)
    have ha := hl a (by simp)
    have hb' := hl b (by simp)
    simp only [List.length_cons, List.length_nil] at ha hb'
    omega
  have sep (a b c : ℕ) (hS : [a, b, c] ∈ anchors) (hac : a ≠ c) : g a ≠ g c := by
    obtain ⟨hinj, -⟩ := hg [a, b, c] (List.mem_append_left _ hS)
    exact fun e => hac (hinj a (by simp) c (by simp) e)
  have h01 := step 0 1 (by simp [anchors]) (by decide)
  have h12 := step 1 2 (by simp [anchors]) (by decide)
  have h23 := step 2 3 (by simp [anchors]) (by decide)
  have h34 := step 3 4 (by simp [anchors]) (by decide)
  have h02 := sep 0 1 2 (by simp [anchors]) (by decide)
  have h13 := sep 1 2 3 (by simp [anchors]) (by decide)
  have h24 := sep 2 3 4 (by simp [anchors]) (by decide)
  have h04 : g 4 = g 0 + 4 ∨ g 0 = g 4 + 4 := by omega
  let m := min (g 0) (g 4)
  have hm : (g 0 = m ∧ g 4 = m + 4) ∨ (g 0 = m + 4 ∧ g 4 = m) := by omega
  refine ⟨fun u => ⟨(g (vtx u) - (m + 1)) % 3, Nat.mod_lt _ (by decide)⟩, fun e he hcol => ?_⟩
  obtain ⟨hu, hv, huv⟩ := hb e he
  obtain ⟨d, hd⟩ := mem_edgeSets_of_mem es n he
  obtain ⟨hinj, l, hl⟩ := hg [0, 4, vtx e.1, vtx d, vtx e.2] (List.mem_append_right _ hd)
  have b0 := hl 0 (by simp)
  have b4 := hl 4 (by simp)
  have bu := hl (vtx e.1) (by simp)
  have bv := hl (vtx e.2) (by simp)
  simp only [List.length_cons, List.length_nil] at b0 b4 bu bv
  have hu0 : g (vtx e.1) ≠ g 0 := fun eq => by
    have := hinj (vtx e.1) (by simp) 0 (by simp) eq; unfold vtx at this; omega
  have hu4 : g (vtx e.1) ≠ g 4 := fun eq => by
    have := hinj (vtx e.1) (by simp) 4 (by simp) eq; unfold vtx at this; omega
  have hv0 : g (vtx e.2) ≠ g 0 := fun eq => by
    have := hinj (vtx e.2) (by simp) 0 (by simp) eq; unfold vtx at this; omega
  have hv4 : g (vtx e.2) ≠ g 4 := fun eq => by
    have := hinj (vtx e.2) (by simp) 4 (by simp) eq; unfold vtx at this; omega
  have huvg : g (vtx e.1) ≠ g (vtx e.2) := fun eq => by
    have := hinj (vtx e.1) (by simp) (vtx e.2) (by simp) eq; unfold vtx at this; omega
  have hmod : (g (vtx e.1) - (m + 1)) % 3 = (g (vtx e.2) - (m + 1)) % 3 := congrArg Fin.val hcol
  omega

/-! ### Finite-state scan from gadget edges to 5-element subsets -/

private theorem vtx_encode (x : ℕ) :
    [true, false, true] ++ encodeNat x = encodeNat (vtx x) := by
  rw [show vtx x = 2 * (2 * (2 * x + 1)) + 1 by unfold vtx; omega,
    Emit3.encodeNat_bit1, Emit3.encodeNat_bit0 _ (by omega), Emit3.encodeNat_bit1]
  rfl

private def dd (p : List Bool) : List Bool := p.flatMap fun b => [true, b]

private theorem dd_delimit_vtx (x : ℕ) :
    dd (delimit (encodeNat (vtx x))) =
      dd (dd [true, false, true]) ++ dd (dd (encodeNat x)) ++ [true, false] := by
  rw [← vtx_encode, Emit3.delimit_eq]
  simp only [dd, List.flatMap_append, List.append_assoc]
  rfl

private def hdr : List Bool := dd (delimit (encodeNat 0) ++ delimit (encodeNat 4))

private def vtxPre : List Bool := dd (dd [true, false, true])

private inductive ScanState
  | f0Init | f0AMOut | f0AMBit | f0APOut | f0APBit | f0BOut | f0BBit
  | skip (k : Fin 4) (inBit : Bool)
  | f5AMOut | f5AMBit | f5APOut | f5APBit | f5BOut | f5BBit
  deriving DecidableEq, Fintype

-- Reads groups of six framed pairs `[(u, c), _, _, _, _, (c + 2, v)]` as emitted by
-- `GraphColoring.Transducer.convF` and writes one framed 5-element list
-- `[0, 4, vtx u, vtx c, vtx v]` per group. Correct on well-formed encodings of `gad c es`.
private def extractStep : ScanState → Bool → ScanState × List Bool
  | .f0Init, true => (.f0AMBit, hdr ++ vtxPre)
  | .f0Init, false => (.skip 0 false, [])
  | .f0AMOut, true => (.f0AMBit, [])
  | .f0AMOut, false => (.skip 0 false, [])
  | .f0AMBit, true => (.f0APOut, [])
  | .f0AMBit, false => (.f0BOut, [true, false] ++ vtxPre)
  | .f0APOut, true => (.f0APBit, [])
  | .f0APOut, false => (.skip 0 false, [])
  | .f0APBit, b => (.f0AMOut, [true, true, true, b])
  | .f0BOut, true => (.f0BBit, [])
  | .f0BOut, false => (.skip 0 false, [true, false])
  | .f0BBit, b => (.f0BOut, [true, true, true, b])
  | .skip k true, _ => (.skip k false, [])
  | .skip k false, true => (.skip k true, [])
  | .skip k false, false => (if k = 3 then .f5AMOut else .skip (k + 1) false, [])
  | .f5AMOut, true => (.f5AMBit, [])
  | .f5AMOut, false => (.f0Init, [])
  | .f5AMBit, true => (.f5APOut, [])
  | .f5AMBit, false => (.f5BOut, vtxPre)
  | .f5APOut, true => (.f5APBit, [])
  | .f5APOut, false => (.f0Init, [])
  | .f5APBit, _ => (.f5AMOut, [])
  | .f5BOut, true => (.f5BBit, [])
  | .f5BOut, false => (.f0Init, [true, false, false])
  | .f5BBit, b => (.f5BOut, [true, true, true, b])

private def extractSets : List Bool → List Bool := scan extractStep (fun _ => []) .f0Init

private theorem ex_f0BOut (b r : List Bool) :
    scan extractStep (fun _ => []) .f0BOut (delimit b ++ r) =
      dd (dd b) ++ [true, false] ++ scan extractStep (fun _ => []) (.skip 0 false) r := by
  induction b with
  | nil => rfl
  | cons x bs ih =>
    simp only [delimit, List.cons_append, scan, extractStep, List.nil_append, ih, dd,
      List.flatMap_cons, List.append_assoc]

private theorem ex_f0AMOut (a b r : List Bool) :
    scan extractStep (fun _ => []) .f0AMOut (dd (delimit a) ++ (delimit b ++ r)) =
      dd (dd a) ++ [true, false] ++ vtxPre ++ dd (dd b) ++ [true, false] ++
        scan extractStep (fun _ => []) (.skip 0 false) r := by
  induction a with
  | nil =>
    simp only [delimit, dd, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, scan, extractStep, ex_f0BOut, List.append_assoc]
  | cons x as ih =>
    simp only [delimit, dd, List.flatMap_cons, List.cons_append, List.nil_append, scan,
      extractStep, List.append_assoc] at ih ⊢
    exact congrArg (fun l => true :: true :: true :: x :: l) ih

private theorem ex_f0Init (a b r : List Bool) :
    scan extractStep (fun _ => []) .f0Init (delimit (delimit a ++ b) ++ r) =
      hdr ++ vtxPre ++ dd (dd a) ++ [true, false] ++ vtxPre ++ dd (dd b) ++ [true, false] ++
        scan extractStep (fun _ => []) (.skip 0 false) r := by
  rw [delimit_append, List.append_assoc]
  change scan extractStep (fun _ => []) .f0Init (dd (delimit a) ++ (delimit b ++ r)) = _
  cases a with
  | nil =>
    simp only [delimit, dd, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, scan, extractStep, ex_f0BOut, List.append_assoc]
  | cons x as =>
    simp only [delimit, dd, List.flatMap_cons, List.cons_append, List.nil_append, scan,
      extractStep, List.append_assoc]
    have h := ex_f0AMOut as b r
    simp only [dd, List.append_assoc] at h
    rw [h]
    rfl

private theorem ex_skip (k : Fin 4) (p r : List Bool) :
    scan extractStep (fun _ => []) (.skip k false) (delimit p ++ r) =
      scan extractStep (fun _ => []) (if k = 3 then .f5AMOut else .skip (k + 1) false) r := by
  induction p with
  | nil => rfl
  | cons x ps ih =>
    simpa [delimit, scan, extractStep] using ih

private theorem ex_f5BOut (b r : List Bool) :
    scan extractStep (fun _ => []) .f5BOut (delimit b ++ r) =
      dd (dd b) ++ [true, false, false] ++ extractSets r := by
  induction b with
  | nil => rfl
  | cons x bs ih =>
    simp only [delimit, List.cons_append, scan, extractStep, List.nil_append, ih, dd,
      List.flatMap_cons, List.append_assoc]

private theorem ex_f5AMOut (a b r : List Bool) :
    scan extractStep (fun _ => []) .f5AMOut (delimit (delimit a ++ b) ++ r) =
      vtxPre ++ dd (dd b) ++ [true, false, false] ++ extractSets r := by
  rw [delimit_append, List.append_assoc]
  change scan extractStep (fun _ => []) .f5AMOut (dd (delimit a) ++ (delimit b ++ r)) = _
  induction a with
  | nil =>
    simp only [delimit, dd, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, scan, extractStep, ex_f5BOut, List.append_assoc]
  | cons x as ih =>
    simp only [delimit, dd, List.flatMap_cons, List.cons_append, List.nil_append, scan,
      extractStep, List.append_assoc] at ih ⊢
    exact ih

private theorem delimit_edgeSet (u c v : ℕ) :
    delimit (bitEncode ([0, 4, vtx u, vtx c, vtx v] : List ℕ)) =
      hdr ++ vtxPre ++ dd (dd (encodeNat u)) ++ [true, false] ++ vtxPre ++
        dd (dd (encodeNat c)) ++ [true, false] ++ vtxPre ++ dd (dd (encodeNat v)) ++
        [true, false, false] := by
  have he : bitEncode ([0, 4, vtx u, vtx c, vtx v] : List ℕ) =
      (delimit (encodeNat 0) ++ delimit (encodeNat 4)) ++
        delimit (encodeNat (vtx u)) ++ delimit (encodeNat (vtx c)) ++
        delimit (encodeNat (vtx v)) := by
    simp only [bitEncode_cons, BinaryNatEncoding.bitEncode_nat,
      show bitEncode ([] : List ℕ) = [] from rfl, List.append_nil, List.append_assoc]
  rw [he, Emit3.delimit_eq]
  simp only [List.flatMap_append]
  change hdr ++ dd (delimit (encodeNat (vtx u))) ++ dd (delimit (encodeNat (vtx c))) ++
    dd (delimit (encodeNat (vtx v))) ++ [false] = _
  rw [dd_delimit_vtx u, dd_delimit_vtx c, dd_delimit_vtx v]
  simp only [vtxPre, List.append_assoc]
  rfl

private theorem extractSets_gad :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ),
      extractSets (bitEncode (gad c es)) = bitEncode (edgeSets c es)
  | [], _ => rfl
  | (u, v) :: es, c => by
    have hsplit : bitEncode (gad c ((u, v) :: es)) =
        delimit (delimit (encodeNat u) ++ encodeNat c) ++
          (delimit (bitEncode (u, c + 1)) ++
          (delimit (bitEncode (c, c + 1)) ++
          (delimit (bitEncode (c + 2, c)) ++
          (delimit (bitEncode (c + 2, c + 1)) ++
          (delimit (delimit (encodeNat (c + 2)) ++ encodeNat v) ++
            bitEncode (gad (c + 3) es)))))) := by
      rw [gad, bitEncode_eq_flatMap (gadget u v c ++ _), List.flatMap_append,
        ← bitEncode_eq_flatMap, ← bitEncode_eq_flatMap]
      simp only [gadget, bitEncode_cons, show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl,
        List.append_nil, List.append_assoc]
      rfl
    rw [extractSets, hsplit, ex_f0Init, ex_skip 0]
    simp only [Fin.reduceEq, Fin.reduceAdd, ite_false]
    rw [ex_skip 1]
    simp only [Fin.reduceEq, Fin.reduceAdd, ite_false]
    rw [ex_skip 2]
    simp only [Fin.reduceEq, Fin.reduceAdd, ite_false]
    rw [ex_skip 3]
    simp only [ite_true]
    rw [ex_f5AMOut, extractSets_gad es (c + 3), edgeSets, bitEncode_cons, delimit_edgeSet]
    simp only [List.append_assoc]

/-! ### Full reduction on bit strings -/

-- Converts the triple encoding `(N, E, 3)` produced by `GraphColoring.Transducer.convF` into the
-- canonical encoding of `(vtx N, anchors ++ edgeSets)`. Correct on well-formed encodings of
-- `GraphColoring.Hardness.target n es`.
private def convertGraph (g : List Bool) : List Bool :=
  delimit ([true, false, true] ++ firstFrame g) ++
    (bitEncode anchors ++ extractSets (firstFrame (afterFrame g)))

private theorem polyConvertGraph : IsPolyTime convertGraph :=
  polyPack (polyAppend (polyConst [true, false, true]) polyFirstFrame)
    (polyAppend (polyConst (bitEncode anchors))
      ((polyAfterFrame.comp polyFirstFrame).comp (polyScan extractStep (fun _ => []) .f0Init)))

private theorem convertGraph_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (convF (encodeE n es)) = bitEncode (target n es) := by
  rw [convF_encodeE]
  unfold GraphColoring.Hardness.target target
  rw [show bitEncode ((n + 3 * es.length, gad n es, 3) :
        GraphColoring.GraphColoringInstance) =
      delimit (bitEncode (n + 3 * es.length)) ++ (delimit (bitEncode (gad n es)) ++
        bitEncode (3 : ℕ)) from rfl,
    show bitEncode ((vtx (n + 3 * es.length), anchors ++ edgeSets n es) :
        TwoDimensionalConsecutiveSetsInstance) =
      delimit (bitEncode (vtx (n + 3 * es.length))) ++ bitEncode (anchors ++ edgeSets n es) from
        rfl]
  simp only [BinaryNatEncoding.bitEncode_nat]
  rw [convertGraph, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit, vtx_encode,
    extractSets_gad, bitEncode_eq_flatMap (anchors ++ _), List.flatMap_append,
    ← bitEncode_eq_flatMap, ← bitEncode_eq_flatMap]

private theorem convertGraph_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      twoDimensionalConsecutiveSetsDec (convertGraph (convF (encodeE n es))) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [convertGraph_encode, Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    colorable_iff_exists_colProper hb]
  simp only [twoDimensionalConsecutiveSetsDec, bitDecode_bitEncode, decide_eq_true_eq,
    target_wellFormed hb, true_and]
  exact ⟨fun ⟨_, hf⟩ => feasible_of_coloring hb hf, coloring_of_feasible hb⟩

/-- **SAT reduces to 2-DIMENSIONAL CONSECUTIVE SETS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR19]; Lipski (1977). -/
public theorem satDec_polyManyOneRed_twoDimensionalConsecutiveSets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoDimensionalConsecutiveSetsDec := by
  refine ⟨convertGraph ∘ convF ∘ reduceCol,
    (isPolyTime_reduceCol.comp isPolyTime_convF).comp polyConvertGraph, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx]
  exact convertGraph_correct hb

end MetaMathlibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSets
