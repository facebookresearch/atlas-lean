/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EvenLengthPathDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.EvenLengthPath.Internal.Construction
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.FinCases

/-!
# NP-hardness of directed EVEN LENGTH PATH

This module proves
`MetaMathlibExt.Complexity.NPComplete.EvenLengthPath.satDec_polyManyOneRed_evenLengthPath`:
SAT polynomial-time many-one reduces to the directed EVEN LENGTH PATH problem
(`evenLengthPathDec`).

## Proof outline

The reduction composes `Cslib.Complexity.Karp.reduceCol` (from `ColorComplete.lean`, which maps
every bit string to a unary graph encoding `encodeE n es` with `n ≥ 3`, `es.length ≥ 3`, and
loopless in-bounds edges) with a direct polynomial-time reduction `reduceFromCol` from 3-COLOR to
directed EVEN LENGTH PATH using the construction and backward soundness in
`CSLibExt.Complexity.NPComplete.EvenLengthPath.Internal.Construction`:

1. **Bipartite parity bridge.** Every vertex carries a bipartition bit `tagColor`, with `W` on the
   `true` side and `Z` on the `false` side. Every arc flips `tagColor` except the unique bridge
   arc `X → Y` (both `false`). Hence a simple `W → Z` path has even length if and only if it uses
   `X → Y` once, splitting into two vertex-disjoint simple paths `W ⇝ X` and `Y ⇝ Z`.
2. **Switch chain and 3-COLOR grid.** Each edge uses nine bipartite 8-internal-vertex switches (an
   analogue of the switch in Fortune, Hopcroft, and Wyllie 1978, Cornell TR 78-342, Lemmas 2 and 3,
   pp. 6-8). Forward completeness (`fwdP1`, `fwdP2`) turns any proper 3-coloring into a feasible
   even-length path, matching `colProper_of_feasible` from `Internal.Construction`.
3. **Polynomial-time encoding.** A 9-stack `Bool` `TM2` component (`GridMachine`) emits
   `(flags, u, j, u, j)` records for every `(u, j)` cell in cubic time, and finite-state scans
   (`StreamScan.polyScan`) expand each arc template directly into canonical delimited binary
   `EvenLengthPathInstance` arc records.

Rather than reducing through DIRECTED SUBGRAPH HOMEOMORPHISM as in LaPaugh and Papadimitriou (1984)
(not read; unverified) and Johnson (1982), problem [3] (not read; unverified), this reduction
combines `Cslib.Complexity.Karp.reduceCol`, the switch chain, and the bipartite parity bridge
directly.

## References

* Steven Fortune, John Hopcroft, and James Wyllie, *The Directed Subgraph Homeomorphism Problem*,
  Department of Computer Science, Cornell University, Technical Report TR 78-342, 1978, Lemmas 2
  and 3 (pp. 6-8).
* Andrea S. LaPaugh and Christos H. Papadimitriou, *The even-path problem for graphs and
  digraphs*, Networks 14 (1984), 507-513 (not read; unverified).
* David S. Johnson, *The NP-completeness column: an ongoing guide*, Journal of Algorithms 3
  (1982), 381-395, doi:10.1016/0196-6774(82)90032-3, problem [3] (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.EvenLengthPath

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Internal

/-! ### Forward completeness (`ColProper → EvenLengthPathFeasible`) -/

/-- Switch bit chosen for switch `(sub, j)` from a coloring `c`: `true` opens Channel 0 (vertex
phase), `false` opens Channel 1 (edge phase). -/
private def fwdBit (c : ℕ → Fin 3) (es : List (ℕ × ℕ)) (sub j : ℕ) : Bool :=
  let e := es.getD j (0, 0)
  match sub with
  | 0 => decide (c e.1 = 1)
  | 1 => decide (c e.1 = 2)
  | 2 => decide (c e.2 = 0)
  | 3 => decide (c e.1 = 2)
  | 4 => decide (c e.1 = 0)
  | 5 => decide (c e.2 = 1)
  | 6 => decide (c e.1 = 0)
  | 7 => decide (c e.1 = 1)
  | _ => decide (c e.2 = 2)

/-- Four-vertex segment of `P₁` through switch `(sub, j)`. -/
private def fwdP1Sw (c : ℕ → Fin 3) (es : List (ℕ × ℕ)) (sub j : ℕ) : List ℕ :=
  let b := fwdBit c es sub j
  [vid .swC sub j, vid (.swU b) sub j, vid (.swW b) sub j, vid .swA sub j]

/-- Full witness path `P₁ : W ⇝ X`. -/
private def fwdP1 (c : ℕ → Fin 3) (es : List (ℕ × ℕ)) : List ℕ :=
  vid .W 0 0 ::
    ((List.range es.length).reverse.flatMap fun j =>
      (List.range 9).reverse.flatMap fun sub => fwdP1Sw c es sub j) ++ [vid .X 0 0]

/-- Four-vertex segment of `P₂` through switch `(sub, j)`. -/
private def fwdP2Sw (c : ℕ → Fin 3) (es : List (ℕ × ℕ)) (sub j : ℕ) : List ℕ :=
  let b := fwdBit c es sub j
  [vid .swB sub j, vid (.swW (!b)) sub j, vid (.swZ (!b)) sub j, vid (.swV b) sub j]

/-- Segment of `P₂` across column `j` of row `(u, c u)` (from `ghub (c u) u j` up to `mid`). -/
private def fwdGridSeg (c : ℕ → Fin 3) (es : List (ℕ × ℕ)) (u j : ℕ) : List ℕ :=
  let col := c u
  let e := es.getD j (0, 0)
  if u = e.1 then
    [vid (.ghub col) u j,
     vid (.swV false) (leftFirst col) j, vid (.swU false) (leftFirst col) j,
     vid (.swV false) (leftSecond col) j, vid (.swU false) (leftSecond col) j,
     vid (.mid col) u j]
  else if u = e.2 then
    [vid (.ghub col) u j,
     vid (.swV false) (rightSw col) j, vid (.swU false) (rightSw col) j,
     vid (.mid col) u j]
  else
    [vid (.ghub col) u j, vid (.mid col) u j]

/-- Segment of `P₂` for vertex `u` (from `vhub u 0` up to `ghub (c u) u m`). -/
private def fwdVertSeg (c : ℕ → Fin 3) (es : List (ℕ × ℕ)) (u : ℕ) : List ℕ :=
  vid .vhub u 0 ::
    ((List.range es.length).flatMap fun j => fwdGridSeg c es u j) ++
    [vid (.ghub (c u)) u es.length]

/-- Segment of `P₂` for edge `j` (from `ehub 0 j` up to `emid (c u_j) 0 j`). -/
private def fwdEdgeSeg (c : ℕ → Fin 3) (es : List (ℕ × ℕ)) (j : ℕ) : List ℕ :=
  let a := c (es.getD j (0, 0)).1
  [vid .ehub 0 j,
   vid (.swV true) (3 * a.val) j, vid (.swU true) (3 * a.val) j,
   vid (.swV true) (3 * a.val + 1) j, vid (.swU true) (3 * a.val + 1) j,
   vid (.swV true) (3 * a.val + 2) j, vid (.swU true) (3 * a.val + 2) j,
   vid (.emid a) 0 j]

/-- Full witness path `P₂ : Y ⇝ Z`. -/
private def fwdP2 (c : ℕ → Fin 3) (n : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  [vid .Y 0 0] ++
    ((List.range es.length).flatMap fun j =>
      (List.range 9).flatMap fun sub => fwdP2Sw c es sub j) ++
    [vid .swB 0 es.length] ++
    ((List.range n).flatMap fun u => fwdVertSeg c es u) ++
    [vid .vhub n 0] ++
    ((List.range es.length).flatMap fun j => fwdEdgeSeg c es j) ++
    [vid .ehub 0 es.length, vid .Z 0 0]

/-- Chain-building helper: concatenating a list of non-empty chains whose adjacent endpoints are
linked by `r`. -/
private theorem isChain_flatMap_of_segments {α β : Type} {r : β → β → Prop}
    (f : α → List β) (first last : α → β) :
    ∀ (l : List α),
      (∀ x ∈ l, (f x).IsChainFromTo r (first x) (last x)) →
      l.IsChain (fun x y => r (last x) (first y)) →
      (l.flatMap f).IsChain r
  | [], _, _ => by simp
  | [x], hseg, _ => by simpa using (hseg x (by simp)).isChain
  | x :: y :: rest, hseg, hlink => by
    simp only [List.flatMap_cons]
    have hx := hseg x (by simp)
    have hrest := isChain_flatMap_of_segments f first last (y :: rest)
      (fun z hz => hseg z (List.mem_cons_of_mem _ hz)) (List.isChain_cons_cons.1 hlink).2
    refine List.isChain_append.2 ⟨hx.isChain, hrest, fun a ha b hb => ?_⟩
    have ha' : a = last x := by
      rw [List.getLast?_eq_some_getLast hx.ne_nil, Option.mem_def, Option.some.injEq] at ha
      exact ha.symm.trans hx.getLast_eq
    have hy := hseg y (by simp)
    have hne : f y ++ rest.flatMap f ≠ [] := by
      simp [hy.ne_nil]
    have hb' : b = first y := by
      rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq] at hb
      have hh : (f y ++ rest.flatMap f).head hne = (f y).head hy.ne_nil :=
        List.head_append_left hy.ne_nil
      exact hb.symm.trans (hh.trans hy.head_eq)
    rw [ha', hb']
    exact (List.isChain_cons_cons.1 hlink).1

private theorem isChainFromTo_flatMap_of_segments {α β : Type} {r : β → β → Prop}
    (f : α → List β) (first last : α → β) {l : List α} (hne : l ≠ [])
    (hseg : ∀ x ∈ l, (f x).IsChainFromTo r (first x) (last x))
    (hlink : l.IsChain (fun x y => r (last x) (first y))) :
    (l.flatMap f).IsChainFromTo r (first (l.head hne)) (last (l.getLast hne)) := by
  have hch := isChain_flatMap_of_segments f first last l hseg hlink
  have hne' : l.flatMap f ≠ [] := by
    cases l with
    | nil => exact (hne rfl).elim
    | cons x xs =>
      simp [List.flatMap_cons, (hseg x (by simp)).ne_nil]
  refine ⟨hch, hne', ?_, ?_⟩
  · cases l with
    | nil => exact (hne rfl).elim
    | cons x xs =>
      have hx := hseg x (by simp)
      simp only [List.flatMap_cons, List.head_cons]
      rw [List.head_append_left hx.ne_nil, hx.head_eq]
  · induction l with
    | nil => exact (hne rfl).elim
    | cons x xs ih =>
      cases xs with
      | nil =>
        have hx := hseg x (by simp)
        simpa using hx.getLast_eq
      | cons y ys =>
        have hy := hseg y (by simp)
        have hne_ys : (y :: ys).flatMap f ≠ [] := by simp [List.flatMap_cons, hy.ne_nil]
        change (f x ++ (y :: ys).flatMap f).getLast _ = last ((x :: y :: ys).getLast _)
        rw [List.getLast_append_of_ne_nil _ hne_ys, List.getLast_cons (List.cons_ne_nil y ys)]
        exact ih (List.cons_ne_nil y ys) (fun z hz => hseg z (List.mem_cons_of_mem _ hz))
          (List.isChain_cons_cons.1 hlink).2
          (isChain_flatMap_of_segments f first last (y :: ys)
            (fun z hz => hseg z (List.mem_cons_of_mem _ hz))
            (List.isChain_cons_cons.1 hlink).2) hne_ys

/-- Structural membership helpers for `allTemplates` (avoiding kernel reduction of all 202
templates). -/
private theorem mem_allTemplates_base {τ : Template} (h : τ ∈ baseTemplates) :
    τ ∈ allTemplates :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h)))

private theorem mem_allTemplates_switch {sub : ℕ} (hsub : sub < 9) {τ : Template}
    (h : τ ∈ switchTemplates sub) : τ ∈ allTemplates :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨sub, List.mem_range.2 hsub, h⟩))))

private theorem mem_allTemplates_edgeBranch (a : Fin 3) {τ : Template}
    (h : τ ∈ edgeBranchTemplates a) : τ ∈ allTemplates := by
  fin_cases a
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ h

/-- Helper to check membership of a concrete template in `allTemplates`. -/
private theorem arc_switch {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n) {j : ℕ}
    (hj : j < es.length) {τ : Template} (hτ : τ ∈ allTemplates) (hg : τ.guard = .firstVert) :
    Arc n es (vid τ.t₁ (τ.a₁.eval 0) (τ.b₁.eval j))
      (vid τ.t₂ (τ.a₂.eval 0) (τ.b₂.eval j)) :=
  arc_of_template hτ hn hj (by simp [hg, Guard.matches])

/-- Helper to concatenate two `IsChainFromTo` lists joined by an arc between `b` and `c`. -/
private theorem isChainFromTo_append {r : ℕ → ℕ → Prop} {a b c d : ℕ} {p q : List ℕ}
    (hp : p.IsChainFromTo r a b) (hq : q.IsChainFromTo r c d) (hbc : r b c) :
    (p ++ q).IsChainFromTo r a d := by
  refine ⟨List.isChain_append.2 ⟨hp.isChain, hq.isChain, fun x hx y hy => ?_⟩,
    List.append_ne_nil_of_left_ne_nil hp.ne_nil _,
    (List.head_append_left hp.ne_nil).trans hp.head_eq,
    (List.getLast_append_of_ne_nil _ hq.ne_nil).trans hq.getLast_eq⟩
  have hx' : x = b := by
    rw [List.getLast?_eq_some_getLast hp.ne_nil, Option.mem_def, Option.some.injEq] at hx
    exact hx.symm.trans hp.getLast_eq
  have hy' : y = c := by
    rw [List.head?_eq_some_head hq.ne_nil, Option.mem_def, Option.some.injEq] at hy
    exact hy.symm.trans hq.head_eq
  rwa [hx', hy']

/-- Exact `isChain` on `List.range k` for step-1 relations. -/
private theorem isChain_range {r : ℕ → ℕ → Prop} (k : ℕ)
    (h : ∀ i, i + 1 < k → r i (i + 1)) : (List.range k).IsChain r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ]
    refine List.isChain_append.2 ⟨ih fun i hi => h i (by omega), List.isChain_singleton _,
      fun x hx y hy => ?_⟩
    cases k with
    | zero => simp at hx
    | succ k' =>
      have hx' : x = k' := by
        rw [List.range_succ] at hx
        simpa [eq_comm] using hx
      have hy' : y = k' + 1 := by simpa [eq_comm] using hy
      rw [hx', hy']
      exact h k' (by omega)

private theorem isChain_range_reverse {r : ℕ → ℕ → Prop} (k : ℕ)
    (h : ∀ i, i + 1 < k → r (i + 1) i) : (List.range k).reverse.IsChain r := by
  rw [List.isChain_reverse]
  exact isChain_range k fun i hi => h i hi

private theorem arc_sw_in {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n) {j sub : ℕ}
    (hj : j < es.length) (hsub : sub < 9) (t₁ t₂ : VTag)
    (hm : ⟨.firstVert, t₁, .const sub, .var, t₂, .const sub, .var⟩ ∈ switchTemplates sub) :
    Arc n es (vid t₁ sub j) (vid t₂ sub j) :=
  arc_switch hn hj (mem_allTemplates_switch hsub hm) rfl

private theorem arc_eb {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n) {j : ℕ}
    (hj : j < es.length) (a : Fin 3) (t₁ t₂ : VTag) (a₁ b₁ a₂ b₂ : Coord)
    (hm : ⟨.firstVert, t₁, a₁, b₁, t₂, a₂, b₂⟩ ∈ edgeBranchTemplates a) :
    Arc n es (vid t₁ (a₁.eval 0) (b₁.eval j)) (vid t₂ (a₂.eval 0) (b₂.eval j)) :=
  arc_switch hn hj (mem_allTemplates_edgeBranch a hm) rfl

/-- `fwdP1` is a valid chain from `W` to `X`. -/
private theorem fwdP1_chain {c : ℕ → Fin 3} {n : ℕ} {es : List (ℕ × ℕ)}
    (hn : 0 < n) (hm : 0 < es.length) :
    (fwdP1 c es).IsChainFromTo (Arc n es) (vid .W 0 0) (vid .X 0 0) := by
  have hsw : ∀ j < es.length, ∀ sub < 9,
      (fwdP1Sw c es sub j).IsChainFromTo (Arc n es) (vid .swC sub j) (vid .swA sub j) := by
    intro j hj sub hsub
    refine ⟨?_, by simp [fwdP1Sw], rfl, rfl⟩
    simp only [fwdP1Sw, List.isChain_cons_cons, List.isChain_singleton, and_true]
    cases fwdBit c es sub j
    · exact ⟨arc_sw_in hn hj hsub .swC (.swU false) (by simp [switchTemplates]),
        arc_sw_in hn hj hsub (.swU false) (.swW false) (by simp [switchTemplates]),
        arc_sw_in hn hj hsub (.swW false) .swA (by simp [switchTemplates])⟩
    · exact ⟨arc_sw_in hn hj hsub .swC (.swU true) (by simp [switchTemplates]),
        arc_sw_in hn hj hsub (.swU true) (.swW true) (by simp [switchTemplates]),
        arc_sw_in hn hj hsub (.swW true) .swA (by simp [switchTemplates])⟩
  have hrow : ∀ j < es.length,
      ((List.range 9).reverse.flatMap fun sub => fwdP1Sw c es sub j).IsChainFromTo
        (Arc n es) (vid .swC 8 j) (vid .swA 0 j) := by
    intro j hj
    have hne : (List.range 9).reverse ≠ [] := by decide
    have hlink : (List.range 9).reverse.IsChain
        (fun s₁ s₂ => Arc n es (vid .swA s₁ j) (vid .swC s₂ j)) :=
      isChain_range_reverse 9 fun s hs =>
        arc_switch hn hj (τ := ⟨.firstVert, .swA, .const (s + 1), .var, .swC, .const s, .var⟩)
          (mem_allTemplates_switch (sub := s) (by omega)
            (by simp [switchTemplates, show s < 8 by omega])) rfl
    simpa using isChainFromTo_flatMap_of_segments (fun sub => fwdP1Sw c es sub j)
      (fun sub => vid .swC sub j) (fun sub => vid .swA sub j) hne
      (fun sub hsub => hsw j hj sub (List.mem_range.1 (List.mem_reverse.1 hsub))) hlink
  have hneM : (List.range es.length).reverse ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hMlink : (List.range es.length).reverse.IsChain
      (fun j₁ j₂ => Arc n es (vid .swA 0 j₁) (vid .swC 8 j₂)) := by
    refine isChain_range_reverse es.length fun j hj => ?_
    have ht : ⟨.firstVertNotLastE, .swA, .const 0, .varSucc, .swC, .const 8, .var⟩ ∈
        allTemplates := mem_allTemplates_switch (sub := 8) (by decide) (by simp [switchTemplates])
    exact arc_of_template ht hn (by omega) (by simp [Guard.matches]; omega)
  have hmid := isChainFromTo_flatMap_of_segments
    (fun j => (List.range 9).reverse.flatMap fun sub => fwdP1Sw c es sub j)
    (fun j => vid .swC 8 j) (fun j => vid .swA 0 j) hneM
    (fun j hj => hrow j (List.mem_range.1 (List.mem_reverse.1 hj))) hMlink
  rw [List.head_reverse, List.getLast_range, List.getLast_reverse, List.head_range] at hmid
  have hW : Arc n es (vid .W 0 0) (vid .swC 8 (es.length - 1)) :=
    arc_of_template (τ := ⟨.lastEdgeFirstVert, .W, .const 0, .const 0, .swC, .const 8, .var⟩)
      (mem_allTemplates_base (by simp [baseTemplates])) hn (by omega)
      (by simp [Guard.matches]; omega)
  have hX : Arc n es (vid .swA 0 0) (vid .X 0 0) :=
    arc_of_template (τ := ⟨.firstEdgeFirstVert, .swA, .const 0, .const 0, .X, .const 0, .const 0⟩)
      (mem_allTemplates_base (by simp [baseTemplates])) hn hm (by simp [Guard.matches])
  exact (hmid.cons hW).snoc hX

/-- `fwdP2` is a valid chain from `Y` to `Z` when `c` properly 3-colors `es`. -/
private theorem fwdP2_chain {c : ℕ → Fin 3} {n : ℕ} {es : List (ℕ × ℕ)}
    (hn : 0 < n) (hm : 0 < es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (fwdP2 c n es).IsChainFromTo (Arc n es) (vid .Y 0 0) (vid .Z 0 0) := by
  have hsw : ∀ j < es.length, ∀ sub < 9,
      (fwdP2Sw c es sub j).IsChainFromTo (Arc n es)
        (vid .swB sub j) (vid (.swV (fwdBit c es sub j)) sub j) := by
    intro j hj sub hsub
    refine ⟨?_, by simp [fwdP2Sw], rfl, rfl⟩
    simp only [fwdP2Sw, List.isChain_cons_cons, List.isChain_singleton, and_true]
    cases fwdBit c es sub j
    · exact ⟨arc_sw_in hn hj hsub .swB (.swW true) (by simp [switchTemplates]),
        arc_sw_in hn hj hsub (.swW true) (.swZ true) (by simp [switchTemplates]),
        arc_sw_in hn hj hsub (.swZ true) (.swV false) (by simp [switchTemplates])⟩
    · exact ⟨arc_sw_in hn hj hsub .swB (.swW false) (by simp [switchTemplates]),
        arc_sw_in hn hj hsub (.swW false) (.swZ false) (by simp [switchTemplates]),
        arc_sw_in hn hj hsub (.swZ false) (.swV true) (by simp [switchTemplates])⟩
  have hswOut : ∀ j < es.length, ∀ sub < 9, ∀ b : Bool,
      Arc n es (vid (.swV b) sub j) (vid .swB (nextSub sub) (nextJ sub j)) := by
    intro j hj sub hsub b
    have ht : ⟨.firstVert, .swV b, .const sub, .var, .swB, .const (nextSub sub),
        if sub < 8 then .var else .varSucc⟩ ∈ switchTemplates sub := by
      cases b <;> simp [switchTemplates, nextSub]
    have h := arc_switch hn hj (mem_allTemplates_switch hsub ht) rfl
    unfold nextJ; split_ifs at h ⊢ <;> exact h
  have hswRow : ∀ j < es.length,
      ((List.range 9).flatMap fun sub => fwdP2Sw c es sub j).IsChainFromTo (Arc n es)
        (vid .swB 0 j) (vid (.swV (fwdBit c es 8 j)) 8 j) := by
    intro j hj
    have hne : List.range 9 ≠ [] := by decide
    have hlink : (List.range 9).IsChain
        (fun s₁ s₂ => Arc n es (vid (.swV (fwdBit c es s₁ j)) s₁ j) (vid .swB s₂ j)) :=
      isChain_range 9 fun s hs => by
        simpa [nextSub, nextJ, show s < 8 by omega] using
          hswOut j hj s (by omega) (fwdBit c es s j)
    simpa using isChainFromTo_flatMap_of_segments (fun sub => fwdP2Sw c es sub j)
      (fun sub => vid .swB sub j) (fun sub => vid (.swV (fwdBit c es sub j)) sub j) hne
      (fun sub hsub => hsw j hj sub (List.mem_range.1 hsub)) hlink
  have hneM : List.range es.length ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hswAll : ((List.range es.length).flatMap fun j =>
      (List.range 9).flatMap fun sub => fwdP2Sw c es sub j).IsChainFromTo (Arc n es)
      (vid .swB 0 0) (vid (.swV (fwdBit c es 8 (es.length - 1))) 8 (es.length - 1)) := by
    have hlink : (List.range es.length).IsChain
        (fun j₁ j₂ => Arc n es (vid (.swV (fwdBit c es 8 j₁)) 8 j₁) (vid .swB 0 j₂)) :=
      isChain_range es.length fun j hj => by
        simpa [nextSub, nextJ] using hswOut j (by omega) 8 (by decide) (fwdBit c es 8 j)
    have hres := isChainFromTo_flatMap_of_segments
      (fun j => (List.range 9).flatMap fun sub => fwdP2Sw c es sub j)
      (fun j => vid .swB 0 j) (fun j => vid (.swV (fwdBit c es 8 j)) 8 j) hneM
      (fun j hj => hswRow j (List.mem_range.1 hj)) hlink
    rwa [List.head_range, List.getLast_range] at hres
  have hY : Arc n es (vid .Y 0 0) (vid .swB 0 0) :=
    arc_of_template (τ := ⟨.firstEdgeFirstVert, .Y, .const 0, .const 0, .swB, .const 0, .const 0⟩)
      (mem_allTemplates_base (by simp [baseTemplates])) hn hm (by simp [Guard.matches])
  have hBend : Arc n es (vid (.swV (fwdBit c es 8 (es.length - 1))) 8 (es.length - 1))
      (vid .swB 0 es.length) := by
    simpa [nextSub, nextJ, Nat.sub_add_cancel hm] using
      hswOut (es.length - 1) (by omega) 8 (by decide) (fwdBit c es 8 (es.length - 1))
  have hPart1 : ([vid .Y 0 0] ++
      ((List.range es.length).flatMap fun j =>
        (List.range 9).flatMap fun sub => fwdP2Sw c es sub j) ++
      [vid .swB 0 es.length]).IsChainFromTo (Arc n es) (vid .Y 0 0) (vid .swB 0 es.length) := by
    simpa [List.append_assoc] using (hswAll.cons hY).snoc hBend
  have hgrid : ∀ u < n, ∀ j < es.length,
      (fwdGridSeg c es u j).IsChainFromTo (Arc n es)
        (vid (.ghub (c u)) u j) (vid (.mid (c u)) u j) := by
    intro u hu j hj
    have hemem : es.getD j (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hne_uv : (es.getD j (0, 0)).1 ≠ (es.getD j (0, 0)).2 := (hb _ hemem).2.2
    dsimp only [fwdGridSeg]
    split_ifs with h1 h2
    · have hgm : Guard.isU.matches
          { firstEdge := decide (j = 0), lastEdge := decide (j + 1 = es.length),
            firstVert := decide (u = 0), lastVert := decide (u + 1 = n),
            isU := decide (u = (es.getD j (0, 0)).1),
            isV := decide (u = (es.getD j (0, 0)).2) } = true := by
        simp only [Guard.matches, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not]
        exact ⟨h1, fun h2 => hne_uv (h1.symm.trans h2)⟩
      have hsub1 : leftFirst (c u) < 9 := by generalize c u = x; fin_cases x <;> decide
      have hsub2 : leftSecond (c u) < 9 := by generalize c u = x; fin_cases x <;> decide
      have ht1 : ⟨.isU, .ghub (c u), .var, .var, .swV false, .const (leftFirst (c u)), .var⟩ ∈
          baseTemplates := by generalize c u = x; fin_cases x <;> simp [baseTemplates, leftFirst]
      have ht3 : ⟨.isU, .swU false, .const (leftFirst (c u)), .var,
          .swV false, .const (leftSecond (c u)), .var⟩ ∈ baseTemplates := by
        generalize c u = x; fin_cases x <;> simp [baseTemplates, leftFirst, leftSecond]
      have ht5 : ⟨.isU, .swU false, .const (leftSecond (c u)), .var,
          .mid (c u), .var, .var⟩ ∈ baseTemplates := by
        generalize c u = x; fin_cases x <;> simp [baseTemplates, leftSecond]
      refine ⟨?_, by simp, rfl, rfl⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨arc_of_template (mem_allTemplates_base ht1) hu hj hgm,
        arc_sw_in hn hj hsub1 (.swV false) (.swU false) (by simp [switchTemplates]),
        arc_of_template (mem_allTemplates_base ht3) hu hj hgm,
        arc_sw_in hn hj hsub2 (.swV false) (.swU false) (by simp [switchTemplates]),
        arc_of_template (mem_allTemplates_base ht5) hu hj hgm⟩
    · have hgm : Guard.isV.matches
          { firstEdge := decide (j = 0), lastEdge := decide (j + 1 = es.length),
            firstVert := decide (u = 0), lastVert := decide (u + 1 = n),
            isU := decide (u = (es.getD j (0, 0)).1),
            isV := decide (u = (es.getD j (0, 0)).2) } = true := by
        simp only [Guard.matches, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not]
        exact ⟨h1, h2⟩
      have hsubR : rightSw (c u) < 9 := by generalize c u = x; fin_cases x <;> decide
      have ht1 : ⟨.isV, .ghub (c u), .var, .var, .swV false, .const (rightSw (c u)), .var⟩ ∈
          baseTemplates := by generalize c u = x; fin_cases x <;> simp [baseTemplates, rightSw]
      have ht3 : ⟨.isV, .swU false, .const (rightSw (c u)), .var, .mid (c u), .var, .var⟩ ∈
          baseTemplates := by generalize c u = x; fin_cases x <;> simp [baseTemplates, rightSw]
      refine ⟨?_, by simp, rfl, rfl⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨arc_of_template (mem_allTemplates_base ht1) hu hj hgm,
        arc_sw_in hn hj hsubR (.swV false) (.swU false) (by simp [switchTemplates]),
        arc_of_template (mem_allTemplates_base ht3) hu hj hgm⟩
    · have hgm : Guard.bypass.matches
          { firstEdge := decide (j = 0), lastEdge := decide (j + 1 = es.length),
            firstVert := decide (u = 0), lastVert := decide (u + 1 = n),
            isU := decide (u = (es.getD j (0, 0)).1),
            isV := decide (u = (es.getD j (0, 0)).2) } = true := by
        simp only [Guard.matches, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨h1, h2⟩
      have ht1 : ⟨.bypass, .ghub (c u), .var, .var, .mid (c u), .var, .var⟩ ∈ baseTemplates := by
        generalize c u = x; fin_cases x <;> simp [baseTemplates]
      refine ⟨?_, by simp, rfl, rfl⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact arc_of_template (mem_allTemplates_base ht1) hu hj hgm
  have hvert : ∀ u < n,
      (fwdVertSeg c es u).IsChainFromTo (Arc n es)
        (vid .vhub u 0) (vid (.ghub (c u)) u es.length) := by
    intro u hu
    have hmidExit : ∀ j < es.length,
        Arc n es (vid (.mid (c u)) u j) (vid (.ghub (c u)) u (j + 1)) := by
      intro j hj
      have ht : ⟨.all, .mid (c u), .var, .var, .ghub (c u), .var, .varSucc⟩ ∈ baseTemplates := by
        generalize c u = x; fin_cases x <;> simp [baseTemplates]
      exact arc_of_template (mem_allTemplates_base ht) hu hj rfl
    have hrow := isChainFromTo_flatMap_of_segments (fun j => fwdGridSeg c es u j)
      (fun j => vid (.ghub (c u)) u j) (fun j => vid (.mid (c u)) u j) hneM
      (fun j hj => hgrid u hu j (List.mem_range.1 hj))
      (isChain_range es.length fun j hj => hmidExit j (by omega))
    rw [List.head_range, List.getLast_range] at hrow
    have hIn : Arc n es (vid .vhub u 0) (vid (.ghub (c u)) u 0) := by
      have ht : ⟨.firstEdge, .vhub, .var, .const 0, .ghub (c u), .var, .const 0⟩ ∈
          baseTemplates := by generalize c u = x; fin_cases x <;> simp [baseTemplates]
      exact arc_of_template (mem_allTemplates_base ht) hu hm (by simp [Guard.matches])
    have hOut : Arc n es (vid (.mid (c u)) u (es.length - 1)) (vid (.ghub (c u)) u es.length) := by
      simpa [Nat.sub_add_cancel hm] using hmidExit (es.length - 1) (by omega)
    exact (hrow.cons hIn).snoc hOut
  have hneN : List.range n ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hVertExit : ∀ u < n,
      Arc n es (vid (.ghub (c u)) u es.length) (vid .vhub (u + 1) 0) := by
    intro u hu
    have ht : ⟨.lastEdge, .ghub (c u), .var, .varSucc, .vhub, .varSucc, .const 0⟩ ∈
        baseTemplates := by generalize c u = x; fin_cases x <;> simp [baseTemplates]
    simpa [Coord.eval, Nat.sub_add_cancel hm] using
      arc_of_template (mem_allTemplates_base ht) hu (show es.length - 1 < es.length by omega)
        (by simp [Guard.matches]; omega)
  have hPart2 : (((List.range n).flatMap fun u => fwdVertSeg c es u) ++
      [vid .vhub n 0]).IsChainFromTo (Arc n es) (vid .vhub 0 0) (vid .vhub n 0) := by
    have hres := isChainFromTo_flatMap_of_segments (fun u => fwdVertSeg c es u)
      (fun u => vid .vhub u 0) (fun u => vid (.ghub (c u)) u es.length) hneN
      (fun u hu => hvert u (List.mem_range.1 hu))
      (isChain_range n fun u hu => hVertExit u (by omega))
    rw [List.head_range, List.getLast_range] at hres
    have hLast := hVertExit (n - 1) (by omega)
    rw [Nat.sub_add_cancel hn] at hLast
    exact hres.snoc hLast
  have hedge : ∀ j < es.length,
      (fwdEdgeSeg c es j).IsChainFromTo (Arc n es)
        (vid .ehub 0 j) (vid (.emid (c (es.getD j (0, 0)).1)) 0 j) := by
    intro j hj
    set a := c (es.getD j (0, 0)).1
    refine ⟨?_, by simp [fwdEdgeSeg], rfl, rfl⟩
    simp only [fwdEdgeSeg, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨arc_eb hn hj a .ehub (.swV true) (.const 0) .var (.const (3 * a.val)) .var
        (by simp [edgeBranchTemplates]),
      arc_sw_in hn hj (by omega) (.swV true) (.swU true) (by simp [switchTemplates]),
      arc_eb hn hj a (.swU true) (.swV true) (.const (3 * a.val)) .var
        (.const (3 * a.val + 1)) .var (by simp [edgeBranchTemplates]),
      arc_sw_in hn hj (by omega) (.swV true) (.swU true) (by simp [switchTemplates]),
      arc_eb hn hj a (.swU true) (.swV true) (.const (3 * a.val + 1)) .var
        (.const (3 * a.val + 2)) .var (by simp [edgeBranchTemplates]),
      arc_sw_in hn hj (by omega) (.swV true) (.swU true) (by simp [switchTemplates]),
      arc_eb hn hj a (.swU true) (.emid a) (.const (3 * a.val + 2)) .var
        (.const 0) .var (by simp [edgeBranchTemplates])⟩
  have hemidExit : ∀ j < es.length, ∀ a : Fin 3,
      Arc n es (vid (.emid a) 0 j) (vid .ehub 0 (j + 1)) := fun j hj a =>
    arc_eb hn hj a (.emid a) .ehub (.const 0) .var (.const 0) .varSucc
      (by simp [edgeBranchTemplates])
  have hPart3 : (((List.range es.length).flatMap fun j => fwdEdgeSeg c es j) ++
      [vid .ehub 0 es.length, vid .Z 0 0]).IsChainFromTo
      (Arc n es) (vid .ehub 0 0) (vid .Z 0 0) := by
    have hres := isChainFromTo_flatMap_of_segments (fun j => fwdEdgeSeg c es j)
      (fun j => vid .ehub 0 j) (fun j => vid (.emid (c (es.getD j (0, 0)).1)) 0 j) hneM
      (fun j hj => hedge j (List.mem_range.1 hj))
      (isChain_range es.length fun j hj => hemidExit j (by omega) _)
    rw [List.head_range, List.getLast_range] at hres
    have hEnd1 := hemidExit (es.length - 1) (by omega) (c (es.getD (es.length - 1) (0, 0)).1)
    rw [Nat.sub_add_cancel hm] at hEnd1
    have hEnd2 : Arc n es (vid .ehub 0 es.length) (vid .Z 0 0) := by
      simpa [Coord.eval, Nat.sub_add_cancel hm] using
        arc_of_template (τ := ⟨.lastEdgeFirstVert, .ehub, .const 0, .varSucc, .Z, .const 0,
            .const 0⟩)
          (mem_allTemplates_base (by simp [baseTemplates])) hn
          (show es.length - 1 < es.length by omega) (by simp [Guard.matches]; omega)
    simpa [List.append_assoc] using (hres.snoc hEnd1).snoc hEnd2
  have hB_vhub : Arc n es (vid .swB 0 es.length) (vid .vhub 0 0) := by
    simpa [Coord.eval, Nat.sub_add_cancel hm] using
      arc_of_template (τ := ⟨.lastEdgeFirstVert, .swB, .const 0, .varSucc, .vhub, .const 0,
          .const 0⟩)
        (mem_allTemplates_base (by simp [baseTemplates])) hn
        (show es.length - 1 < es.length by omega) (by simp [Guard.matches]; omega)
  have hvn_ehub : Arc n es (vid .vhub n 0) (vid .ehub 0 0) := by
    simpa [Coord.eval, Nat.sub_add_cancel hn] using
      arc_of_template (τ := ⟨.firstEdgeLastVert, .vhub, .varSucc, .const 0, .ehub, .const 0,
          .const 0⟩)
        (mem_allTemplates_base (by simp [baseTemplates])) (show n - 1 < n by omega) hm
        (by simp [Guard.matches]; omega)
  simpa [fwdP2, List.append_assoc] using
    isChainFromTo_append (isChainFromTo_append hPart1 hPart2 hB_vhub) hPart3 hvn_ehub

/-- Partition of the vertices appearing in `fwdP1 ++ fwdP2` into four disjoint blocks:
`0` (`fwdP1`), `1` (switch prefix of `fwdP2`), `2` (vertex phase of `fwdP2`), and
`3` (edge phase of `fwdP2`). -/
private def tagBlock (c : ℕ → Fin 3) (es : List (ℕ × ℕ)) (t : VTag) (a b : ℕ) : Fin 4 :=
  match t with
  | .W | .X | .swC | .swA => 0
  | .Y | .swB | .swZ _ => 1
  | .vhub | .ghub _ | .mid _ => 2
  | .Z | .ehub | .emid _ => 3
  | .swW side => if side = fwdBit c es a b then 0 else 1
  | .swU side => if side = fwdBit c es a b then 0 else if side = false then 2 else 3
  | .swV side => if side = fwdBit c es a b then 1 else if side = false then 2 else 3

private noncomputable def blockOf (c : ℕ → Fin 3) (es : List (ℕ × ℕ)) (v : ℕ) : Fin 4 := by
  classical
  exact if h : ∃ t a b, vid t a b = v then
    tagBlock c es h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
  else 0

private theorem blockOf_vid (c : ℕ → Fin 3) (es : List (ℕ × ℕ)) (t : VTag) (a b : ℕ) :
    blockOf c es (vid t a b) = tagBlock c es t a b := by
  classical
  have hex : ∃ t' a' b', vid t' a' b' = vid t a b := ⟨t, a, b, rfl⟩
  simp only [blockOf, dite_eq_left hex]
  have hv := hex.choose_spec.choose_spec.choose_spec
  obtain ⟨ht, ha, hb⟩ := vid_inj hv
  exact congr (congr (congrArg (tagBlock c es) ht) ha) hb

/-- A list of vertex triples without duplicates maps via `vid` to a list without duplicates. -/
private theorem vid_list_nodup {l : List (VTag × ℕ × ℕ)} (h : l.Nodup) :
    (l.map fun p => vid p.1 p.2.1 p.2.2).Nodup :=
  h.map fun _ _ heq => by
    obtain ⟨h1, h2, h3⟩ := vid_inj heq
    exact Prod.ext h1 (Prod.ext h2 h3)

/-- Every vertex in `fwdP1 ++ fwdP2` is distinct when `c` properly 3-colors `es`. -/
private theorem fwdP1_append_fwdP2_nodup {c : ℕ → Fin 3} {n : ℕ} {es : List (ℕ × ℕ)}
    (hcol : ColProper c es) :
    (fwdP1 c es ++ fwdP2 c n es).Nodup := by
  have ne_vid {t₁ t₂ : VTag} (h : t₁ ≠ t₂) (a₁ b₁ a₂ b₂ : ℕ) :
      vid t₁ a₁ b₁ ≠ vid t₂ a₂ b₂ := fun heq => h (vid_inj heq).1
  have hSw1Nd : ((List.range es.length).reverse.flatMap fun j =>
      (List.range 9).reverse.flatMap fun sub => fwdP1Sw c es sub j).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => List.nodup_flatMap.2 ⟨fun sub _ => ?_, ?_⟩, ?_⟩
    · exact vid_list_nodup (l := [(.swC, sub, j), (.swU (fwdBit c es sub j), sub, j),
        (.swW (fwdBit c es sub j), sub, j), (.swA, sub, j)]) (by simp)
    · refine (List.nodup_range.reverse).imp fun {s₁ s₂} hne v hv₁ hv₂ => ?_
      simp only [fwdP1Sw, List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      rcases hv₁ with rfl | rfl | rfl | rfl <;> rcases hv₂ with h | h | h | h <;>
        exact hne (vid_inj h).2.1.symm
    · refine (List.nodup_range.reverse).imp fun {j₁ j₂} hne v hv₁ hv₂ => ?_
      simp only [List.mem_flatMap, fwdP1Sw, List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      obtain ⟨_, _, hv₁⟩ := hv₁; obtain ⟨_, _, hv₂⟩ := hv₂
      rcases hv₁ with rfl | rfl | rfl | rfl <;> rcases hv₂ with h | h | h | h <;>
        exact hne (vid_inj h).2.2.symm
  have hSw2Nd : ((List.range es.length).flatMap fun j =>
      (List.range 9).flatMap fun sub => fwdP2Sw c es sub j).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => List.nodup_flatMap.2 ⟨fun sub _ => ?_, ?_⟩, ?_⟩
    · exact vid_list_nodup (l := [(.swB, sub, j), (.swW (!(fwdBit c es sub j)), sub, j),
        (.swZ (!(fwdBit c es sub j)), sub, j), (.swV (fwdBit c es sub j), sub, j)]) (by simp)
    · refine List.nodup_range.imp fun {s₁ s₂} hne v hv₁ hv₂ => ?_
      simp only [fwdP2Sw, List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      rcases hv₁ with rfl | rfl | rfl | rfl <;> rcases hv₂ with h | h | h | h <;>
        exact hne (vid_inj h).2.1
    · refine List.nodup_range.imp fun {j₁ j₂} hne v hv₁ hv₂ => ?_
      simp only [List.mem_flatMap, fwdP2Sw, List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      obtain ⟨_, _, hv₁⟩ := hv₁; obtain ⟨_, _, hv₂⟩ := hv₂
      rcases hv₁ with rfl | rfl | rfl | rfl <;> rcases hv₂ with h | h | h | h <;>
        exact hne (vid_inj h).2.2
  have hVertNd : ((List.range n).flatMap fun u => fwdVertSeg c es u).Nodup := by
    have hjof : ∀ {u j v}, v ∈ fwdGridSeg c es u j → ∃ t a, v = vid t a j := by
      intro u' j' v' hv'
      dsimp only [fwdGridSeg] at hv'
      split_ifs at hv' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv' <;>
        rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
    have hGridNd : ∀ u < n,
        ((List.range es.length).flatMap fun j => fwdGridSeg c es u j).Nodup := by
      intro u _
      rw [List.nodup_flatMap]
      refine ⟨fun j _ => ?_, List.nodup_range.imp fun {j₁ j₂} hne v hv₁ hv₂ => ?_⟩
      · dsimp only [fwdGridSeg]
        split_ifs
        · have hne12 : leftFirst (c u) ≠ leftSecond (c u) := by
            generalize c u = x; fin_cases x <;> decide
          exact vid_list_nodup (l := [(.ghub (c u), u, j), (.swV false, leftFirst (c u), j),
            (.swU false, leftFirst (c u), j), (.swV false, leftSecond (c u), j),
            (.swU false, leftSecond (c u), j), (.mid (c u), u, j)]) (by simp [hne12])
        · exact vid_list_nodup (l := [(.ghub (c u), u, j), (.swV false, rightSw (c u), j),
            (.swU false, rightSw (c u), j), (.mid (c u), u, j)]) (by simp)
        · exact vid_list_nodup (l := [(.ghub (c u), u, j), (.mid (c u), u, j)]) (by simp)
      · obtain ⟨_, _, rfl⟩ := hjof hv₁; obtain ⟨_, _, heq⟩ := hjof hv₂
        exact hne (vid_inj heq).2.2
    rw [List.nodup_flatMap]
    refine ⟨fun u hu => ?_, List.nodup_range.imp_of_mem fun {u₁ u₂} _ _ hne v hv₁ hv₂ => ?_⟩
    · unfold fwdVertSeg
      rw [List.cons_append, List.nodup_cons, List.nodup_append]
      refine ⟨?_, hGridNd u (List.mem_range.1 hu), List.nodup_singleton _, fun v hv w hw hvw => ?_⟩
      · simp only [List.mem_append, List.mem_flatMap, List.mem_singleton, not_or]
        refine ⟨fun ⟨j, _, hv⟩ => ?_, ne_vid (by simp) _ _ _ _⟩
        dsimp only [fwdGridSeg] at hv
        split_ifs at hv <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        · rcases hv with h | h | h | h | h | h <;> cases (vid_inj h).1
        · rcases hv with h | h | h | h <;> cases (vid_inj h).1
        · rcases hv with h | h <;> cases (vid_inj h).1
      · simp only [List.mem_singleton] at hw; subst hw; subst hvw
        obtain ⟨j, hj, hv⟩ := List.mem_flatMap.1 hv
        obtain ⟨_, _, heq⟩ := hjof hv
        have := (vid_inj heq).2.2
        have := List.mem_range.1 hj
        omega
    · have hmemV : ∀ {u v}, v ∈ fwdVertSeg c es u →
          (∃ t b, v = vid t u b ∧ t ≠ .swV false ∧ t ≠ .swU false) ∨
          (∃ j < es.length, ∃ s, (v = vid (.swV false) s j ∨ v = vid (.swU false) s j) ∧
            ((u = (es.getD j (0, 0)).1 ∧ (s = leftFirst (c u) ∨ s = leftSecond (c u))) ∨
             (u = (es.getD j (0, 0)).2 ∧ s = rightSw (c u)))) := by
        intro u' v' hv'
        simp only [fwdVertSeg, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.mem_range, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | ⟨j, hj, hgj⟩ | rfl
        · exact Or.inl ⟨.vhub, 0, rfl, by simp, by simp⟩
        · dsimp only [fwdGridSeg] at hgj
          split_ifs at hgj with h1 h2 <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
          · rcases hgj with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl ⟨.ghub (c u'), j, rfl, by simp, by simp⟩
            · exact Or.inr ⟨j, hj, leftFirst (c u'), Or.inl rfl, Or.inl ⟨h1, Or.inl rfl⟩⟩
            · exact Or.inr ⟨j, hj, leftFirst (c u'), Or.inr rfl, Or.inl ⟨h1, Or.inl rfl⟩⟩
            · exact Or.inr ⟨j, hj, leftSecond (c u'), Or.inl rfl, Or.inl ⟨h1, Or.inr rfl⟩⟩
            · exact Or.inr ⟨j, hj, leftSecond (c u'), Or.inr rfl, Or.inl ⟨h1, Or.inr rfl⟩⟩
            · exact Or.inl ⟨.mid (c u'), j, rfl, by simp, by simp⟩
          · rcases hgj with rfl | rfl | rfl | rfl
            · exact Or.inl ⟨.ghub (c u'), j, rfl, by simp, by simp⟩
            · exact Or.inr ⟨j, hj, rightSw (c u'), Or.inl rfl, Or.inr ⟨h2, rfl⟩⟩
            · exact Or.inr ⟨j, hj, rightSw (c u'), Or.inr rfl, Or.inr ⟨h2, rfl⟩⟩
            · exact Or.inl ⟨.mid (c u'), j, rfl, by simp, by simp⟩
          · rcases hgj with rfl | rfl
            · exact Or.inl ⟨.ghub (c u'), j, rfl, by simp, by simp⟩
            · exact Or.inl ⟨.mid (c u'), j, rfl, by simp, by simp⟩
        · exact Or.inl ⟨.ghub (c u'), es.length, rfl, by simp, by simp⟩
      rcases hmemV hv₁ with ⟨t₁, b₁, rfl, hnt1, hnt2⟩ | ⟨j₁, _, s₁, hs₁, hside₁⟩
      · rcases hmemV hv₂ with ⟨t₂, b₂, heq, _, _⟩ | ⟨j₂, _, s₂, hs₂, _⟩
        · exact hne (vid_inj heq).2.1
        · rcases hs₂ with heq | heq
          · exact hnt1 (vid_inj heq).1
          · exact hnt2 (vid_inj heq).1
      · rcases hmemV hv₂ with ⟨t₂, b₂, heq, hnt1, hnt2⟩ | ⟨j₂, _, s₂, hs₂, hside₂⟩
        · rcases hs₁ with rfl | rfl
          · exact hnt1 (vid_inj heq).1.symm
          · exact hnt2 (vid_inj heq).1.symm
        · have hsj : s₁ = s₂ ∧ j₁ = j₂ := by
            rcases hs₁ with rfl | rfl <;> rcases hs₂ with heq | heq <;>
              exact ⟨(vid_inj heq).2.1, (vid_inj heq).2.2⟩
          obtain ⟨rfl, rfl⟩ := hsj
          rcases hside₁ with ⟨rfl, hsL₁⟩ | ⟨rfl, hsR₁⟩ <;>
            rcases hside₂ with ⟨rfl, hsL₂⟩ | ⟨rfl, hsR₂⟩
          · exact hne rfl
          · exfalso
            generalize c (es.getD j₁ (0, 0)).1 = c1 at hsL₁
            generalize c (es.getD j₁ (0, 0)).2 = c2 at hsR₂
            fin_cases c1 <;> fin_cases c2 <;>
              simp [leftFirst, leftSecond, rightSw] at hsL₁ hsR₂ <;> omega
          · exfalso
            generalize c (es.getD j₁ (0, 0)).1 = c1 at hsL₂
            generalize c (es.getD j₁ (0, 0)).2 = c2 at hsR₁
            fin_cases c1 <;> fin_cases c2 <;>
              simp [leftFirst, leftSecond, rightSw] at hsL₂ hsR₁ <;> omega
          · exact hne rfl
  have hEdgeNd : ((List.range es.length).flatMap fun j => fwdEdgeSeg c es j).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, List.nodup_range.imp fun {j₁ j₂} hne v hv₁ hv₂ => ?_⟩
    · set a := c (es.getD j (0, 0)).1
      exact vid_list_nodup (l := [(.ehub, 0, j), (.swV true, 3 * a.val, j),
        (.swU true, 3 * a.val, j), (.swV true, 3 * a.val + 1, j),
        (.swU true, 3 * a.val + 1, j), (.swV true, 3 * a.val + 2, j),
        (.swU true, 3 * a.val + 2, j), (.emid a, 0, j)]) (by simp)
    · have hjof : ∀ {j v}, v ∈ fwdEdgeSeg c es j → ∃ t a, v = vid t a j := by
        intro j' v' hv'
        simp only [fwdEdgeSeg, List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
      obtain ⟨_, _, rfl⟩ := hjof hv₁; obtain ⟨_, _, heq⟩ := hjof hv₂
      exact hne (vid_inj heq).2.2
  have hA : (fwdP1 c es).Nodup := by
    unfold fwdP1
    rw [List.cons_append, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hSw1Nd, List.nodup_singleton _, fun v hv w hw hvw => ?_⟩
    · simp only [List.mem_append, List.mem_flatMap, List.mem_singleton, not_or]
      refine ⟨fun ⟨_, _, _, _, hv⟩ => ?_, ne_vid (by simp) _ _ _ _⟩
      simp only [fwdP1Sw, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h | h | h <;> cases (vid_inj h).1
    · simp only [List.mem_singleton] at hw; subst hw; subst hvw
      simp only [List.mem_flatMap, fwdP1Sw, List.mem_cons, List.not_mem_nil, or_false] at hv
      obtain ⟨_, _, _, _, hv⟩ := hv
      rcases hv with h | h | h | h <;> cases (vid_inj h).1
  have hB : ([vid .Y 0 0] ++
      ((List.range es.length).flatMap fun j =>
        (List.range 9).flatMap fun sub => fwdP2Sw c es sub j) ++
      [vid .swB 0 es.length]).Nodup := by
    rw [List.singleton_append, List.cons_append, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hSw2Nd, List.nodup_singleton _, fun v hv w hw hvw => ?_⟩
    · simp only [List.mem_append, List.mem_flatMap, List.mem_singleton, not_or]
      refine ⟨fun ⟨_, _, _, _, hv⟩ => ?_, ne_vid (by simp) _ _ _ _⟩
      simp only [fwdP2Sw, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h | h | h <;> cases (vid_inj h).1
    · simp only [List.mem_singleton] at hw; subst hw; subst hvw
      simp only [List.mem_flatMap, List.mem_range, fwdP2Sw, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      obtain ⟨j, hj, _, _, hv⟩ := hv
      rcases hv with h | h | h | h <;> (have := (vid_inj h).2.2; omega)
  have hC : (((List.range n).flatMap fun u => fwdVertSeg c es u) ++ [vid .vhub n 0]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hVertNd, List.nodup_singleton _, fun v hv w hw hvw => ?_⟩
    simp only [List.mem_singleton] at hw; subst hw; subst hvw
    simp only [List.mem_flatMap, List.mem_range, fwdVertSeg, List.cons_append, List.mem_cons,
      List.mem_append, List.not_mem_nil, or_false] at hv
    obtain ⟨u, hu, h | ⟨j, _, h⟩ | h⟩ := hv
    · have := (vid_inj h).2.1; omega
    · dsimp only [fwdGridSeg] at h
      split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      · rcases h with h | h | h | h | h | h <;> cases (vid_inj h).1
      · rcases h with h | h | h | h <;> cases (vid_inj h).1
      · rcases h with h | h <;> cases (vid_inj h).1
    · cases (vid_inj h).1
  have hD : (((List.range es.length).flatMap fun j => fwdEdgeSeg c es j) ++
      [vid .ehub 0 es.length, vid .Z 0 0]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hEdgeNd, ?_, fun v hv w hw hvw => ?_⟩
    · exact vid_list_nodup (l := [(.ehub, 0, es.length), (.Z, 0, 0)]) (by simp)
    · subst hvw
      simp only [List.mem_flatMap, List.mem_range, fwdEdgeSeg, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      obtain ⟨j, hj, hv⟩ := hv
      rcases hw with rfl | rfl
      · rcases hv with h | h | h | h | h | h | h | h <;>
          (have := (vid_inj h).2.2; omega)
      · rcases hv with h | h | h | h | h | h | h | h <;> cases (vid_inj h).1
  have hBlkA : ∀ v ∈ fwdP1 c es, blockOf c es v = 0 := by
    intro v hv
    simp only [fwdP1, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.mem_reverse, List.mem_range, fwdP1Sw, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | ⟨j, _, sub, _, rfl | rfl | rfl | rfl⟩ | rfl <;>
      simp [blockOf_vid, tagBlock]
  have hBlkB : ∀ v ∈ ([vid .Y 0 0] ++
      ((List.range es.length).flatMap fun j =>
        (List.range 9).flatMap fun sub => fwdP2Sw c es sub j) ++
      [vid .swB 0 es.length]), blockOf c es v = 1 := by
    intro v hv
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, fwdP2Sw,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | ⟨j, _, sub, _, rfl | rfl | rfl | rfl⟩) | rfl <;>
      simp [blockOf_vid, tagBlock]
  have hBlkC : ∀ v ∈ (((List.range n).flatMap fun u => fwdVertSeg c es u) ++ [vid .vhub n 0]),
      blockOf c es v = 2 := by
    intro v hv
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton] at hv
    rcases hv with ⟨u, _, hvu⟩ | rfl
    · simp only [fwdVertSeg, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_range, List.not_mem_nil, or_false] at hvu
      rcases hvu with rfl | ⟨j, _, hgj⟩ | rfl
      · simp [blockOf_vid, tagBlock]
      · dsimp only [fwdGridSeg] at hgj
        split_ifs at hgj with h1 h2 <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
        · rcases hgj with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [blockOf_vid, tagBlock, fwdBit]
          all_goals
            rw [← h1]; generalize c u = col; fin_cases col <;> simp [leftFirst, leftSecond]
        · rcases hgj with rfl | rfl | rfl | rfl <;>
            simp only [blockOf_vid, tagBlock, fwdBit]
          all_goals
            rw [← h2]; generalize c u = col; fin_cases col <;> simp [rightSw]
        · rcases hgj with rfl | rfl <;> simp [blockOf_vid, tagBlock]
      · simp [blockOf_vid, tagBlock]
    · simp [blockOf_vid, tagBlock]
  have hEdgeBitFalse : ∀ {j : ℕ} (a : Fin 3), j < es.length →
      c (es.getD j (0, 0)).1 = a →
      fwdBit c es (3 * a.val) j = false ∧
      fwdBit c es (3 * a.val + 1) j = false ∧
      fwdBit c es (3 * a.val + 2) j = false := by
    intro j a hj ha
    have hemem : es.getD j (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hprop : c (es.getD j (0, 0)).1 ≠ c (es.getD j (0, 0)).2 := hcol _ hemem
    rw [ha] at hprop
    generalize hc2 : c (es.getD j (0, 0)).2 = c2 at hprop
    fin_cases a <;> fin_cases c2 <;> simp only [fwdBit, ha, hc2] <;>
      first | exact (hprop rfl).elim | decide
  have hBlkD : ∀ v ∈ (((List.range es.length).flatMap fun j => fwdEdgeSeg c es j) ++
      [vid .ehub 0 es.length, vid .Z 0 0]), blockOf c es v = 3 := by
    intro v hv
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with ⟨j, hj, hvj⟩ | rfl | rfl
    · obtain ⟨hb0, hb1, hb2⟩ := hEdgeBitFalse (c (es.getD j (0, 0)).1) hj rfl
      simp only [fwdEdgeSeg, List.mem_cons, List.not_mem_nil, or_false] at hvj
      rcases hvj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [blockOf_vid, tagBlock]
      · simp only [blockOf_vid, tagBlock, hb0]; rfl
      · simp only [blockOf_vid, tagBlock, hb0]; rfl
      · simp only [blockOf_vid, tagBlock, hb1]; rfl
      · simp only [blockOf_vid, tagBlock, hb1]; rfl
      · simp only [blockOf_vid, tagBlock, hb2]; rfl
      · simp only [blockOf_vid, tagBlock, hb2]; rfl
      · simp [blockOf_vid, tagBlock]
    · simp [blockOf_vid, tagBlock]
    · simp [blockOf_vid, tagBlock]
  have hrew : fwdP1 c es ++ fwdP2 c n es =
      fwdP1 c es ++
        (([vid .Y 0 0] ++
          ((List.range es.length).flatMap fun j =>
            (List.range 9).flatMap fun sub => fwdP2Sw c es sub j) ++
          [vid .swB 0 es.length]) ++
         ((((List.range n).flatMap fun u => fwdVertSeg c es u) ++ [vid .vhub n 0]) ++
          (((List.range es.length).flatMap fun j => fwdEdgeSeg c es j) ++
            [vid .ehub 0 es.length, vid .Z 0 0]))) := by
    simp [fwdP2, List.append_assoc]
  rw [hrew]
  refine List.nodup_append.2 ⟨hA,
    List.nodup_append.2 ⟨hB,
      List.nodup_append.2 ⟨hC, hD, fun a ha b hb hab => by
        have h1 := hBlkC a ha; have h2 := hBlkD b hb; rw [hab, h2] at h1
        exact absurd h1 (by decide)⟩,
      fun a ha b hb hab => by
        subst hab; have h1 := hBlkB a ha
        rcases List.mem_append.1 hb with h | h
        · have h2 := hBlkC a h; rw [h2] at h1; exact absurd h1 (by decide)
        · have h2 := hBlkD a h; rw [h2] at h1; exact absurd h1 (by decide)⟩,
    fun a ha b hb hab => by
      subst hab; have h1 := hBlkA a ha
      rcases List.mem_append.1 hb with h | h
      · have h2 := hBlkB a h; rw [h2] at h1; exact absurd h1 (by decide)
      · rcases List.mem_append.1 h with h' | h'
        · have h2 := hBlkC a h'; rw [h2] at h1; exact absurd h1 (by decide)
        · have h2 := hBlkD a h'; rw [h2] at h1; exact absurd h1 (by decide)⟩

/-- Main mathematical correctness equivalence for any non-empty loopless 3-COLOR instance. -/
private theorem feasible_iff_colProper {n : ℕ} {es : List (ℕ × ℕ)}
    (hn : 0 < n) (hm : 0 < es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    EvenLengthPathFeasible (evenInstance n es) ↔ ∃ c : ℕ → Fin 3, ColProper c es := by
  refine ⟨colProper_of_feasible hn hm hb, ?_⟩
  rintro ⟨c, hcol⟩
  rw [feasible_iff_natPath, natPath_iff_disjoint_paths hn hm]
  have hnd := fwdP1_append_fwdP2_nodup (n := n) hcol
  rw [List.nodup_append] at hnd
  exact ⟨fwdP1 c es, fwdP2 c n es, fwdP1_chain hn hm, hnd.1,
    fwdP2_chain hn hm hb, hnd.2.1, fun v hv1 hv2 => hnd.2.2 v hv1 v hv2 rfl⟩

/-! ### Polynomial-time encoding of `evenInstance` -/

/-- Single-delimited payload bits without trailing `false`. -/
private def delimit1 (p : List Bool) : List Bool :=
  p.flatMap fun b => [true, b]

/-- Double-delimited payload bits without trailing delimiters. -/
private def delimit2 (p : List Bool) : List Bool :=
  p.flatMap fun b => [true, true, true, b]

private theorem delimit_eq_delimit1 (p : List Bool) :
    delimit p = delimit1 p ++ [false] := by
  have h := Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append p []
  simpa [delimit1, delimit] using h

private theorem delimit1_delimit1 (p : List Bool) :
    delimit1 (delimit1 p) = delimit2 p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [delimit1, delimit2, List.flatMap_cons, List.flatMap_append, List.cons_append]
    exact congrArg (fun l => true :: true :: true :: b :: l) ih

private theorem delimit1_delimit (p : List Bool) :
    delimit1 (delimit p) = delimit2 p ++ [true, false] := by
  rw [delimit_eq_delimit1, delimit1, List.flatMap_append]
  change delimit1 (delimit1 p) ++ [true, false] = _
  rw [delimit1_delimit1]

private theorem delimit_bitEncode_vid_pair (t₁ t₂ : VTag) (a₁ b₁ a₂ b₂ : ℕ) :
    delimit (bitEncode (vid t₁ a₁ b₁, vid t₂ a₂ b₂)) =
      delimit2 (tagBits t₁) ++
      delimit2 (List.replicate a₁ false ++ [true]) ++
      delimit2 (List.replicate b₁ false ++ [true]) ++
      [true, false] ++
      delimit1 (tagBits t₂) ++
      delimit1 (List.replicate a₂ false ++ [true]) ++
      delimit1 (List.replicate b₂ false ++ [true]) ++
      [false] := by
  change delimit (delimit (bitEncode (vid t₁ a₁ b₁)) ++ bitEncode (vid t₂ a₂ b₂)) = _
  rw [bitEncode_vid, bitEncode_vid,
    Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append,
    show (delimit (vidBits t₁ a₁ b₁)).flatMap (fun b => [true, b]) =
      delimit1 (delimit (vidBits t₁ a₁ b₁)) from rfl,
    delimit1_delimit, delimit_eq_delimit1]
  simp only [vidBits, delimit1, delimit2, List.flatMap_append, List.append_assoc]

/-- Flat unary record of one grid cell: 6 flag bits followed by `u, j, u, j` in unary. -/
private def encodeCell (c : GridCell) : List Bool :=
  [c.flags.firstEdge, c.flags.lastEdge, c.flags.firstVert, c.flags.lastVert,
    c.flags.isU, c.flags.isV] ++
  List.replicate c.u true ++ [false] ++ List.replicate c.j true ++ [false] ++
  List.replicate c.u true ++ [false] ++ List.replicate c.j true ++ [false]

private def cellStream (n : ℕ) (es : List (ℕ × ℕ)) : List Bool :=
  (allCells n es).flatMap encodeCell

/-- Single-flag literal required by guard `g` at flag index `i`. -/
private def guardFlagOk (g : Guard) (i : Fin 6) (b : Bool) : Bool :=
  match g, i with
  | .firstEdge, 0 | .lastEdge, 1 | .firstVert, 2
  | .firstEdgeFirstVert, 0 | .firstEdgeFirstVert, 2
  | .lastEdgeFirstVert, 1 | .lastEdgeFirstVert, 2
  | .firstEdgeLastVert, 0 | .firstEdgeLastVert, 3
  | .firstVertNotLastE, 2 | .isU, 4 | .isV, 5 => b
  | .firstVertNotLastE, 1 | .isU, 5 | .isV, 4 | .bypass, 4 | .bypass, 5 => !b
  | _, _ => true

private theorem guardFlagOk_eq (g : Guard) (f : GridFlags) :
    (guardFlagOk g 0 f.firstEdge && guardFlagOk g 1 f.lastEdge &&
      guardFlagOk g 2 f.firstVert && guardFlagOk g 3 f.lastVert &&
      guardFlagOk g 4 f.isU && guardFlagOk g 5 f.isV) = g.matches f := by
  cases g <;> cases f <;> simp [guardFlagOk, Guard.matches, Bool.and_comm]

/-- Per-bit output when streaming a unary coordinate under single (`dbl = false`) or double
(`dbl = true`) delimiting. -/
private def coordBitOut (dbl : Bool) (c : Coord) (b : Bool) : List Bool :=
  let zero := if dbl then [true, true, true, false] else [true, false]
  let one := if dbl then [true, true, true, true] else [true, true]
  let enc := if dbl then delimit2 else delimit1
  match c with
  | .var => if b then zero else one
  | .varSucc => if b then zero else zero ++ one
  | .const k => if b then [] else enc (List.replicate k false ++ [true])

/-- Finite-state transducer expanding one `Template` directly to canonical delimited arc bits. -/
private def tplStep (τ : Template) (q : Fin 10 × Bool) (b : Bool) :
    (Fin 10 × Bool) × List Bool :=
  match q.1 with
  | ⟨0, _⟩ => ((1, q.2 && guardFlagOk τ.guard 0 b), [])
  | ⟨1, _⟩ => ((2, q.2 && guardFlagOk τ.guard 1 b), [])
  | ⟨2, _⟩ => ((3, q.2 && guardFlagOk τ.guard 2 b), [])
  | ⟨3, _⟩ => ((4, q.2 && guardFlagOk τ.guard 3 b), [])
  | ⟨4, _⟩ => ((5, q.2 && guardFlagOk τ.guard 4 b), [])
  | ⟨5, _⟩ =>
    let ok := q.2 && guardFlagOk τ.guard 5 b
    ((6, ok), if ok then delimit2 (tagBits τ.t₁) else [])
  | ⟨6, _⟩ =>
    ((if b then 6 else 7, q.2), if q.2 then coordBitOut true τ.a₁ b else [])
  | ⟨7, _⟩ =>
    let out := if q.2 then coordBitOut true τ.b₁ b ++
      (if b then [] else [true, false] ++ delimit1 (tagBits τ.t₂)) else []
    ((if b then 7 else 8, q.2), out)
  | ⟨8, _⟩ =>
    ((if b then 8 else 9, q.2), if q.2 then coordBitOut false τ.a₂ b else [])
  | ⟨9, _⟩ =>
    let out := if q.2 then coordBitOut false τ.b₂ b ++ (if b then [] else [false]) else []
    (if b then (9, q.2) else (0, true), out)

private def applyTemplate (τ : Template) : List Bool → List Bool :=
  scan (tplStep τ) (fun _ => []) (0, true)

private theorem scan_coord_field {τ : Template} {st : Fin 10} {nxt : Fin 10 × Bool}
    {dbl : Bool} {c : Coord} {sfx : List Bool} {ok : Bool}
    (htrue : tplStep τ (st, ok) true = ((st, ok), if ok then coordBitOut dbl c true else []))
    (hfalse : tplStep τ (st, ok) false =
      (nxt, if ok then coordBitOut dbl c false ++ sfx else []))
    (x : ℕ) (r : List Bool) :
    scan (tplStep τ) (fun _ => []) (st, ok) (List.replicate x true ++ false :: r) =
      (if ok then (if dbl then delimit2 else delimit1) (List.replicate (c.eval x) false ++ [true])
        ++ sfx else []) ++
      scan (tplStep τ) (fun _ => []) nxt r := by
  induction x with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan, hfalse]
    cases ok <;> cases dbl <;> cases c <;>
      simp [coordBitOut, Coord.eval, delimit1, delimit2, List.append_assoc]
  | succ x ih =>
    simp only [List.replicate_succ, List.cons_append, scan, htrue, ih]
    cases ok <;> cases dbl <;> cases c <;>
      simp [coordBitOut, Coord.eval, delimit1, delimit2, List.replicate_succ, List.append_assoc]

private theorem applyTemplate_encodeCell (τ : Template) (c : GridCell) (r : List Bool) :
    applyTemplate τ (encodeCell c ++ r) =
      (if τ.guard.matches c.flags then delimit (bitEncode (τ.eval c.u c.j)) else []) ++
      applyTemplate τ r := by
  unfold applyTemplate encodeCell
  simp only [List.cons_append, List.nil_append, List.append_assoc, scan, tplStep, Bool.true_and]
  rw [guardFlagOk_eq]
  have h6 := scan_coord_field (τ := τ) (st := 6) (nxt := (7, τ.guard.matches c.flags))
    (dbl := true) (c := τ.a₁) (sfx := []) (ok := τ.guard.matches c.flags)
    (by simp [tplStep]) (by simp [tplStep]) c.u
    (List.replicate c.j true ++ false :: (List.replicate c.u true ++
      false :: (List.replicate c.j true ++ false :: r)))
  have h7 := scan_coord_field (τ := τ) (st := 7) (nxt := (8, τ.guard.matches c.flags))
    (dbl := true) (c := τ.b₁) (sfx := [true, false] ++ delimit1 (tagBits τ.t₂))
    (ok := τ.guard.matches c.flags)
    (by simp [tplStep]) (by simp [tplStep]) c.j
    (List.replicate c.u true ++ false :: (List.replicate c.j true ++ false :: r))
  have h8 := scan_coord_field (τ := τ) (st := 8) (nxt := (9, τ.guard.matches c.flags))
    (dbl := false) (c := τ.a₂) (sfx := []) (ok := τ.guard.matches c.flags)
    (by simp [tplStep]) (by simp [tplStep]) c.u
    (List.replicate c.j true ++ false :: r)
  have h9 := scan_coord_field (τ := τ) (st := 9) (nxt := (0, true))
    (dbl := false) (c := τ.b₂) (sfx := [false]) (ok := τ.guard.matches c.flags)
    (by simp [tplStep]) (by simp [tplStep]) c.j r
  rw [h6, h7, h8, h9]
  cases τ.guard.matches c.flags
  · simp
  · simp only [↓reduceIte, Template.eval, delimit_bitEncode_vid_pair, List.append_nil,
      List.append_assoc]
    rfl

private theorem bitEncode_list_append {α : Type} [BitstringEncoding α] (l₁ l₂ : List α) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  change (((l₁ ++ l₂).map bitEncode).map delimit).flatten =
    ((l₁.map bitEncode).map delimit).flatten ++ ((l₂.map bitEncode).map delimit).flatten
  simp [List.map_append]

private theorem applyTemplate_cells (τ : Template) (cs : List GridCell) :
    applyTemplate τ (cs.flatMap encodeCell) =
      bitEncode ((cs.filter fun c => τ.guard.matches c.flags).map fun c => τ.eval c.u c.j) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.filter_cons, applyTemplate_encodeCell, ih]
    cases τ.guard.matches c.flags
    · simp
    · simp only [↓reduceIte, List.map_cons]
      rfl

private def applyTemplatesAll (s : List Bool) : List Bool :=
  (allTemplates.map fun τ => applyTemplate τ s).flatten

private theorem applyTemplatesAll_cellStream (n : ℕ) (es : List (ℕ × ℕ)) :
    applyTemplatesAll (cellStream n es) = bitEncode (allArcs n es) := by
  have haux : ∀ (ts : List Template),
      (ts.map fun τ => applyTemplate τ (cellStream n es)).flatten =
        bitEncode (ts.flatMap fun τ => templateArcs τ n es) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons τ ts ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih, bitEncode_list_append]
      rw [cellStream, applyTemplate_cells]
      rfl
  exact haux allTemplates

private theorem isPolyTime_applyTemplatesAll : IsPolyTime applyTemplatesAll := by
  have haux : ∀ (ts : List Template),
      IsPolyTime (fun s => (ts.map fun τ => applyTemplate τ s).flatten) := by
    intro ts
    induction ts with
    | nil =>
      have hnil : (fun s : List Bool => (List.map (fun τ => applyTemplate τ s) []).flatten) =
          scan (fun () _ => ((), [])) (fun () => []) () := by
        funext s; simp only [List.map_nil, List.flatten_nil]
        induction s with | nil => rfl | cons _ _ ihs => simpa [scan] using ihs
      rw [hnil]; exact polyScan (fun () _ => ((), [])) (fun () => []) ()
    | cons τ ts ih =>
      have hτ : IsPolyTime (applyTemplate τ) := polyScan (tplStep τ) (fun _ => []) (0, true)
      simpa only [List.map_cons, List.flatten_cons] using polyAppend hτ ih
  exact haux allTemplates

/-! ### `TM2` stream generator for `cellStream` (`GridMachine`) -/

private theorem readUnaryLength_length_eq {x r : List Bool} {a : ℕ}
    (h : Cslib.CookLevin.readUnaryLength x = some (a, r)) : a + 1 + r.length = x.length := by
  rw [(Cslib.CookLevin.readUnaryLength_eq_some_iff x a r).1 h]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

private def mkCell (n j a b : ℕ) (lastE : Bool) (u : ℕ) : GridCell :=
  { u := u, j := j, flags :=
      { firstEdge := decide (j = 0), lastEdge := lastE, firstVert := decide (u = 0),
        lastVert := decide (u + 1 = n), isU := decide (u = a), isV := decide (u = b) } }

private def gridLoop (n j : ℕ) : List Bool → List Bool
  | [] => []
  | b :: xs =>
    match _h1 : Cslib.CookLevin.readUnaryLength (b :: xs) with
    | none => []
    | some (a, r1) =>
      match _h2 : Cslib.CookLevin.readUnaryLength r1 with
      | none => []
      | some (b', r2) =>
        (List.range n).flatMap (fun u => encodeCell (mkCell n j a b' r2.isEmpty u)) ++
          gridLoop n (j + 1) r2
termination_by x => x.length
decreasing_by
  exact (length_lt_of_readUnaryLength _h2).trans (length_lt_of_readUnaryLength _h1)

private theorem gridLoop_cons (n j : ℕ) (c : Bool) (cs : List Bool) :
    gridLoop n j (c :: cs) =
      match Cslib.CookLevin.readUnaryLength (c :: cs) with
      | none => []
      | some (a, r1) =>
        match Cslib.CookLevin.readUnaryLength r1 with
        | none => []
        | some (b', r2) =>
          (List.range n).flatMap (fun u => encodeCell (mkCell n j a b' r2.isEmpty u)) ++
            gridLoop n (j + 1) r2 := by
  rw [gridLoop]
  split
  · rename_i heq1; rw [heq1]
  · rename_i a r1 heq1; rw [heq1]; dsimp only
    split
    · rename_i heq2; rw [heq2]
    · rename_i b' r2 heq2; rw [heq2]

private def gridFn (x : List Bool) : List Bool :=
  match Cslib.CookLevin.readUnaryLength x with
  | none => []
  | some (n, r) => gridLoop n 0 r

private theorem gridLoop_edgeBits (n m : ℕ) :
    ∀ (j : ℕ) (es : List (ℕ × ℕ)), j + es.length = m →
      gridLoop n j (edgeBits es) =
        ((es.zipIdx j).flatMap fun p => edgeCells n m p.2 p.1.1 p.1.2).flatMap encodeCell
  | j, [], _ => by simp [edgeBits, gridLoop]
  | j, (a, b) :: rest, hlen => by
    have hne : edgeBits ((a, b) :: rest) =
        List.replicate a true ++ false :: (List.replicate b true ++ false :: edgeBits rest) := by
      simp [edgeBits]
    have hne' : edgeBits ((a, b) :: rest) ≠ [] := by
      rw [hne]; cases a <;> simp [List.replicate_succ]
    obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne'
    have hr1 : Cslib.CookLevin.readUnaryLength (c :: cs) =
        some (a, List.replicate b true ++ false :: edgeBits rest) := by
      rw [← hcs, hne, Cslib.CookLevin.readUnaryLength_replicate]
    have hr2 : Cslib.CookLevin.readUnaryLength (List.replicate b true ++ false :: edgeBits rest) =
        some (b, edgeBits rest) := Cslib.CookLevin.readUnaryLength_replicate b _
    have hemp : (edgeBits rest).isEmpty = decide (j + 1 = m) := by
      cases rest with
      | nil => simp [edgeBits] at hlen ⊢; omega
      | cons e' rest' =>
        have hne2 : edgeBits (e' :: rest') ≠ [] := by cases e'.1 <;> simp [edgeBits]
        have : (edgeBits (e' :: rest')).isEmpty = false := by
          cases h : edgeBits (e' :: rest') with | nil => exact (hne2 h).elim | cons _ _ => rfl
        rw [this]; simp only [List.length_cons] at hlen; exact (decide_eq_false (by omega)).symm
    rw [hcs, gridLoop_cons, hr1]; dsimp only; rw [hr2]; dsimp only; rw [hemp]
    simp only [List.zipIdx_cons, List.flatMap_cons, List.flatMap_append]
    rw [gridLoop_edgeBits n m (j + 1) rest (by simp at hlen; omega)]
    simp [edgeCells, mkCell, List.flatMap_map]

private theorem gridFn_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    gridFn (encodeE n es) = cellStream n es := by
  unfold gridFn
  rw [encodeE_eq, Cslib.CookLevin.readUnaryLength_replicate]
  dsimp only
  rw [gridLoop_edgeBits n es.length 0 es (by simp)]
  have hzip : ∀ (l : List (ℕ × ℕ)) (f : ℕ → ℕ × ℕ → List GridCell),
      (l.zipIdx 0).flatMap (fun p => f p.2 p.1) =
        (List.range l.length).flatMap (fun j => f j (l.getD j (0, 0))) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e l ih =>
      intro f
      have hzs : ∀ (k : ℕ), (l.zipIdx (k + 1)).flatMap (fun p => f p.2 p.1) =
          (l.zipIdx k).flatMap (fun p => f (p.2 + 1) p.1) := by
        clear ih
        induction l with
        | nil => intro _; rfl
        | cons _ _ ih' => intro k; simp only [List.zipIdx_cons, List.flatMap_cons, ih' (k + 1)]
      rw [List.zipIdx_cons, List.flatMap_cons, hzs 0, ih (fun j => f (j + 1)),
        List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      rfl
  simp only [cellStream, allCells]
  exact congrArg (List.flatMap encodeCell) (hzip es (fun j e => edgeCells n es.length j e.1 e.2))

section GridMachine

open Turing Function MetaMathlibExt.TM2Program Cslib.Complexity.PolynomialEncoding

/-- Labels of the 9-stack `Bool` `TM2` computing `gridFn`. -/
private inductive GLab : Type
  | readN | edgeLoop | readA | readB | cellLoop
  | cmpUA | restUA | cmpUB | restUB
  | emitCoord (i : Fin 4) | restCoord (i : Fin 4)
  | stepU | nextEdge | clearA | clearB | revOut | done
deriving DecidableEq

private def GLab.all : List GLab :=
  [.readN, .edgeLoop, .readA, .readB, .cellLoop, .cmpUA, .restUA, .cmpUB, .restUB,
    .emitCoord 0, .emitCoord 1, .emitCoord 2, .emitCoord 3,
    .restCoord 0, .restCoord 1, .restCoord 2, .restCoord 3,
    .stepU, .nextEdge, .clearA, .clearB, .revOut, .done]

private instance : Fintype GLab where
  elems := ⟨GLab.all, by decide⟩
  complete l := by
    cases l with
    | emitCoord i => fin_cases i <;> decide
    | restCoord i => fin_cases i <;> decide
    | _ => decide

/-- Reusable unary-reading statement: pop `true`s from `0` onto `dst`; on `false` go to `nxt`;
on empty go to `.revOut`. -/
private def readUnaryStmt (self nxt : GLab) (dst : Fin 9) :
    TM2.Stmt (fun _ : Fin 9 => Bool) GLab Bool :=
  .peek 0 (fun _ o => o.isNone) <| .branch id
    (.goto fun _ => .revOut)
    (.pop 0 (fun _ o => o.getD false) <| .branch id
      (.push dst (fun _ => true) <| .goto fun _ => self)
      (.goto fun _ => nxt))

/-- Reusable unary-comparison statement: pop matching `true`s from `2` and `rhs` onto `6`; when
either empties, push `(2 = [] && rhs = [])` to `7` and go to `rest`. -/
private def cmpStmt (self rest : GLab) (rhs : Fin 9) :
    TM2.Stmt (fun _ : Fin 9 => Bool) GLab Bool :=
  .peek 2 (fun _ o => o.isSome) <| .branch id
    (.peek rhs (fun _ o => o.isSome) <| .branch id
      (.pop 2 (fun _ _ => true) <| .pop rhs (fun _ _ => true) <|
        .push 6 (fun _ => true) <| .goto fun _ => self)
      (.push 7 (fun _ => false) <| .goto fun _ => rest))
    (.peek rhs (fun _ o => o.isNone) <| .push 7 id <| .goto fun _ => rest)

/-- Program of `GridMachine`. Stacks (`Fin 9`):
`0=X, 1=R, 2=U, 3=J, 4=A, 5=B, 6=T, 7=P, 8=O`. -/
private def gProg : GLab → TM2.Stmt (fun _ : Fin 9 => Bool) GLab Bool
  | .readN => readUnaryStmt .readN .edgeLoop 1
  | .edgeLoop =>
    .peek 0 (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .revOut) (.goto fun _ => .readA)
  | .readA => readUnaryStmt .readA .readB 4
  | .readB => readUnaryStmt .readB .cellLoop 5
  | .cellLoop =>
    .peek 1 (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .nextEdge)
      (.pop 1 (fun _ _ => false) <|
        .peek 3 (fun _ o => o.isNone) <| .push 7 id <|
        .peek 0 (fun _ o => o.isNone) <| .push 7 id <|
        .peek 2 (fun _ o => o.isNone) <| .push 7 id <|
        .peek 1 (fun _ o => o.isNone) <| .push 7 id <|
        .goto fun _ => .cmpUA)
  | .cmpUA => cmpStmt .cmpUA .restUA 4
  | .restUA => splitB 6 2 4 some id id .restUA .cmpUB
  | .cmpUB => cmpStmt .cmpUB .restUB 5
  | .restUB => splitB 6 2 5 some id id .restUB (.emitCoord 0)
  | .emitCoord i =>
    let s : Fin 9 := if i.val % 2 = 0 then 2 else 3
    .peek s (fun _ o => o.isSome) <| .branch id
      (.pop s (fun _ _ => true) <| .push 6 (fun _ => true) <| .push 7 (fun _ => true) <|
        .goto fun _ => .emitCoord i)
      (.push 7 (fun _ => false) <| .goto fun _ => .restCoord i)
  | .restCoord i =>
    let s : Fin 9 := if i.val % 2 = 0 then 2 else 3
    let nxt : GLab := if h : i.val < 3 then .emitCoord ⟨i.val + 1, by omega⟩ else .stepU
    moveB 6 s some id (.restCoord i) nxt
  | .stepU => .push 2 (fun _ => true) <| .goto fun _ => .cellLoop
  | .nextEdge => moveB 2 1 some id .nextEdge .clearA
  | .clearA =>
    .peek 4 (fun _ o => o.isSome) <| .branch id
      (.pop 4 (fun _ _ => false) <| .goto fun _ => .clearA) (.goto fun _ => .clearB)
  | .clearB =>
    .peek 5 (fun _ o => o.isSome) <| .branch id
      (.pop 5 (fun _ _ => false) <| .goto fun _ => .clearB)
      (.push 3 (fun _ => true) <| .goto fun _ => .edgeLoop)
  | .revOut => moveB 7 8 some id .revOut .done
  | .done => .halt

private def gSt (x r u j a b t p o : List Bool) : Fin 9 → List Bool
  | 0 => x | 1 => r | 2 => u | 3 => j | 4 => a | 5 => b | 6 => t | 7 => p | 8 => o

private theorem gSt_eq {S : Fin 9 → List Bool} {x r u j a b t p o : List Bool}
    (h0 : S 0 = x) (h1 : S 1 = r) (h2 : S 2 = u) (h3 : S 3 = j) (h4 : S 4 = a)
    (h5 : S 5 = b) (h6 : S 6 = t) (h7 : S 7 = p) (h8 : S 8 = o) :
    S = gSt x r u j a b t p o := by
  funext k; fin_cases k <;> assumption

private theorem readUnary_run {self nxt : GLab} {dst : Fin 9}
    (hprog : gProg self = readUnaryStmt self nxt dst) (hdst0 : dst ≠ 0)
    (hdst7 : dst ≠ 7) (hdst8 : dst ≠ 8)
    (S : Fin 9 → List Bool) (x : List Bool) (k : ℕ) (v : Bool)
    (h0 : S 0 = x) (hd : S dst = List.replicate k true) :
    match Cslib.CookLevin.readUnaryLength x with
    | some (n, r) =>
      ∃ v', Run gProg (n + 1) ⟨some self, v, S⟩
        ⟨some nxt, v', update (update S 0 r) dst (List.replicate (k + n) true)⟩
    | none =>
      ∃ v' S', Run gProg (x.length + 1) ⟨some self, v, S⟩ ⟨some .revOut, v', S'⟩ ∧
        S' 7 = S 7 ∧ S' 8 = S 8 := by
  induction x generalizing S k v with
  | nil =>
    exact ⟨true, S, Run.single (by simp [hprog, readUnaryStmt, TM2.stepAux, h0]), rfl, rfl⟩
  | cons b xs ih =>
    cases b
    · refine ⟨false, Run.single ?_⟩
      have hupd : update (update S 0 xs) dst (List.replicate (k + 0) true) = update S 0 xs := by
        funext i
        by_cases hi : i = dst
        · subst hi; simp [hdst0, hd]
        · simp [hi]
      rw [hupd]
      simp [hprog, readUnaryStmt, TM2.stepAux, h0]
    · let S₁ := update (update S 0 xs) dst (List.replicate (k + 1) true)
      have h1 : Run gProg 1 ⟨some self, v, S⟩ ⟨some self, true, S₁⟩ :=
        Run.single (by
          simp [hprog, readUnaryStmt, TM2.stepAux, h0, hd, S₁, hdst0, List.replicate_succ])
      have h2 := ih S₁ (k + 1) true (by simp [S₁, hdst0.symm]) (by simp [S₁])
      have hS1_7 : S₁ 7 = S 7 := by simp [S₁, hdst7.symm]
      have hS1_8 : S₁ 8 = S 8 := by simp [S₁, hdst8.symm]
      cases hrr : Cslib.CookLevin.readUnaryLength xs with
      | none =>
        simp only [Cslib.CookLevin.readUnaryLength, hrr, Option.map_none] at h2 ⊢
        obtain ⟨v', S', hrun, h7, h8⟩ := h2
        exact ⟨v', S', by simpa [Nat.add_comm, Nat.add_left_comm] using h1.trans hrun,
          h7.trans hS1_7, h8.trans hS1_8⟩
      | some nr =>
        obtain ⟨n, r⟩ := nr
        simp only [Cslib.CookLevin.readUnaryLength, hrr, Option.map_some] at h2 ⊢
        obtain ⟨v', hrun⟩ := h2
        have hS1_upd : update (update S₁ 0 r) dst (List.replicate (k + 1 + n) true) =
            update (update S 0 r) dst (List.replicate (k + (n + 1)) true) := by
          funext i
          by_cases hid : i = dst
          · subst hid
            simp only [update_self, show k + 1 + n = k + (n + 1) by omega]
          · by_cases hi0 : i = 0
            · subst hi0; simp only [update_of_ne hid, update_self]
            · simp only [S₁, update_of_ne hid, update_of_ne hi0]
        rw [hS1_upd] at hrun
        exact ⟨v', by simpa [Nat.add_comm, Nat.add_left_comm] using h1.trans hrun⟩

private theorem cmp_run {self rest nxt : GLab} {rhs : Fin 9}
    (hprog : gProg self = cmpStmt self rest rhs)
    (hrest : gProg rest = splitB 6 2 rhs some id id rest nxt)
    (hr2 : rhs ≠ 2) (hr6 : rhs ≠ 6) (hr7 : rhs ≠ 7)
    (S : Fin 9 → List Bool) (u a : ℕ) (v : Bool)
    (h2 : S 2 = List.replicate u true) (hr : S rhs = List.replicate a true) (h6 : S 6 = []) :
    ∃ v', Run gProg (2 * min u a + 2) ⟨some self, v, S⟩
      ⟨some nxt, v', update S 7 (decide (u = a) :: S 7)⟩ := by
  have hcmp : ∀ (u' a' k : ℕ) (S₀ : Fin 9 → List Bool) (v₀ : Bool),
      S₀ 2 = List.replicate u' true → S₀ rhs = List.replicate a' true →
      S₀ 6 = List.replicate k true →
      ∃ v₁, Run gProg (min u' a' + 1) ⟨some self, v₀, S₀⟩
        ⟨some rest, v₁,
          update (update (update (update S₀ 2 (List.replicate (u' - min u' a') true))
            rhs (List.replicate (a' - min u' a') true))
            6 (List.replicate (k + min u' a') true))
            7 (decide (u' = a') :: S₀ 7)⟩ := by
    intro u'
    induction u' with
    | zero =>
      intro a' k S₀ v₀ hs2 hsr hs6
      have hsame : update (update (update S₀ 2 []) rhs (List.replicate a' true))
          6 (List.replicate k true) = S₀ := by
        funext i; by_cases h6i : i = 6
        · subst h6i; simpa using hs6.symm
        · by_cases hri : i = rhs
          · subst hri; simp [h6i, hsr]
          · by_cases h2i : i = 2
            · subst h2i; simp [h6i, hri, hs2]
            · simp [h6i, hri, h2i]
      simp only [Nat.zero_min, Nat.sub_zero, Nat.add_zero, List.replicate_zero]
      rw [hsame]
      cases a' with
      | zero => exact ⟨true, Run.single (by simp [hprog, cmpStmt, TM2.stepAux, hs2, hsr])⟩
      | succ a' =>
        exact ⟨false, Run.single (by
          simp [hprog, cmpStmt, TM2.stepAux, hs2, hsr, List.replicate_succ])⟩
    | succ u' ih =>
      intro a' k S₀ v₀ hs2 hsr hs6
      cases a' with
      | zero =>
        have hsame : update (update (update S₀ 2 (List.replicate (u' + 1) true)) rhs [])
            6 (List.replicate k true) = S₀ := by
          funext i; by_cases h6i : i = 6
          · subst h6i; simpa using hs6.symm
          · by_cases hri : i = rhs
            · subst hri; simp [h6i, hsr]
            · by_cases h2i : i = 2
              · subst h2i; simp [h6i, hri, hs2]
              · simp [h6i, hri, h2i]
        simp only [Nat.min_zero, Nat.sub_zero, Nat.add_zero, List.replicate_zero]
        rw [hsame]
        exact ⟨false, Run.single (by
          simp [hprog, cmpStmt, TM2.stepAux, hs2, hsr, List.replicate_succ])⟩
      | succ a' =>
        let S₁ := update (update (update S₀ 2 (List.replicate u' true))
          rhs (List.replicate a' true)) 6 (List.replicate (k + 1) true)
        have hS1_2 : S₁ 2 = List.replicate u' true := by
          simp only [S₁, update_of_ne (show (2 : Fin 9) ≠ 6 by decide), update_of_ne hr2.symm,
            update_self]
        have hS1_r : S₁ rhs = List.replicate a' true := by
          simp only [S₁, update_of_ne hr6, update_self]
        have hS1_6 : S₁ 6 = List.replicate (k + 1) true := by simp only [S₁, update_self]
        have h1 : Run gProg 1 ⟨some self, v₀, S₀⟩ ⟨some self, true, S₁⟩ := by
          refine Run.single ?_
          simp only [hprog, cmpStmt, TM2.stepAux, hs2, hsr, hs6, List.replicate_succ,
            List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons,
            update_of_ne hr2, update_of_ne hr6.symm, update_of_ne (show (6 : Fin 9) ≠ 2 by decide)]
          rfl
        obtain ⟨v₁, h2'⟩ := ih a' (k + 1) S₁ true hS1_2 hS1_r hS1_6
        have hfin : update (update (update (update S₁ 2 (List.replicate (u' - min u' a') true))
            rhs (List.replicate (a' - min u' a') true))
            6 (List.replicate (k + 1 + min u' a') true))
            7 (decide (u' = a') :: S₁ 7) =
            update (update (update (update S₀ 2
              (List.replicate (u' + 1 - min (u' + 1) (a' + 1)) true))
              rhs (List.replicate (a' + 1 - min (u' + 1) (a' + 1)) true))
              6 (List.replicate (k + min (u' + 1) (a' + 1)) true))
              7 (decide (u' + 1 = a' + 1) :: S₀ 7) := by
          funext i
          by_cases h7i : i = 7
          · subst h7i
            simp only [update_self, S₁, update_of_ne (show (7 : Fin 9) ≠ 6 by decide),
              update_of_ne hr7.symm, update_of_ne (show (7 : Fin 9) ≠ 2 by decide),
              Nat.add_right_cancel_iff]
          · by_cases h6i : i = 6
            · subst h6i
              simp only [update_of_ne h7i, update_self,
                show k + 1 + min u' a' = k + min (u' + 1) (a' + 1) by omega]
            · by_cases hri : i = rhs
              · subst hri
                simp only [update_of_ne h7i, update_of_ne h6i, update_self,
                  show a' - min u' a' = a' + 1 - min (u' + 1) (a' + 1) by omega]
              · by_cases h2i : i = 2
                · subst h2i
                  simp only [update_of_ne h7i, update_of_ne h6i, update_of_ne hri, update_self,
                    show u' - min u' a' = u' + 1 - min (u' + 1) (a' + 1) by omega]
                · simp only [S₁, update_of_ne h7i, update_of_ne h6i, update_of_ne hri,
                    update_of_ne h2i]
        rw [hfin] at h2'
        have hm1 : min (u' + 1) (a' + 1) = min u' a' + 1 := by omega
        exact ⟨v₁, by simpa [hm1, Nat.add_comm, Nat.add_left_comm] using h1.trans h2'⟩
  obtain ⟨v₁, h1⟩ := hcmp u a 0 S v h2 hr h6
  simp only [Nat.zero_add] at h1
  let Sm := update (update (update (update S 2 (List.replicate (u - min u a) true))
    rhs (List.replicate (a - min u a) true))
    6 (List.replicate (min u a) true)) 7 (decide (u = a) :: S 7)
  obtain ⟨S', h2', hs6', hs2', hsr', hoth⟩ := splitB_run (M := gProg) (a := (6 : Fin 9))
    (b := 2) (c := rhs) (d := some) (gb := id) (gc := id) (self := rest) (next := nxt)
    hrest (by decide) hr6.symm hr2.symm id (fun _ => rfl)
    (List.replicate (min u a) true) [] v₁ Sm rfl (by simp [Sm])
  have hSeq : S' = update S 7 (decide (u = a) :: S 7) := by
    funext i
    by_cases h6i : i = 6
    · subst h6i; simp [hs6', h6]
    · by_cases h2i : i = 2
      · subst h2i
        simp only [List.map_id, List.reverse_replicate, Sm,
          update_of_ne (show (2 : Fin 9) ≠ 7 by decide),
          update_of_ne (show (2 : Fin 9) ≠ 6 by decide), update_of_ne hr2.symm, update_self,
          ← List.replicate_add] at hs2'
        rw [hs2', Nat.add_sub_cancel' (Nat.min_le_left u a), update_of_ne (by decide), h2]
      · by_cases hri : i = rhs
        · subst hri
          simp only [List.map_id, List.reverse_replicate, Sm, update_of_ne hr7,
            update_of_ne hr6, update_self, ← List.replicate_add] at hsr'
          rw [hsr', Nat.add_sub_cancel' (Nat.min_le_right u a), update_of_ne hr7, hr]
        · rw [hoth i h6i h2i hri]
          by_cases h7i : i = 7
          · subst h7i; simp [Sm]
          · simp only [Sm, update_of_ne h7i, update_of_ne h6i, update_of_ne hri, update_of_ne h2i]
  rw [hSeq] at h2'
  simp only [List.length_replicate] at h2'
  exact ⟨false, by simpa [Nat.two_mul, Nat.add_assoc, Nat.add_left_comm] using h1.trans h2'⟩

private theorem emitCoord_run (i : Fin 4) (s : Fin 9)
    (hs : (if i.val % 2 = 0 then (2 : Fin 9) else 3) = s)
    (S : Fin 9 → List Bool) (k : ℕ) (v : Bool)
    (hsk : S s = List.replicate k true) (h6 : S 6 = []) :
    ∃ v', Run gProg (2 * k + 2) ⟨some (.emitCoord i), v, S⟩
      ⟨some (if _h : i.val < 3 then .emitCoord ⟨i.val + 1, by omega⟩ else .stepU), v',
        update S 7 ((List.replicate k true ++ [false]).reverse ++ S 7)⟩ := by
  have hs6 : s ≠ 6 := by split_ifs at hs <;> subst hs <;> decide
  have hs7 : s ≠ 7 := by split_ifs at hs <;> subst hs <;> decide
  have hemit : ∀ (k' t' : ℕ) (S₀ : Fin 9 → List Bool) (v₀ : Bool),
      S₀ s = List.replicate k' true → S₀ 6 = List.replicate t' true →
      ∃ v₁, Run gProg (k' + 1) ⟨some (.emitCoord i), v₀, S₀⟩
        ⟨some (.restCoord i), v₁,
          update (update (update S₀ s []) 6 (List.replicate (t' + k') true))
            7 (false :: List.replicate k' true ++ S₀ 7)⟩ := by
    intro k'
    induction k' with
    | zero =>
      intro t' S₀ v₀ hss hs6'
      have hsame : update (update S₀ s []) 6 (List.replicate t' true) = S₀ := by
        funext j; by_cases h6j : j = 6
        · subst h6j; simpa using hs6'.symm
        · by_cases hsj : j = s
          · subst hsj; simp [h6j, hss]
          · simp [h6j, hsj]
      simp only [Nat.add_zero, List.replicate_zero, List.cons_append, List.nil_append]
      rw [hsame]
      exact ⟨false, Run.single (by simp [gProg, hs, TM2.stepAux, hss])⟩
    | succ k' ih =>
      intro t' S₀ v₀ hss hs6'
      let S₁ := update (update (update S₀ s (List.replicate k' true))
        6 (List.replicate (t' + 1) true)) 7 (true :: S₀ 7)
      have h1 : Run gProg 1 ⟨some (.emitCoord i), v₀, S₀⟩ ⟨some (.emitCoord i), true, S₁⟩ := by
        refine Run.single ?_
        simp only [gProg, hs, TM2.stepAux, hss, hs6', List.replicate_succ, List.head?_cons,
          Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons, update_of_ne hs6.symm,
          update_of_ne hs7.symm, update_of_ne (show (7 : Fin 9) ≠ 6 by decide)]
        rfl
      have hS1_s : S₁ s = List.replicate k' true := by
        simp only [S₁, update_of_ne hs7, update_of_ne hs6, update_self]
      have hS1_6 : S₁ 6 = List.replicate (t' + 1) true := by
        simp only [S₁, update_of_ne (show (6 : Fin 9) ≠ 7 by decide), update_self]
      obtain ⟨v₁, h2⟩ := ih (t' + 1) S₁ true hS1_s hS1_6
      have hfin : update (update (update S₁ s []) 6 (List.replicate (t' + 1 + k') true))
          7 (false :: List.replicate k' true ++ S₁ 7) =
          update (update (update S₀ s []) 6 (List.replicate (t' + (k' + 1)) true))
            7 (false :: List.replicate (k' + 1) true ++ S₀ 7) := by
        funext j
        by_cases h7j : j = 7
        · subst h7j; simp [S₁, List.replicate_succ', List.append_assoc]
        · by_cases h6j : j = 6
          · subst h6j
            simp only [update_of_ne h7j, update_self, show t' + 1 + k' = t' + (k' + 1) by omega]
          · by_cases hsj : j = s
            · subst hsj; simp only [update_of_ne h7j, update_of_ne h6j, update_self]
            · simp only [S₁, update_of_ne h7j, update_of_ne h6j, update_of_ne hsj]
      rw [hfin] at h2
      exact ⟨v₁, by simpa [Nat.add_comm, Nat.add_left_comm] using h1.trans h2⟩
  obtain ⟨v₁, h1⟩ := hemit k 0 S v hsk h6
  simp only [Nat.zero_add] at h1
  let Sm := update (update (update S s []) 6 (List.replicate k true))
    7 (false :: List.replicate k true ++ S 7)
  have hrm : gProg (.restCoord i) = moveB 6 s some id (.restCoord i)
      (if _h : i.val < 3 then .emitCoord ⟨i.val + 1, by omega⟩ else .stepU) := by
    dsimp only [gProg]; rw [hs]
  obtain ⟨v₂, S', h2, hs6', hss', hoth⟩ := moveB_run (M := gProg) (self := .restCoord i)
    (next := if _h : i.val < 3 then .emitCoord ⟨i.val + 1, by omega⟩ else .stepU)
    (a := (6 : Fin 9)) (b := s) (d := some) (g := id) hrm hs6.symm
    (List.replicate k true) (List.replicate k true) [] v₁ Sm (by simp [Sm]) rfl rfl
  have hSeq : S' = update S 7 ((List.replicate k true ++ [false]).reverse ++ S 7) := by
    funext j
    by_cases h6j : j = 6
    · subst h6j; simp [hs6', h6]
    · by_cases hsj : j = s
      · subst hsj
        simp only [List.map_id, List.reverse_replicate, Sm, update_of_ne hs7,
          update_of_ne hs6, update_self, List.append_nil] at hss'
        rw [hss', update_of_ne hs7, hsk]
      · rw [hoth j h6j hsj]
        by_cases h7j : j = 7
        · subst h7j; simp [Sm]
        · simp only [Sm, update_of_ne h7j, update_of_ne h6j, update_of_ne hsj]
  rw [hSeq] at h2
  simp only [List.length_replicate] at h2
  exact ⟨v₂, by simpa [Nat.two_mul, Nat.add_assoc, Nat.add_left_comm] using h1.trans h2⟩

private theorem clearA_run (x r u j b p : List Bool) (a : ℕ) (v : Bool) :
    ∃ v', Run gProg (a + 1) ⟨some .clearA, v, gSt x r u j (List.replicate a true) b [] p []⟩
      ⟨some .clearB, v', gSt x r u j [] b [] p []⟩ := by
  induction a generalizing v with
  | zero => exact ⟨false, Run.single (by simp [gProg, TM2.stepAux, gSt])⟩
  | succ a ih =>
    have h1 : Run gProg 1
        ⟨some .clearA, v, gSt x r u j (List.replicate (a + 1) true) b [] p []⟩
        ⟨some .clearA, false, gSt x r u j (List.replicate a true) b [] p []⟩ := by
      refine Run.single ?_
      simp only [gProg, TM2.stepAux, gSt, List.replicate_succ, List.head?_cons, Option.isSome_some,
        id_eq, Bool.cond_true, List.tail_cons]
      congr 1; funext i; fin_cases i <;> rfl
    obtain ⟨v', h2⟩ := ih false
    exact ⟨v', by simpa [Nat.add_comm, Nat.add_left_comm] using h1.trans h2⟩

private theorem clearB_run (x r u p : List Bool) (j b : ℕ) (v : Bool) :
    ∃ v', Run gProg (b + 1)
      ⟨some .clearB, v, gSt x r u (List.replicate j true) [] (List.replicate b true) [] p []⟩
      ⟨some .edgeLoop, v', gSt x r u (List.replicate (j + 1) true) [] [] [] p []⟩ := by
  induction b generalizing v with
  | zero =>
    refine ⟨false, Run.single ?_⟩
    simp only [gProg, TM2.stepAux, gSt, List.replicate_zero, List.head?_nil, Option.isSome_none,
      id_eq, Bool.cond_false]
    congr 1; funext i; fin_cases i <;> simp [gSt, List.replicate_succ]
  | succ b ih =>
    have h1 : Run gProg 1
        ⟨some .clearB, v,
          gSt x r u (List.replicate j true) [] (List.replicate (b + 1) true) [] p []⟩
        ⟨some .clearB, false,
          gSt x r u (List.replicate j true) [] (List.replicate b true) [] p []⟩ := by
      refine Run.single ?_
      simp only [gProg, TM2.stepAux, gSt, List.replicate_succ, List.head?_cons, Option.isSome_some,
        id_eq, Bool.cond_true, List.tail_cons]
      congr 1; funext i; fin_cases i <;> rfl
    obtain ⟨v', h2⟩ := ih false
    exact ⟨v', by simpa [Nat.add_comm, Nat.add_left_comm] using h1.trans h2⟩

private theorem cellLoop_run (N n j a b : ℕ) (x : List Bool)
    (hn : n ≤ N) (hj : j ≤ N) :
    ∀ (k u : ℕ) (p : List Bool) (v : Bool), u + k = n →
      ∃ v', RunLe gProg (k * (12 * N + 16) + 1)
        ⟨some .cellLoop, v, gSt x (List.replicate k true) (List.replicate u true)
          (List.replicate j true) (List.replicate a true) (List.replicate b true) [] p []⟩
        ⟨some .nextEdge, v', gSt x [] (List.replicate n true)
          (List.replicate j true) (List.replicate a true) (List.replicate b true) []
          ((((List.range k).map (· + u)).flatMap fun u' =>
            encodeCell (mkCell n j a b x.isEmpty u')).reverse ++ p) []⟩ := by
  intro k
  induction k with
  | zero =>
    intro u p v huk
    obtain rfl : u = n := by omega
    exact ⟨true, (Run.single (by simp [gProg, TM2.stepAux, gSt])).le (by omega)⟩
  | succ k ih =>
    intro u p v huk
    have huN : u ≤ N := by omega
    let p0 := decide (u + 1 = n) :: decide (u = 0) :: x.isEmpty :: decide (j = 0) :: p
    let S0 := gSt x (List.replicate k true) (List.replicate u true) (List.replicate j true)
      (List.replicate a true) (List.replicate b true) [] p0 []
    have h1 : Run gProg 1
        ⟨some .cellLoop, v, gSt x (List.replicate (k + 1) true) (List.replicate u true)
          (List.replicate j true) (List.replicate a true) (List.replicate b true) [] p []⟩
        ⟨some .cmpUA, decide (u + 1 = n), S0⟩ := by
      have hk : (List.replicate k true).head?.isNone = decide (u + 1 = n) := by
        cases k with | zero => simp; omega | succ _ => simp [List.replicate_succ]; omega
      have hu0 : (List.replicate u true).head?.isNone = decide (u = 0) := by
        cases u <;> simp [List.replicate_succ]
      have hj0 : (List.replicate j true).head?.isNone = decide (j = 0) := by
        cases j <;> simp [List.replicate_succ]
      have hx0 : x.head?.isNone = x.isEmpty := by cases x <;> rfl
      refine Run.single ?_
      simp only [gProg, TM2.stepAux, gSt, List.replicate_succ, List.head?_cons, Option.isNone_some,
        id_eq, Bool.cond_false, List.tail_cons, update_of_ne (show (3 : Fin 9) ≠ 1 by decide),
        update_of_ne (show (7 : Fin 9) ≠ 1 by decide),
        update_of_ne (show (0 : Fin 9) ≠ 7 by decide),
        update_of_ne (show (0 : Fin 9) ≠ 1 by decide),
        update_of_ne (show (2 : Fin 9) ≠ 7 by decide),
        update_of_ne (show (2 : Fin 9) ≠ 1 by decide),
        update_of_ne (show (1 : Fin 9) ≠ 7 by decide),
        update_self, hk, hu0, hj0, hx0]
      congr 1; funext i; fin_cases i <;> rfl
    let S1 := update S0 7 (decide (u = a) :: S0 7)
    let S2 := update S1 7 (decide (u = b) :: S1 7)
    let S3 := update S2 7 ((List.replicate u true ++ [false]).reverse ++ S2 7)
    let S4 := update S3 7 ((List.replicate j true ++ [false]).reverse ++ S3 7)
    let S5 := update S4 7 ((List.replicate u true ++ [false]).reverse ++ S4 7)
    obtain ⟨v2, h2⟩ := cmp_run (self := .cmpUA) (rest := .restUA) (nxt := .cmpUB) (rhs := 4)
      rfl rfl (by decide) (by decide) (by decide) S0 u a (decide (u + 1 = n)) rfl rfl rfl
    obtain ⟨v3, h3⟩ := cmp_run (self := .cmpUB) (rest := .restUB) (nxt := .emitCoord 0) (rhs := 5)
      rfl rfl (by decide) (by decide) (by decide) S1 u b v2 (by simp [S1, S0, gSt])
      (by simp [S1, S0, gSt]) (by simp [S1, S0, gSt])
    obtain ⟨v4, h4⟩ := emitCoord_run 0 2 rfl S2 u v3
      (by simp [S2, S1, S0, gSt]) (by simp [S2, S1, S0, gSt])
    obtain ⟨v5, h5⟩ := emitCoord_run 1 3 rfl S3 j v4
      (by simp [S3, S2, S1, S0, gSt]) (by simp [S3, S2, S1, S0, gSt])
    obtain ⟨v6, h6⟩ := emitCoord_run 2 2 rfl S4 u v5
      (by simp [S4, S3, S2, S1, S0, gSt]) (by simp [S4, S3, S2, S1, S0, gSt])
    obtain ⟨v7, h7⟩ := emitCoord_run 3 3 rfl S5 j v6
      (by simp [S5, S4, S3, S2, S1, S0, gSt]) (by simp [S5, S4, S3, S2, S1, S0, gSt])
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      Nat.lt_irrefl, ↓reduceDIte, show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide,
      show (2 : ℕ) < 3 by decide] at h4 h5 h6 h7
    let cell := encodeCell (mkCell n j a b x.isEmpty u)
    have hS7 : update S5 7 ((List.replicate j true ++ [false]).reverse ++ S5 7) =
        gSt x (List.replicate k true) (List.replicate u true) (List.replicate j true)
          (List.replicate a true) (List.replicate b true) [] (cell.reverse ++ p) [] := by
      funext i; fin_cases i <;>
        simp [S5, S4, S3, S2, S1, S0, gSt, p0, cell, mkCell, encodeCell, List.reverse_append,
          List.append_assoc]
    rw [hS7] at h7
    have h8 : Run gProg 1
        ⟨some .stepU, v7, gSt x (List.replicate k true) (List.replicate u true)
          (List.replicate j true) (List.replicate a true) (List.replicate b true) []
          (cell.reverse ++ p) []⟩
        ⟨some .cellLoop, v7, gSt x (List.replicate k true) (List.replicate (u + 1) true)
          (List.replicate j true) (List.replicate a true) (List.replicate b true) []
          (cell.reverse ++ p) []⟩ := by
      refine Run.single ?_
      simp only [gProg, TM2.stepAux, gSt]
      congr 1; funext i; fin_cases i <;> simp [gSt, List.replicate_succ]
    have hcell : RunLe gProg (12 * N + 16)
        ⟨some .cellLoop, v, gSt x (List.replicate (k + 1) true) (List.replicate u true)
          (List.replicate j true) (List.replicate a true) (List.replicate b true) [] p []⟩
        ⟨some .cellLoop, v7, gSt x (List.replicate k true) (List.replicate (u + 1) true)
          (List.replicate j true) (List.replicate a true) (List.replicate b true) []
          (cell.reverse ++ p) []⟩ := by
      refine (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))).le ?_
      have hma : min u a ≤ u := Nat.min_le_left u a
      have hmb : min u b ≤ u := Nat.min_le_left u b
      omega
    obtain ⟨v', hrest⟩ := ih (u + 1) (cell.reverse ++ p) v7 (by omega)
    have hmap : ((List.range (k + 1)).map (· + u)) = u :: ((List.range k).map (· + (u + 1))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_add]
      congr 1; apply List.map_congr_left; intro w _; dsimp only [Function.comp_apply]; omega
    have hrev : (((List.range (k + 1)).map (· + u)).flatMap fun u' =>
        encodeCell (mkCell n j a b x.isEmpty u')).reverse ++ p =
        (((List.range k).map (· + (u + 1))).flatMap fun u' =>
        encodeCell (mkCell n j a b x.isEmpty u')).reverse ++ (cell.reverse ++ p) := by
      rw [hmap, List.flatMap_cons, List.reverse_append, List.append_assoc]
    rw [hrev]
    refine ⟨v', (hcell.trans hrest).mono ?_⟩
    have hmul : (k + 1) * (12 * N + 16) = k * (12 * N + 16) + (12 * N + 16) :=
      Nat.succ_mul k (12 * N + 16)
    omega

private theorem edgeLoop_run (N n : ℕ) (hn : n ≤ N) :
    ∀ (L : ℕ) (x : List Bool) (j : ℕ) (p : List Bool) (v : Bool),
      x.length ≤ L → j + x.length ≤ N →
      ∃ v' S', RunLe gProg ((L + 1) * (16 * (N + 1) ^ 2))
        ⟨some .edgeLoop, v, gSt x (List.replicate n true) [] (List.replicate j true) [] [] [] p []⟩
        ⟨some .revOut, v', S'⟩ ∧
        S' 7 = (gridLoop n j x).reverse ++ p ∧ S' 8 = [] ∧
        (gridLoop n j x).length ≤ L * (10 * (N + 1) ^ 2) := by
  intro L
  induction L with
  | zero =>
    intro x j p v hxL _
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨true, gSt [] (List.replicate n true) [] (List.replicate j true) [] [] [] p [],
      (Run.single (by simp [gProg, TM2.stepAux, gSt])).le (by nlinarith),
      by simp [gridLoop, gSt], rfl, by simp [gridLoop]⟩
  | succ L ih =>
    intro x j p v hxL hjx
    cases x with
    | nil =>
      refine ⟨true, gSt [] (List.replicate n true) [] (List.replicate j true) [] [] [] p [],
        (Run.single (by simp [gProg, TM2.stepAux, gSt])).le (by nlinarith),
        by simp [gridLoop, gSt], rfl, by simp [gridLoop]⟩
    | cons c cs =>
      let Si := gSt (c :: cs) (List.replicate n true) [] (List.replicate j true) [] [] [] p []
      have hstart : Run gProg 1 ⟨some .edgeLoop, v, Si⟩ ⟨some .readA, false, Si⟩ :=
        Run.single (by simp [gProg, TM2.stepAux, Si, gSt])
      have hA := readUnary_run (self := .readA) (nxt := .readB) (dst := 4)
        rfl (by decide) (by decide) (by decide) Si (c :: cs) 0 false rfl rfl
      cases hr1 : Cslib.CookLevin.readUnaryLength (c :: cs) with
      | none =>
        simp only [hr1] at hA
        obtain ⟨v', S', hrun, h7, h8⟩ := hA
        refine ⟨v', S', (hstart.trans hrun).le ?_, ?_, h8, ?_⟩
        · have h1 : (c :: cs).length ≤ N := by omega
          have h2 : N + 2 ≤ 16 * (N + 1) ^ 2 := by nlinarith
          have h3 : 16 * (N + 1) ^ 2 ≤ (L + 1 + 1) * (16 * (N + 1) ^ 2) :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        · rw [gridLoop_cons, hr1]; simpa [Si, gSt] using h7
        · rw [gridLoop_cons, hr1]; simp
      | some ar1 =>
        obtain ⟨a, r1⟩ := ar1
        simp only [hr1, Nat.zero_add] at hA
        obtain ⟨vA, hrunA⟩ := hA
        have hSiA : update (update Si 0 r1) 4 (List.replicate a true) =
            gSt r1 (List.replicate n true) [] (List.replicate j true)
              (List.replicate a true) [] [] p [] := by
          funext i; fin_cases i <;> rfl
        rw [hSiA] at hrunA
        have hlen1 := readUnaryLength_length_eq hr1
        let SB := gSt r1 (List.replicate n true) [] (List.replicate j true)
          (List.replicate a true) [] [] p []
        have hB := readUnary_run (self := .readB) (nxt := .cellLoop) (dst := 5)
          rfl (by decide) (by decide) (by decide) SB r1 0 vA rfl rfl
        cases hr2 : Cslib.CookLevin.readUnaryLength r1 with
        | none =>
          simp only [hr2] at hB
          obtain ⟨v', S', hrunB, h7, h8⟩ := hB
          refine ⟨v', S', (hstart.trans (hrunA.trans hrunB)).le ?_, ?_, h8, ?_⟩
          · have h1 : a + r1.length ≤ N := by omega
            have h2 : N + 3 ≤ 16 * (N + 1) ^ 2 := by nlinarith
            have h3 : 16 * (N + 1) ^ 2 ≤ (L + 1 + 1) * (16 * (N + 1) ^ 2) :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
          · rw [gridLoop_cons, hr1]; dsimp only; rw [hr2]; simpa [SB, gSt] using h7
          · rw [gridLoop_cons, hr1]; dsimp only; rw [hr2]; simp
        | some br2 =>
          obtain ⟨b, r2⟩ := br2
          simp only [hr2, Nat.zero_add] at hB
          obtain ⟨vB, hrunB⟩ := hB
          have hSBB : update (update SB 0 r2) 5 (List.replicate b true) =
              gSt r2 (List.replicate n true) [] (List.replicate j true)
                (List.replicate a true) (List.replicate b true) [] p [] := by
            funext i; fin_cases i <;> rfl
          rw [hSBB] at hrunB
          have hlen2 := readUnaryLength_length_eq hr2
          have hjN : j ≤ N := by omega
          obtain ⟨vC, hrunC⟩ := cellLoop_run N n j a b r2 hn hjN n 0 p vB (by omega)
          let seg := (List.range n).flatMap fun u' => encodeCell (mkCell n j a b r2.isEmpty u')
          have hsegEq : ((List.range n).map (· + 0)).flatMap (fun u' =>
              encodeCell (mkCell n j a b r2.isEmpty u')) = seg := by simp [seg]
          rw [hsegEq] at hrunC
          let SN₀ := gSt r2 [] (List.replicate n true) (List.replicate j true)
            (List.replicate a true) (List.replicate b true) [] (seg.reverse ++ p) []
          obtain ⟨vN, SN, hrunN, hN2, hN1, hNoth⟩ := moveB_run (M := gProg) (self := .nextEdge)
            (next := .clearA) (a := (2 : Fin 9)) (b := 1) (d := some) (g := id)
            rfl (by decide) (List.replicate n true) (List.replicate n true) [] vC SN₀
            (by simp [SN₀, gSt]) rfl rfl
          have hSNeq : SN = gSt r2 (List.replicate n true) [] (List.replicate j true)
              (List.replicate a true) (List.replicate b true) [] (seg.reverse ++ p) [] := by
            refine gSt_eq (hNoth 0 (by decide) (by decide)) ?_ hN2
              (hNoth 3 (by decide) (by decide)) (hNoth 4 (by decide) (by decide))
              (hNoth 5 (by decide) (by decide)) (hNoth 6 (by decide) (by decide))
              (hNoth 7 (by decide) (by decide)) (hNoth 8 (by decide) (by decide))
            simpa [SN₀, gSt] using hN1
          rw [hSNeq] at hrunN
          simp only [List.length_replicate] at hrunN
          obtain ⟨vCA, hrunCA⟩ := clearA_run r2 (List.replicate n true) []
            (List.replicate j true) (List.replicate b true) (seg.reverse ++ p) a vN
          obtain ⟨vCB, hrunCB⟩ := clearB_run r2 (List.replicate n true) []
            (seg.reverse ++ p) j b vCA
          obtain ⟨v', S', hrest, h7, h8, hrestLen⟩ :=
            ih r2 (j + 1) (seg.reverse ++ p) vCB (by omega) (by omega)
          have hstep : 1 + (a + 1) + (b + 1) + (n * (12 * N + 16) + 1) +
              (n + 1) + (a + 1) + (b + 1) ≤ 16 * (N + 1) ^ 2 := by
            have hab : a + b ≤ N := by omega
            nlinarith
          have hsegLen : seg.length ≤ 10 * (N + 1) ^ 2 := by
            calc seg.length
                = ((List.range n).map fun u' => (encodeCell _).length).sum := List.length_flatMap
              _ ≤ ((List.range n).map fun _ => 10 * (N + 1)).sum := by
                  refine List.sum_le_sum fun u' hu' => ?_
                  have : u' < n := List.mem_range.1 hu'
                  simp only [encodeCell, mkCell, List.length_append, List.length_cons,
                    List.length_nil, List.length_replicate]
                  omega
              _ = n * (10 * (N + 1)) := by simp [List.sum_replicate]
              _ ≤ (N + 1) * (10 * (N + 1)) := Nat.mul_le_mul_right _ (by omega)
              _ = 10 * (N + 1) ^ 2 := by ring
          have htot := (((((hstart.trans hrunA).trans hrunB).le le_rfl).trans hrunC).trans
            ((hrunN.trans (hrunCA.trans hrunCB)).le le_rfl)).trans hrest
          refine ⟨v', S', htot.mono ?_, ?_, h8, ?_⟩
          · have : (L + 1 + 1) * (16 * (N + 1) ^ 2) =
                16 * (N + 1) ^ 2 + (L + 1) * (16 * (N + 1) ^ 2) := by ring
            omega
          · rw [gridLoop_cons, hr1]; dsimp only; rw [hr2]
            simpa [seg, List.reverse_append, List.append_assoc] using h7
          · rw [gridLoop_cons, hr1]; dsimp only; rw [hr2, List.length_append]
            have : (L + 1) * (10 * (N + 1) ^ 2) =
                10 * (N + 1) ^ 2 + L * (10 * (N + 1) ^ 2) := by ring
            change seg.length + (gridLoop n (j + 1) r2).length ≤ _
            omega

private abbrev gridComp : Cslib.Complexity.Host.Comp where
  K := Fin 9
  Γ := fun _ => Bool
  L := GLab
  prog := gProg
  ks := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  ks_nodup := by decide
  mem_ks := by decide

private theorem isPolyTime_gridFn : IsPolyTime gridFn := by
  let poly : Polynomial ℕ := Polynomial.C 30 * (Polynomial.X + 1) ^ 3 + Polynomial.C 10
  refine Cslib.Complexity.Host.isPolyTime_reduction (c := gridComp) (cX := 0) (cO := 8)
    (gX := id) (start := .readN) (done := .done) (Equiv.refl Bool) gridFn poly rfl fun x => ?_
  let S0 := gSt x [] [] [] [] [] [] [] []
  have hinit : update (fun _ : Fin 9 => ([] : List Bool)) 0 (x.map id) = S0 := by
    funext k; fin_cases k <;> simp [S0, gSt]
  rw [hinit]
  have hN := readUnary_run (self := .readN) (nxt := .edgeLoop) (dst := 1)
    rfl (by decide) (by decide) (by decide) S0 x 0 false rfl rfl
  cases hr0 : Cslib.CookLevin.readUnaryLength x with
  | none =>
    simp only [hr0] at hN
    obtain ⟨v1, S1, hrun1, h7, h8⟩ := hN
    obtain ⟨v2, S2, hrun2, _, ho, _⟩ := moveB_run (M := gProg) (self := .revOut) (next := .done)
      (a := (7 : Fin 9)) (b := 8) (d := some) (g := id) rfl (by decide) [] [] [] v1 S1 h7 rfl rfl
    refine ⟨v2, S2, (hrun1.trans hrun2).le ?_, ?_⟩
    · simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, List.length_nil]
      have h1 : x.length + 1 ≤ (x.length + 1) ^ 3 := by
        have hsq : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow 2 (x.length + 1) (by omega)
        calc x.length + 1 = (x.length + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (x.length + 1) * (x.length + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = (x.length + 1) ^ 3 := by ring
      omega
    · simp [gridFn, hr0, ho, h8, S0, gSt]
  | some nr =>
    obtain ⟨n, r⟩ := nr
    simp only [hr0, Nat.zero_add] at hN
    obtain ⟨v1, hrun1⟩ := hN
    have hS01 : update (update S0 0 r) 1 (List.replicate n true) =
        gSt r (List.replicate n true) [] [] [] [] [] [] [] := by
      funext i; fin_cases i <;> rfl
    rw [hS01] at hrun1
    have hlen0 := readUnaryLength_length_eq hr0
    obtain ⟨v2, S2, hrun2, h7, h8, hglLen⟩ :=
      edgeLoop_run x.length n (by omega) r.length r 0 [] v1 le_rfl (by omega)
    simp only [List.append_nil] at h7
    obtain ⟨v3, S3, hrun3, _, ho, _⟩ := moveB_run (M := gProg) (self := .revOut) (next := .done)
      (a := (7 : Fin 9)) (b := 8) (d := some) (g := id) rfl (by decide)
      (gridLoop n 0 r).reverse (gridLoop n 0 r).reverse [] v2 S2 (by simpa using h7) rfl rfl
    refine ⟨v3, S3, ((hrun1.le le_rfl).trans (hrun2.trans (hrun3.le le_rfl))).mono ?_, ?_⟩
    · simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, List.length_reverse]
      have h1 : (r.length + 1) * (16 * (x.length + 1) ^ 2) ≤ 16 * (x.length + 1) ^ 3 := by
        calc (r.length + 1) * (16 * (x.length + 1) ^ 2)
            ≤ (x.length + 1) * (16 * (x.length + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
          _ = 16 * (x.length + 1) ^ 3 := by ring
      have h2 : r.length * (10 * (x.length + 1) ^ 2) ≤ 10 * (x.length + 1) ^ 3 := by
        calc r.length * (10 * (x.length + 1) ^ 2)
            ≤ (x.length + 1) * (10 * (x.length + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
          _ = 10 * (x.length + 1) ^ 3 := by ring
      have h3 : n + 1 ≤ (x.length + 1) ^ 3 := by
        have hsq : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow 2 (x.length + 1) (by omega)
        calc n + 1 ≤ x.length + 1 := by omega
          _ = (x.length + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (x.length + 1) * (x.length + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = (x.length + 1) ^ 3 := by ring
      omega
    · simp [gridFn, hr0, ho, h8]

end GridMachine

/-! ### Top-level polynomial-time reduction `SAT ≤ₚ EVEN LENGTH PATH` -/

/-- Emit `bitEncode (2 ^ (x.length + 24))` in one finite-state pass. -/
private def emitBound : List Bool → List Bool :=
  scan (fun () _ => ((), [false])) (fun () => List.replicate 24 false ++ [true]) ()

private theorem emitBound_eq (x : List Bool) :
    emitBound x = bitEncode (2 ^ (x.length + 24)) := by
  have h : emitBound x = List.replicate (x.length + 24) false ++ [true] := by
    induction x with
    | nil => rfl
    | cons _ xs ih =>
      simp only [emitBound, scan, List.length_cons, Nat.succ_add, List.replicate_succ] at ih ⊢
      exact congrArg (false :: ·) ih
  rw [h, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, Emit3.encodeNat_two_pow]

/-- Emit the constant `delimit (bitEncode (vid .W 0 0)) ++ bitEncode (vid .Z 0 0)` suffix. -/
private def emitWZ : List Bool → List Bool :=
  scan (fun () _ => ((), []))
    (fun () => delimit (bitEncode (vid .W 0 0)) ++ bitEncode (vid .Z 0 0)) ()

private theorem emitWZ_eq (x : List Bool) :
    emitWZ x = delimit (bitEncode (vid .W 0 0)) ++ bitEncode (vid .Z 0 0) := by
  induction x with
  | nil => rfl
  | cons _ xs ih => simpa [emitWZ, scan] using ih

/-- Complete polynomial-time reduction from unary 3-COLOR encodings to canonical
`EvenLengthPathInstance` encodings. -/
private def reduceFromCol (x : List Bool) : List Bool :=
  delimit (emitBound x) ++ delimit (applyTemplatesAll (gridFn x)) ++ emitWZ x

private theorem isPolyTime_reduceFromCol : IsPolyTime reduceFromCol :=
  polyAppend
    (polyAppend
      ((polyScan _ _ ()).comp polyDelimit)
      ((isPolyTime_gridFn.comp isPolyTime_applyTemplatesAll).comp polyDelimit))
    (polyScan _ _ ())

private theorem reduceFromCol_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    reduceFromCol (encodeE n es) = bitEncode (evenInstance n es) := by
  unfold reduceFromCol
  rw [emitBound_eq, gridFn_encodeE, applyTemplatesAll_cellStream, emitWZ_eq]
  change delimit (bitEncode (boundN n es)) ++ delimit (bitEncode (allArcs n es)) ++
      (delimit (bitEncode (vid .W 0 0)) ++ bitEncode (vid .Z 0 0)) =
    delimit (bitEncode (boundN n es)) ++
      (delimit (bitEncode (allArcs n es)) ++
        (delimit (bitEncode (vid .W 0 0)) ++ bitEncode (vid .Z 0 0)))
  simp [List.append_assoc]

private theorem reduceCol_spec (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 0 < n ∧ 0 < es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  cases Cslib.CookLevin.decodeCNF x with
  | none =>
    refine ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, by decide, by decide, ?_⟩
    decide
  | some φ =>
    have hg := colGood_colSt φ
    refine ⟨(colSt φ).next, (colSt φ).em.reverse, rfl, by have := hg.three_le; omega, ?_, ?_⟩
    · have hmem : (0, 1) ∈ (colSt φ).em.reverse := List.mem_reverse.2 hg.palette.1
      exact List.length_pos_of_mem hmem
    · intro e he
      exact hg.em_lt e (List.mem_reverse.1 he)

/-- **SAT reduces to EVEN LENGTH PATH (directed).** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: LaPaugh and Papadimitriou (1984) (not read; unverified);
Johnson (1982), problem [3] (not read; unverified). The reduction proved here does not follow their
transformation from DIRECTED SUBGRAPH HOMEOMORPHISM; it is derived here by composing the library's
SAT-to-3-COLOR reduction with a switch chain adapted from Fortune, Hopcroft, and Wyllie (1978),
Cornell TR 78-342, Lemmas 2 and 3 (pp. 6-8), and a parity-breaking bridge arc. -/
public theorem satDec_polyManyOneRed_evenLengthPath :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec evenLengthPathDec := by
  refine ⟨fun x => reduceFromCol (reduceCol x),
    isPolyTime_reduceCol.comp isPolyTime_reduceFromCol, fun x => ?_⟩
  obtain ⟨n, es, hred, hn, hm, hb⟩ := reduceCol_spec x
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hred, reduceFromCol_encodeE]
  rw [Bool.eq_iff_iff]
  have hL : col3Dec (encodeE n es) = true ↔ ∃ c : ℕ → Fin 3, ColProper c es := by
    rw [col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, h⟩⟩
  have hR : evenLengthPathDec (bitEncode (evenInstance n es)) = true ↔
      EvenLengthPathFeasible (evenInstance n es) := by
    unfold evenLengthPathDec
    rw [bitDecode_bitEncode (evenInstance n es)]
    simp only [decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨evenInstance_wellFormed n es, h⟩⟩
  rw [hL, hR, feasible_iff_colProper hn hm hb]

end MetaMathlibExt.Complexity.NPComplete.EvenLengthPath
