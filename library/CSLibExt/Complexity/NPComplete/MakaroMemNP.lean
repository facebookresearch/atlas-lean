/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MakaroDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# MAKARO belongs to NP

The certificate gives the dimensions, a list covering the rectangle and two tables: the filling
and depths in the rooms. Each white cell not numbered one must have both a predecessor number
in its room and a neighbour in its room of smaller depth. The first condition rules out gaps in
the numbering. The second gives paths to the unique cell numbered one, certifying connectivity.
The two witnesses need not be the same cell.

All quantifiers in the check range over actual lists, not over binary numbers. We implement the
check by composing frame operations, requiring correctness on every successful decoding, not
just on canonical inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Makaro

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open DosunFuwari (rows cols label grid roomGraph)

/-! ### Tests on decoded inputs -/

private abbrev Bits := List Bool

private def Value {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y] (f : X → Y) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → bitDecode (g s) = some (f x)

private def Test {X : Type} [BitstringEncoding X] (P : X → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → (g s = true ↔ P x)

section
variable {X Y Z : Type} [BitstringEncoding X] [BitstringEncoding Y] [BitstringEncoding Z]

private theorem valueId : Value (fun x : X => x) :=
  ⟨id, isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst, fun _ _ h => h⟩

private theorem valueConst (y : Y) : Value (fun _ : X => y) :=
  ⟨_, polyConst (bitEncode y), fun _ _ _ => bitDecode_bitEncode y⟩

private theorem Value.left {f : X → Y × Z} (hf : Value f) : Value fun x => (f x).1 := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun s x h => (decode_pair_fields (he s x h)).1⟩

private theorem Value.right {f : X → Y × Z} (hf : Value f) : Value fun x => (f x).2 := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun s x h => (decode_pair_fields (he s x h)).2⟩

private theorem Value.entry {a : X → List Y} {j : X → ℕ} (d : Y) (ha : Value a) (hj : Value j) :
    Value fun x => (a x).getD (j x) d := by
  obtain ⟨u, hu, eu⟩ := ha
  obtain ⟨v, hv, ev⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hv hu) (polyFrameAt hv hu) (polyConst (bitEncode d)), ?_⟩
  intro s x h
  have e : decodeNat (v s) = j x := Option.some.inj (ev s x h)
  rw [frameLt_decode (eu s x h)]
  by_cases l : decodeNat (v s) < (a x).length
  · simpa [← e, l, List.getD] using frameAt_decode (eu s x h) l
  · simp [← e, l, List.getD]

private theorem Test.conj {P Q : X → Prop} (hp : Test P) (hq : Test Q) :
    Test fun x => P x ∧ Q x := by
  obtain ⟨_, hf, ef⟩ := hp
  obtain ⟨_, hg, eg⟩ := hq
  exact ⟨_, combine Bool.and hf hg, fun s x h => by simp [ef s x h, eg s x h]⟩

private theorem Test.disj {P Q : X → Prop} (hp : Test P) (hq : Test Q) :
    Test fun x => P x ∨ Q x := by
  obtain ⟨_, hf, ef⟩ := hp
  obtain ⟨_, hg, eg⟩ := hq
  exact ⟨_, combine Bool.or hf hg, fun s x h => by simp [ef s x h, eg s x h]⟩

private theorem Test.neg {P : X → Prop} (hp : Test P) : Test fun x => ¬ P x := by
  obtain ⟨_, hf, ef⟩ := hp
  exact ⟨_, polyNotB hf, fun s x h => by simp [← ef s x h]⟩

private theorem Test.imp {P Q : X → Prop} (hp : Test P) (hq : Test Q) :
    Test fun x => P x → Q x := by simpa only [imp_iff_not_or] using hp.neg.disj hq

private theorem testEq {f g : X → ℕ} (hf : Value f) (hg : Value g) :
    Test fun x => f x = g x := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  refine ⟨_, polyNatEq hu hv, fun s x h => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (eu s x h), Option.some.inj (ev s x h)]

private theorem testLt {f g : X → ℕ} (hf : Value f) (hg : Value g) :
    Test fun x => f x < g x := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  refine ⟨_, polyNatLt hu hv, fun s x h => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (eu s x h), Option.some.inj (ev s x h)]

private theorem testStep {f g : X → ℕ} (hf : Value f) (hg : Value g) :
    Test fun x => f x + 1 = g x := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  refine ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd hu (polyConst [true]) hv, fun s x h => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (eu s x h), Option.some.inj (ev s x h)]
  rfl

private theorem testSize {f : X → List Y} {g : X → ℕ} (hf : Value f) (hg : Value g) :
    Test fun x => (f x).length = g x := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  refine ⟨_, polyFrameCountEq hv hu, fun s x h => ?_⟩
  rw [frameCountEq_decode (eu s x h), decide_eq_true_eq, Option.some.inj (ev s x h)]

private theorem decodePacked {s t : Bits} {x : X} {y : Y} (hs : bitDecode s = some x)
    (ht : bitDecode t = some y) : bitDecode (delimit s ++ t) = some (x, y) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (a, b) => match bitDecode a, bitDecode b with
      | some u, some v => some (u, v)
      | _, _ => none) = some (x, y)
  simp [hs, ht]

private theorem testAll {l : X → List Y} {P : X → Y → Prop} (hl : Value l)
    (hp : Test fun z : X × Y => P z.1 z.2) : Test fun x => ∀ y ∈ l x, P x y := by
  classical
  obtain ⟨u, hu, eu⟩ := hl
  obtain ⟨v, hv, ev⟩ := hp
  have hid : IsPolyTime (fun s : Bits => s) :=
    isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  refine ⟨_, polyAllF (P := fun s t => v (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hid hu, ?_⟩
  intro s x h
  rw [allF_decode (Q := fun y => decide (P x y)) (eu s x h) (fun t y hy => ?_)]
  · simp
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ev _ (x, y) (decodePacked h hy)

private theorem testEx {l : X → List Y} {P : X → Y → Prop} (hl : Value l)
    (hp : Test fun z : X × Y => P z.1 z.2) : Test fun x => ∃ y ∈ l x, P x y := by
  simpa using (testAll (P := fun x y => ¬ P x y) hl hp.neg).neg
end

/-! ### The certificate check -/

private abbrev Coord := ℕ × ℕ
private abbrev Table := List (List ℕ)
private abbrev Cert := ℕ × ℕ × List Coord × Table × Table

private def lookup (t : Table) (p : Coord) := (t.getD p.1 []).getD p.2 0

private def neighbours (p q : Coord) : Prop :=
  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) ∨
  ((p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1)

private def points (d : ℕ) (p q : Coord) : Prop :=
  (d = 0 ∧ q.2 = p.2 ∧ q.1 + 1 = p.1) ∨ (d = 1 ∧ q.1 = p.1 ∧ p.2 + 1 = q.2) ∨
  (d = 2 ∧ q.2 = p.2 ∧ p.1 + 1 = q.1) ∨ (d = 3 ∧ q.1 = p.1 ∧ q.2 + 1 = p.2)

-- Closure under steps down and right from the origin suffices; repetitions do not matter.
private def covers (h w : ℕ) (L : List Coord) : Prop :=
  (∃ p ∈ L, p.1 = 0 ∧ p.2 = 0) ∧ ∀ p ∈ L, p.1 < h ∧ p.2 < w ∧
    (p.1 + 1 = h ∨ ∃ q ∈ L, p.1 + 1 = q.1 ∧ p.2 = q.2) ∧
    (p.2 + 1 = w ∨ ∃ q ∈ L, p.2 + 1 = q.2 ∧ p.1 = q.1)

private def shape (i : MakaroInstance) (h w : ℕ) : Prop :=
  0 < h ∧ 0 < w ∧ i.1.length = h ∧ (∀ r ∈ i.1, r.length = w) ∧
  i.2.length = h ∧ (∀ r ∈ i.2, r.length = w) ∧ ∀ r ∈ i.2, ∀ d ∈ r, d < 4

private def rules (i : MakaroInstance) (L : List Coord) (F D : Table) : Prop :=
  let a := lookup i.1
  let b := lookup i.2
  let f := lookup F
  let d := lookup D
  (∀ p ∈ L, a p ≠ 0 → b p = 0) ∧
  (∀ p ∈ L, a p ≠ 0 → 0 < f p ∧ (f p = 1 ∨
    (∃ q ∈ L, a q = a p ∧ f q + 1 = f p) ∧
    (∃ q ∈ L, a q = a p ∧ neighbours p q ∧ d q < d p))) ∧
  (∀ p ∈ L, ∀ q ∈ L, a p ≠ 0 → a q = a p → p ≠ q → f p ≠ f q) ∧
  (∀ p ∈ L, a p = 0 → ∃ q ∈ L, points (b p) p q ∧ a q ≠ 0 ∧
    ∀ r ∈ L, neighbours p r → r ≠ q → a r ≠ 0 → f r < f q) ∧
  ∀ p ∈ L, ∀ q ∈ L, neighbours p q → a p ≠ 0 → a q ≠ 0 → a p ≠ a q → f p ≠ f q

private def check (i : MakaroInstance) (c : Cert) : Prop :=
  shape i c.1 c.2.1 ∧ covers c.1 c.2.1 c.2.2.1 ∧ rules i c.2.2.1 c.2.2.2.1 c.2.2.2.2

section
variable {X : Type} [BitstringEncoding X]

private theorem testCoord {p q : X → Coord} (hp : Value p) (hq : Value q) :
    Test fun x => p x = q x := by
  simp only [Prod.ext_iff]
  exact (testEq hp.left hq.left).conj (testEq hp.right hq.right)

private theorem valueLookup {t : X → Table} {p : X → Coord} (ht : Value t) (hp : Value p) :
    Value fun x => lookup (t x) (p x) :=
  Value.entry 0 (Value.entry [] ht hp.left) hp.right

private theorem testNeighbours {p q : X → Coord} (hp : Value p) (hq : Value q) :
    Test fun x => neighbours (p x) (q x) :=
  Test.disj
    (Test.conj ((testStep hp.left hq.left).disj (testStep hq.left hp.left))
      (testEq hp.right hq.right))
    (Test.conj ((testStep hp.right hq.right).disj (testStep hq.right hp.right))
      (testEq hp.left hq.left))

private theorem testPoints {d : X → ℕ} {p q : X → Coord} (hd : Value d) (hp : Value p)
    (hq : Value q) : Test fun x => points (d x) (p x) (q x) := by
  unfold points
  repeat' first
    | apply Test.disj
    | apply Test.conj
    | apply testStep
    | apply testEq
    | assumption
    | apply valueConst
    | apply Value.left
    | apply Value.right

end

-- Only bounded quantifiers, projections, table lookups and comparisons occur in the check.
private theorem testCheck : Test fun z : MakaroInstance × Cert => check z.1 z.2 := by
  unfold check shape covers rules
  dsimp only [ne_eq]
  repeat' first
    | apply testNeighbours
    | apply testPoints
    | apply Test.conj
    | apply Test.disj
    | apply Test.neg
    | apply Test.imp
    | apply testAll
    | apply testEx
    | apply testSize
    | apply testStep
    | apply testEq
    | apply testLt
    | apply testCoord
    | apply valueLookup
    | apply valueId
    | apply valueConst
    | apply Value.left
    | apply Value.right

/-! ### Passing from coordinates to cells -/

private def coord {h w : ℕ} (p : Fin h × Fin w) : Coord := (p.1, p.2)

private theorem covers_iff {h w : ℕ} (hh : 0 < h) (hw : 0 < w) {L : List Coord} :
    covers h w L ↔ ∀ p : Coord, p ∈ L ↔ p.1 < h ∧ p.2 < w := by
  constructor
  · rintro ⟨⟨⟨r, c⟩, hm, rfl' : r = 0, c0 : c = 0⟩, hs⟩ ⟨x, y⟩
    subst r c
    refine ⟨fun ha => ⟨(hs _ ha).1, (hs _ ha).2.1⟩, ?_⟩
    rintro ⟨hx : x < h, hy : y < w⟩
    have hx0 : (x, 0) ∈ L := by
      induction x with
      | zero => exact hm
      | succ x ih =>
        rcases (hs _ (ih (by omega))).2.2.1 with e | ⟨⟨a, b⟩, hab, ea, eb⟩
        · change x + 1 = h at e; omega
        · change x + 1 = a at ea
          change 0 = b at eb
          subst a b
          exact hab
    induction y with
    | zero => exact hx0
    | succ y ih =>
      rcases (hs _ (ih (by omega))).2.2.2 with e | ⟨⟨a, b⟩, hab, eb, ea⟩
      · change y + 1 = w at e; omega
      · change y + 1 = b at eb
        change x = a at ea
        subst a b
        exact hab
  · intro hl
    refine ⟨⟨(0, 0), (hl _).2 ⟨hh, hw⟩, rfl, rfl⟩, fun p hp => ?_⟩
    obtain ⟨hr, hc⟩ := (hl p).1 hp
    refine ⟨hr, hc, ?_, ?_⟩
    · exact (Nat.eq_or_lt_of_le hr).imp_right fun e =>
        ⟨(p.1 + 1, p.2), (hl _).2 ⟨e, hc⟩, rfl, rfl⟩
    · exact (Nat.eq_or_lt_of_le hc).imp_right fun e =>
        ⟨(p.1, p.2 + 1), (hl _).2 ⟨hr, e⟩, rfl, rfl⟩

private def localRules (i : MakaroInstance) (f d : Cell i → ℕ) : Prop :=
  (∀ p : Cell i, label i.1 p ≠ 0 → arrow i p = 0) ∧
  (∀ p, label i.1 p ≠ 0 → 0 < f p ∧ (f p = 1 ∨
    (∃ q, label i.1 q = label i.1 p ∧ f q + 1 = f p) ∧
    (∃ q, label i.1 q = label i.1 p ∧ (grid _ _).Adj p q ∧ d q < d p))) ∧
  (∀ p q, label i.1 p ≠ 0 → label i.1 q = label i.1 p → p ≠ q → f p ≠ f q) ∧
  (∀ p, label i.1 p = 0 → ∃ q, PointsAt (arrow i p) p q ∧ label i.1 q ≠ 0 ∧
    ∀ r, (grid _ _).Adj p r → r ≠ q → label i.1 r ≠ 0 → f r < f q) ∧
  ∀ p q, (grid _ _).Adj p q → label i.1 p ≠ 0 → label i.1 q ≠ 0 →
    label i.1 p ≠ label i.1 q → f p ≠ f q

private theorem rules_iff {i : MakaroInstance} {L : List Coord} {F D : Table}
    (hl : ∀ p : Coord, p ∈ L ↔ p.1 < rows i.1 ∧ p.2 < cols i.1) :
    rules i L F D ↔ localRules i (fun p => lookup F (coord p)) (fun p => lookup D (coord p)) := by
  have hall (P : Coord → Prop) : (∀ p ∈ L, P p) ↔ ∀ p : Cell i, P (coord p) := by
    refine ⟨fun h p => h _ ((hl _).2 ⟨p.1.isLt, p.2.isLt⟩), fun h p hp => ?_⟩
    exact h (⟨p.1, ((hl p).1 hp).1⟩, ⟨p.2, ((hl p).1 hp).2⟩)
  have hex (P : Coord → Prop) : (∃ p ∈ L, P p) ↔ ∃ p : Cell i, P (coord p) := by
    simpa using not_congr (hall fun p => ¬ P p)
  simp only [rules, hall, hex, localRules, neighbours, points, coord, lookup, label, arrow,
    PointsAt, grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, ne_eq, Prod.ext_iff,
    Fin.ext_iff]

/-! ### Soundness -/

private theorem soundLocal {i : MakaroInstance} {f d : Cell i → ℕ} (h : localRules i f d) :
    (∀ p q, label i.1 p ≠ 0 → label i.1 p = label i.1 q → (roomGraph i.1).Reachable p q) ∧
    Solves i f := by
  obtain ⟨-, hstep, hinj, harr, hadj⟩ := h
  -- Following decreasing depths ends at a cell numbered one.
  have root (p : Cell i) (hp : label i.1 p ≠ 0) :
      ∃ r, label i.1 r = label i.1 p ∧ f r = 1 ∧ (roomGraph i.1).Reachable p r := by
    induction p using WellFounded.induction (measure d).wf with
    | h p ih =>
      rcases (hstep p hp).2 with e | ⟨-, q, he, ha, hd⟩
      · exact ⟨p, rfl, e, .rfl⟩
      obtain ⟨r, hr, hf, hq⟩ := ih q hd (he ▸ hp : label i.1 q ≠ 0)
      have edge : (roomGraph i.1).Adj p q := by
        rw [roomGraph, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj]
        exact ⟨ha, ha.ne, Or.inr he⟩
      exact ⟨r, hr.trans he, hf, edge.reachable.trans hq⟩
  refine ⟨?_, ?_, hinj, harr, hadj⟩
  · intro p q hp he
    obtain ⟨r, hr, hfr, hpr⟩ := root p hp
    obtain ⟨s, hs, hfs, hqs⟩ := root q (he ▸ hp)
    have ers : r = s := by
      by_contra ne
      exact hinj r s (hr ▸ hp) (hs.trans (he.symm.trans hr.symm)) ne (hfr.trans hfs.symm)
    subst s
    exact hpr.trans hqs.symm
  · intro p hp
    refine ⟨(hstep p hp).1, ?_⟩
    -- Every number from one through `f p` is represented in the room of `p`.
    let S := Finset.univ.filter fun q => label i.1 q = label i.1 p
    have sub : Finset.Icc 1 (f p) ⊆ S.image f := by
      intro k hk
      obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
      have down (n : ℕ) (hn : k ≤ n) : n ∈ S.image f → k ∈ S.image f := by
        induction n, hn using Nat.le_induction with
        | base => exact id
        | succ n hn ih =>
          intro hmem
          obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp hmem
          have he := (Finset.mem_filter.mp hq).2
          rcases (hstep q (he ▸ hp)).2 with e | ⟨⟨r, hr, er⟩, -⟩
          · omega
          · exact ih (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hr.trans he⟩, by omega⟩)
      exact down _ hkp (Finset.mem_image.mpr ⟨p, by simp [S], rfl⟩)
    simpa [Nat.card_Icc, roomSize, S] using (Finset.card_le_card sub).trans Finset.card_image_le

private theorem sound {i : MakaroInstance} {c : Cert} (hc : check i c) :
    WellFormed i ∧ MakaroFeasible i := by
  obtain ⟨h, w, L, F, D⟩ := c
  change shape i h w ∧ covers h w L ∧ rules i L F D at hc
  obtain ⟨⟨hh, hw, hr, hcols, hb, hrows, hdir⟩, hl, htest⟩ := hc
  have he : cols i.1 = w := by
    apply hcols
    have hpos : 0 < i.1.length := hr.symm ▸ hh
    cases eq : i.1 with
    | nil => simp [eq] at hpos
    | cons => simp
  subst w
  subst h
  have hlocal := (rules_iff (i := i) ((covers_iff hh hw).mp hl)).mp htest
  obtain ⟨hconn, hsol⟩ := soundLocal hlocal
  exact ⟨⟨⟨hh, hw, hcols, hconn⟩, hb, hrows, hdir, hlocal.1⟩, _, hsol⟩

/-! ### Constructing a certificate -/

-- An injective filling of a room by numbers in its interval hits the entire interval.
private theorem hits {i : MakaroInstance} {f : Cell i → ℕ} (hs : Solves i f)
    (p : Cell i) (hp : label i.1 p ≠ 0) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ roomSize i p) :
    ∃ q, label i.1 q = label i.1 p ∧ f q = k := by
  let S := Finset.univ.filter fun q => label i.1 q = label i.1 p
  have mem (q) : q ∈ S ↔ label i.1 q = label i.1 p := by simp [S]
  have inj : Set.InjOn f ↑S := by
    intro q hq r hr eq
    have hq' := (mem q).mp hq
    by_contra ne
    exact hs.2.1 q r (hq' ▸ hp) (((mem r).mp hr).trans hq'.symm) ne eq
  have e : S.image f = Finset.Icc 1 (roomSize i p) := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
      have he := (mem q).mp hq
      apply Finset.mem_Icc.mpr
      simpa only [roomSize, he] using hs.1 q (he ▸ hp)
    · rw [Finset.card_image_iff.mpr inj, Nat.card_Icc, Nat.add_sub_cancel]
      exact le_rfl
  have hm : k ∈ S.image f := e.symm ▸ Finset.mem_Icc.mpr ⟨hk, hk'⟩
  simpa only [Finset.mem_image, mem] using hm

private theorem completeLocal {i : MakaroInstance} (hw : WellFormed i) (hf : MakaroFeasible i) :
    ∃ f d : Cell i → ℕ, localRules i f d ∧
      (∀ p, f p ≤ Fintype.card (Cell i)) ∧ ∀ p, d p ≤ Fintype.card (Cell i) := by
  classical
  obtain ⟨g, hg⟩ := hf
  -- The rules impose no bound on the black cells; write zero there.
  let f (p : Cell i) := if label i.1 p = 0 then 0 else g p
  have white (p : Cell i) (h : label i.1 p ≠ 0) : f p = g p := ite_eq_right h
  have hroot (p : Cell i) : ∃ r, label i.1 p ≠ 0 → label i.1 r = label i.1 p ∧ g r = 1 := by
    by_cases hp : label i.1 p = 0
    · exact ⟨p, fun h => (h hp).elim⟩
    · obtain ⟨r, hr⟩ := hits hg p hp 1 le_rfl ((hg.1 p hp).1.trans (hg.1 p hp).2)
      exact ⟨r, fun _ => hr⟩
  choose root hr using hroot
  let G := roomGraph i.1
  let d (p : Cell i) := G.dist p (root p)
  have reach (p : Cell i) (hp : label i.1 p ≠ 0) : G.Reachable p (root p) :=
    hw.1.2.2.2 p _ hp (hr p hp).1.symm
  refine ⟨f, d, ⟨hw.2.2.2.2, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    rw [white p hp]
    obtain ⟨hlo, hhi⟩ := hg.1 p hp
    refine ⟨hlo, or_iff_not_imp_left.mpr fun hne => ⟨?_, ?_⟩⟩
    · obtain ⟨q, hq, he⟩ := hits hg p hp (g p - 1) (by omega) (by omega)
      exact ⟨q, hq, by rw [white q (hq ▸ hp)]; omega⟩
    · obtain ⟨path, he⟩ := (reach p hp).exists_walk_length_eq_dist
      have pne : p ≠ root p := fun eq => hne (eq ▸ (hr p hp).2 : g p = 1)
      generalize er : root p = r at path he pne
      cases path with
      | nil => exact (pne rfl).elim
      | @cons _ q _ ha walk =>
        rw [SimpleGraph.Walk.length_cons] at he
        change (roomGraph i.1).Adj p q at ha
        rw [roomGraph, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj] at ha
        have hq : label i.1 q = label i.1 p := ha.2.2.elim Eq.symm id
        have hqr := hr q (hq ▸ hp)
        have eq : root q = root p := by
          by_contra ne
          exact hg.2.1 _ _ ((hqr.1.trans hq) ▸ hp)
            ((hr p hp).1.trans (hqr.1.trans hq).symm) ne (hqr.2.trans (hr p hp).2.symm)
        refine ⟨q, hq, ha.1, ?_⟩
        unfold d
        rw [eq, er, ← he]
        exact Nat.lt_succ_of_le (SimpleGraph.dist_le walk)
  · intro p q hp he ne
    rw [white p hp, white q (he ▸ hp)]
    exact hg.2.1 p q hp he ne
  · intro p hp
    obtain ⟨q, hq, hwq, hmax⟩ := hg.2.2.1 p hp
    refine ⟨q, hq, hwq, fun r hadj ne hwr => ?_⟩
    rw [white r hwr, white q hwq]
    exact hmax r hadj ne hwr
  · intro p q ha hp hq ne
    rw [white p hp, white q hq]
    exact hg.2.2.2 p q ha hp hq ne
  · intro p
    unfold f
    split
    · exact Nat.zero_le _
    · rename_i hp
      exact (hg.1 p hp).2.trans (Finset.card_le_univ _)
  · intro p
    by_cases h : G.Reachable p (root p)
    · obtain ⟨path, he⟩ := h.exists_walk_length_eq_dist
      have hs := (SimpleGraph.Walk.isPath_def path).mp (path.isPath_of_length_eq_dist he)
      have hb := hs.length_le_card
      rw [SimpleGraph.Walk.length_support, he] at hb
      exact (Nat.le_succ _).trans hb
    · have hz : d p = 0 := by
        by_contra ne
        exact h (SimpleGraph.Reachable.of_dist_ne_zero ne)
      exact hz ▸ Nat.zero_le _

private def table {i : MakaroInstance} (f : Cell i → ℕ) : Table :=
  List.ofFn fun r => List.ofFn fun c => f (r, c)

private theorem readTable {i : MakaroInstance} (f : Cell i → ℕ) (p : Cell i) :
    lookup (table f) (coord p) = f p := by
  simp [lookup, table, coord, List.getD, p.1.isLt, p.2.isLt]

private noncomputable def positions (i : MakaroInstance) : List Coord :=
  (Finset.univ : Finset (Cell i)).toList.map coord

private theorem memPositions {i : MakaroInstance} (p : Coord) :
    p ∈ positions i ↔ p.1 < rows i.1 ∧ p.2 < cols i.1 := by
  simp only [positions, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.isLt, q.2.isLt⟩
  · exact fun h => ⟨(⟨p.1, h.1⟩, ⟨p.2, h.2⟩), rfl⟩

private noncomputable def certificate (i : MakaroInstance) (f d : Cell i → ℕ) : Cert :=
  (rows i.1, cols i.1, positions i, table f, table d)

private theorem complete {i : MakaroInstance} {f d : Cell i → ℕ} (hw : WellFormed i)
    (h : localRules i f d) : check i (certificate i f d) := by
  obtain ⟨⟨hh, hw, hcols, -⟩, hb, hrows, hdir, -⟩ := hw
  refine ⟨⟨hh, hw, rfl, hcols, hb, hrows, hdir⟩,
    (covers_iff hh hw).mpr (memPositions (i := i)), ?_⟩
  apply (rules_iff (i := i) memPositions).mpr
  simpa only [certificate, readTable] using h

/-! ### Size of the certificate -/

private theorem areaBound {x : Bits} {i : MakaroInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) : Fintype.card (Cell i) ≤ x.length := by
  have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
    (decode_pair_fields hx).1
  have eq : i.1.map List.length = i.1.map (fun _ => cols i.1) :=
    List.map_congr_left hw.1.2.2.1
  rw [eq, List.map_const', List.sum_replicate, smul_eq_mul] at h
  have hs := length_frames x
  simp only [Cell, Fintype.card_prod, Fintype.card_fin, rows]
  omega

open MaximumWeightConnectedSubgraph (length_encode_list_le)

private theorem tableBound {i : MakaroInstance} {f : Cell i → ℕ} {n : ℕ}
    (ha : Fintype.card (Cell i) ≤ n) (hh : rows i.1 ≤ n)
    (hf : ∀ p, f p ≤ Fintype.card (Cell i)) :
    (bitEncode (table f)).length ≤ 2 * n * (2 * n + 1) + n := by
  have hb (row) (hr : row ∈ table f) : (bitEncode row).length ≤ cols i.1 * (2 * n + 1) := by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hr
    apply (list_nat_encode_length_le _ n ?_).trans
    · simp
    intro a h
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp h
    exact Nat.size_le.mpr (lt_of_le_of_lt ((hf _).trans ha) Nat.lt_two_pow_self)
  apply (length_encode_list_le _ _ hb).trans
  simp only [table, List.length_ofFn]
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at ha
  nlinarith [Nat.mul_le_mul_right (2 * n + 1) ha]

private theorem certificateBound {x : Bits} {i : MakaroInstance} {f d : Cell i → ℕ}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : ∀ p, f p ≤ Fintype.card (Cell i))
    (hd : ∀ p, d p ≤ Fintype.card (Cell i)) :
    (bitEncode (certificate i f d)).length ≤ 30 * (x.length + 1) ^ 2 := by
  have ha := areaBound hx hw
  have hw' : rows i.1 * cols i.1 ≤ x.length := by
    simpa only [Cell, Fintype.card_prod, Fintype.card_fin] using ha
  have hh : rows i.1 ≤ x.length := decoded_fst_list_length_le hx
  have hc : cols i.1 ≤ x.length := (Nat.le_mul_of_pos_left _ hw.1.1).trans hw'
  have small (a : ℕ) (h : a ≤ x.length) : a.size ≤ x.length :=
    Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)
  have hpos : (bitEncode (positions i)).length ≤ x.length * (2 * (3 * x.length + 1) + 1) := by
    refine (length_encode_list_le (3 * x.length + 1) _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rintro ⟨r, c⟩ hm
      obtain ⟨hr, hcol⟩ := (memPositions _).mp hm
      have := small r (hr.le.trans hh)
      have := small c (hcol.le.trans hc)
      change (delimit (bitEncode r) ++ bitEncode c).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      omega
    · simpa only [positions, List.length_map, Finset.length_toList, Finset.card_univ] using ha
  have hF := tableBound ha hh hf
  have hD := tableBound ha hh hd
  have h₁ := small _ hh
  have h₂ := small _ hc
  change (delimit (bitEncode (rows i.1)) ++ (delimit (bitEncode (cols i.1)) ++
    (delimit (bitEncode (positions i)) ++ (delimit (bitEncode (table f)) ++
      bitEncode (table d))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-! ### The verifier on arbitrary bitstrings -/

private def verify (v : Bits → Bool) (z : Bits × Bits) : Bool :=
  (bitDecode (α := MakaroInstance) z.1).isSome && (bitDecode (α := Cert) z.2).isSome &&
    v (delimit z.1 ++ z.2)

private theorem polyVerify {v : Bits → Bool} (hv : IsPolyTime v) : IsPolyTime (verify v) := by
  have ht : PolyDecodable Table := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hi : PolyDecodable MakaroInstance := polyDecodable_prod ht ht
  have hc : PolyDecodable Cert := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod ht ht)))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hi _ hX) (hc _ hW)) ((polyPack hX hW).comp hv)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **MAKARO belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem makaro_mem_NP : makaroDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, ev⟩ := testCheck
  refine ⟨Polynomial.C 30 * (Polynomial.X + 1) ^ 2, verify v, polyVerify hv, fun x => ?_⟩
  cases hx : bitDecode (α := MakaroInstance) x with
  | none => simp [makaroDec, hx, verify]
  | some i =>
    simp only [makaroDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hs⟩
      obtain ⟨f, d, hl, hf, hd⟩ := completeLocal hw hs
      refine ⟨bitEncode (certificate i f d), ?_, ?_⟩
      · simpa using certificateBound hx hw hf hd
      · have h := (ev _ (i, certificate i f d)
          (decodePacked hx (bitDecode_bitEncode _))).2 (complete hw hl)
        simp [verify, hx, h]
    · rintro ⟨w, -, hw⟩
      simp only [verify, Bool.and_eq_true] at hw
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hw.1.2
      exact sound ((ev _ (i, c) (decodePacked hx hc)).mp hw.2)

end MetaMathlibExt.Complexity.NPComplete.Makaro
