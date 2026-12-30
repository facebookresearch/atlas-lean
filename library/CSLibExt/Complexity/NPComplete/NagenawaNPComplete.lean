/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NagenawaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NAGENAWA is NP-complete

The verifier guesses the rectangles and ranks witnessing connectivity within each region.
For hardness, alternating rows of the board restrict the vertical sides to widely spaced
columns. A numbered row between them cannot afford a whole horizontal side. Each rectangle
therefore spans the board, and a region consisting of one row with extra cells in specified
columns counts the selected columns of an exact hitting set.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Nagenawa

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open SimpleGraph

/-! ### Lists of coordinates and counts -/

private abbrev Point := ℕ × ℕ

private def points (m n : ℕ) : List Point := List.range m ×ˢ List.range n

private theorem mem_points {p : Point} {m n : ℕ} : p ∈ points m n ↔ p.1 < m ∧ p.2 < n := by
  cases p
  simp [points]

private theorem points_nodup (m n : ℕ) : (points m n).Nodup := by
  change ((List.range m).flatMap fun r => (List.range n).map (Prod.mk r)).Nodup
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2),
    List.nodup_range.imp ?_⟩
  intro a b hab x hx hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, he⟩ := List.mem_map.mp hy
  exact hab (Prod.mk.inj he).1.symm

private def label (i : NagenawaInstance) (p : Point) : ℕ := (i.1.getD p.1 []).getD p.2 0

private def loc {i : NagenawaInstance} (p : Cell i) : Point := (p.1, p.2)

private theorem loc_inj {i : NagenawaInstance} : Function.Injective (loc (i := i)) := by
  intro p q h
  exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)

private theorem mem_loc {i : NagenawaInstance} (p : Cell i) : loc p ∈ points (rows i) (cols i) :=
  mem_points.mpr ⟨p.1.isLt, p.2.isLt⟩

private theorem exists_loc {i : NagenawaInstance} {p : Point} (h : p ∈ points (rows i) (cols i)) :
    ∃ q : Cell i, loc q = p :=
  ⟨(⟨p.1, (mem_points.mp h).1⟩, ⟨p.2, (mem_points.mp h).2⟩), rfl⟩

private def visited (S : List Loop) (p : Point) : Prop := ∃ L ∈ S, Crosses L p.1 p.2

private def covered (i : NagenawaInstance) (S : List Loop) (k : ℕ) : Set Point :=
  {p | p ∈ points (rows i) (cols i) ∧ label i p = k ∧ visited S p}

private theorem count_eq (i : NagenawaInstance) (S : List Loop) (k : ℕ) :
    {p : Cell i | region i p = k ∧ ∃ L ∈ S, Crosses L p.1 p.2}.ncard =
      (covered i S k).ncard := by
  refine Set.ncard_congr (fun p _ => loc p) (fun p h => ⟨mem_loc p, h⟩)
    (fun _ _ _ _ h => loc_inj h) ?_
  rintro p ⟨hp, h⟩
  obtain ⟨q, rfl⟩ := exists_loc (i := i) hp
  exact ⟨q, h, rfl⟩

private theorem list_ncard {α : Type} {l : List α} (h : l.Nodup) :
    {x | x ∈ l}.ncard = l.length := by
  classical
  rw [show {x | x ∈ l} = (l.toFinset : Set α) by ext; simp,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup h]

/-! ### Polynomial-time list operations used by both constructions -/

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawGet (d : β) {l : α → List β} {j : α → ℕ} (hl : PolyRaw l) (hj : PolyRaw j) :
    PolyRaw (fun a => (l a).getD (j a) d) := by
  have hd : PolyRaw (fun v : List β => v.headD d) := by
    refine ⟨_, polyIte polyIsEmpty (Complexity.KeyTheorems.PHCollapse.polyConst (bitEncode d))
      polyFirstFrame, ?_⟩
    rintro (_ | ⟨b, t⟩)
    · rfl
    · rw [PolyRaw.encode_cons, firstFrame_delimit, ite_eq_right]
      · rfl
      · intro h
        have := congrArg List.length (List.isEmpty_iff.mp h)
        simp [length_delimit] at this
  refine (((hl.pair hj).comp PolyRaw.dropTakeOne).comp hd).congr fun a => ?_
  change (((l a).drop (j a)).take 1).headD d = _
  by_cases h : j a < (l a).length
  · rw [List.getD_eq_getElem _ _ h, List.drop_eq_getElem_cons h]; rfl
  · rw [List.getD_eq_default _ _ (by omega), List.drop_eq_nil_of_le (by omega)]; rfl

private theorem rawFilter {l : α → List β} {q : α → β → Bool} (hl : PolyRaw l)
    (hq : PolyRaw (fun p : α × β => q p.1 p.2)) : PolyRaw (fun a => (l a).filter (q a)) := by
  refine (PolyRaw.listFlatMap (f := fun a x => if q a x then [x] else []) hl
    (hq.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b t ih => cases hb : q a b <;> simp [hb, ih]

private theorem rawEq {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => decide (x a = y a)) := (hx.pair hy).comp PolyRaw.natEq

private theorem rawLt {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => decide (x a < y a)) := (hx.pair hy).comp PolyRaw.natLt

private theorem rawAll {l : α → List β} {q : α → β → Bool} (hl : PolyRaw l)
    (hq : PolyRaw (fun p : α × β => q p.1 p.2)) : PolyRaw (fun a => (l a).all (q a)) :=
  (rawEq ((rawFilter (q := q) hl hq).comp PolyRaw.length) (hl.comp PolyRaw.length)).congr
    fun a => by rw [Bool.eq_iff_iff]; simp [List.length_filter_eq_length_iff]

private theorem rawAny {l : α → List β} {q : α → β → Bool} (hl : PolyRaw l)
    (hq : PolyRaw (fun p : α × β => q p.1 p.2)) : PolyRaw (fun a => (l a).any (q a)) :=
  (rawLt (PolyRaw.const 0) ((rawFilter (q := q) hl hq).comp PolyRaw.length)).congr
    fun a => by rw [Bool.eq_iff_iff]; simp [List.length_filter_pos_iff]

private theorem rawFst {f : α → β × γ} (h : PolyRaw f) : PolyRaw (fun a => (f a).1) :=
  h.comp PolyRaw.fst

private theorem rawSnd {f : α → β × γ} (h : PolyRaw f) : PolyRaw (fun a => (f a).2) :=
  h.comp PolyRaw.snd

private theorem rawLength {l : α → List β} (h : PolyRaw l) : PolyRaw (fun a => (l a).length) :=
  h.comp PolyRaw.length

private theorem rawRange {l : α → List β} (h : PolyRaw l) :
    PolyRaw (fun a => List.range (l a).length) := h.comp PolyRaw.rangeLength

private theorem rawFlatten {l : α → List (List β)} (h : PolyRaw l) :
    PolyRaw (fun a => (l a).flatten) := h.comp PolyRaw.flatten

private theorem rawZip {l : α → List β} (h : PolyRaw l) :
    PolyRaw (fun a => (l a).zipIdx) := h.comp PolyRaw.zipIdx

private theorem rawIdx [BEq β] [LawfulBEq β] (he : PolyRaw (fun p : β × β => p.1 == p.2))
    {l : α → List β} {x : α → β} (hl : PolyRaw l) (hx : PolyRaw x) :
    PolyRaw (fun a => (l a).idxOf (x a)) := by
  have hh := rawFilter (q := fun a (p : β × ℕ) => p.1 == x a) (rawZip hl)
    (((rawFst PolyRaw.snd).pair (PolyRaw.fst.comp hx)).comp he)
  have h := PolyRaw.listMap (f := fun _ (p : β × ℕ) => p.2) hh (rawSnd PolyRaw.snd)
  refine (rawGet 0 (h.append (rawLength hl).singleton) (PolyRaw.const 0)).congr fun a => ?_
  suffices ∀ (s : List β) (k : ℕ),
      ((((s.zipIdx k).filter fun p => p.1 == x a).map Prod.snd) ++ [k + s.length]).getD 0 0 =
        k + s.idxOf (x a) by simpa using this (l a) 0
  intro s
  induction s with
  | nil => simp
  | cons b t ih =>
    intro k
    cases hb : b == x a
    · simpa [List.idxOf_cons, hb, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (k + 1)
    · simp [List.idxOf_cons, hb]

private theorem rawNot {p : α → Bool} (h : PolyRaw p) : PolyRaw (fun a => !(p a)) :=
  PolyRaw.boolOp (fun x _ => !x) h (PolyRaw.const true)

private theorem rawLe {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => decide (x a ≤ y a)) :=
  (rawNot (rawLt hy hx)).congr fun a => by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, not_lt]

private theorem rawPoint {p q : α → Point} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw (fun a => p a == q a) :=
  (PolyRaw.boolOp Bool.and (rawEq (rawFst hp) (rawFst hq))
    (rawEq (rawSnd hp) (rawSnd hq))).congr fun a => by rw [Bool.eq_iff_iff]; simp [Prod.ext_iff]

private theorem rawPointIdx {l : α → List Point} {x : α → Point} (hl : PolyRaw l) (hx : PolyRaw x) :
    PolyRaw (fun a => (l a).idxOf (x a)) := rawIdx (rawPoint PolyRaw.fst PolyRaw.snd) hl hx

private theorem rawNatIdx {l : α → List ℕ} {x : α → ℕ} (hl : PolyRaw l) (hx : PolyRaw x) :
    PolyRaw (fun a => (l a).idxOf (x a)) :=
  rawIdx (PolyRaw.natEq.congr fun p => (beq_eq_decide p.1 p.2).symm) hl hx

private theorem rawPoints {m n : α → ℕ} (hm : PolyRaw (fun a => List.range (m a)))
    (hn : PolyRaw (fun a => List.range (n a))) : PolyRaw (fun a => points (m a) (n a)) :=
  PolyRaw.listFlatMap (f := fun a r => (List.range (n a)).map (Prod.mk r)) hm
    (PolyRaw.listMap (f := fun (p : α × ℕ) c => (p.2, c)) (PolyRaw.fst.comp hn)
      ((rawSnd PolyRaw.fst).pair PolyRaw.snd))

end

-- Decompose list programs into the closure lemmas for maps on canonical encodings.
local macro "raw" : tactic => `(tactic|
  with_reducible repeat' first
    | exact PolyRaw.id
    | exact PolyRaw.const _
    | apply rawFst | apply rawSnd | apply rawLength | apply rawGet | apply rawRange
    | apply rawZip | apply rawFlatten | apply rawPoints | apply rawPointIdx | apply rawNatIdx
    | apply rawLt | apply rawEq | apply rawLe | apply rawPoint
    | apply PolyRaw.boolOp Bool.and | apply PolyRaw.boolOp Bool.or | apply rawNot
    | apply rawAny | apply rawAll | apply rawFilter | apply PolyRaw.listMap
    | apply PolyRaw.natAdd | apply PolyRaw.natSub | apply PolyRaw.natMul | apply PolyRaw.natDiv
    | apply PolyRaw.pair)

/-! ### Connectivity certificates -/

private def step (p q : Point) : Bool :=
  ((decide (p.1 + 1 = q.1) || decide (q.1 + 1 = p.1)) && decide (p.2 = q.2)) ||
  ((decide (p.2 + 1 = q.2) || decide (q.2 + 1 = p.2)) && decide (p.1 = q.1))

private theorem step_iff {i : NagenawaInstance} {p q : Cell i} :
    step (loc p) (loc q) = true ↔ (grid (rows i) (cols i)).Adj p q := by
  simp only [step, grid, boxProd_adj, pathGraph_adj, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, loc, Fin.val_inj]
  grind

-- Ranks need not be distinct. Only strict descent to a single root matters, so a shortest
-- path distance works even if many cells are at the same distance from the root.
private def descent (ps : List Point) (f : Point → ℕ) (k : ℕ) (d : Point → ℕ) : Prop :=
  ∃ o ∈ ps, f o = k ∧ ∀ p ∈ ps, f p = k →
    p = o ∨ ∃ q ∈ ps, f q = k ∧ step p q = true ∧ d q < d p

private theorem connected_of_descent {i : NagenawaInstance} {k : ℕ} {d : Point → ℕ}
    (h : descent (points (rows i) (cols i)) (label i) k d) :
    ((grid (rows i) (cols i)).induce {p | region i p = k}).Connected := by
  obtain ⟨o, ho, hok, hf⟩ := h
  obtain ⟨a, rfl⟩ := exists_loc (i := i) ho
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨a, hok⟩, fun b => ?_⟩
  induction b using WellFounded.induction (measure (fun b : {p : Cell i // region i p = k} =>
      d (loc b.val))).wf with
  | h b ih =>
    rcases hf _ (mem_loc b.val) b.property with h | ⟨q, hq, hqk, hs, hd⟩
    · have e : b = ⟨a, hok⟩ := Subtype.ext (loc_inj h)
      rw [e]
    · obtain ⟨c, rfl⟩ := exists_loc (i := i) hq
      exact (ih ⟨c, hqk⟩ hd).trans (Adj.reachable (induce_adj.mpr (step_iff.mp hs).symm))

private def rankTest (i : NagenawaInstance) (k : ℕ) (ds : List ℕ) : Bool :=
  let ps := points (rows i) (cols i)
  ps.any fun o => decide (label i o = k) && ps.all fun p =>
    !decide (label i p = k) || ((p == o) || ps.any fun q =>
      decide (label i q = k) && (step p q && decide (ds.getD (ps.idxOf q) 0 <
        ds.getD (ps.idxOf p) 0)))

private theorem rankTest_iff {i : NagenawaInstance} {k : ℕ} {ds : List ℕ} :
    rankTest i k ds = true ↔ descent (points (rows i) (cols i)) (label i) k
      (fun p => ds.getD ((points (rows i) (cols i)).idxOf p) 0) := by
  simp [rankTest, descent, imp_iff_not_or]

private theorem rawRank : PolyRaw (fun p : NagenawaInstance × ℕ × List ℕ =>
    rankTest p.1 p.2.1 p.2.2) := by
  simp only [rankTest, rows, cols, label, step, List.headD_eq_getD]
  raw
  all_goals apply rawEq <;> raw

private theorem rank_exists {i : NagenawaInstance} {k : ℕ}
    (h : ((grid (rows i) (cols i)).induce {p | region i p = k}).Connected) :
    ∃ ds, rankTest i k ds = true ∧ ds.length ≤ rows i * cols i ∧
      ∀ v ∈ ds, v < rows i * cols i := by
  classical
  let V := {p : Cell i // region i p = k}
  let G := (grid (rows i) (cols i)).induce {p | region i p = k}
  obtain ⟨o⟩ := h.nonempty
  let ps := points (rows i) (cols i)
  let d (p : Point) := if e : ∃ v : V, loc v.val = p then G.dist o e.choose else 0
  have de (v : V) : d (loc v.val) = G.dist o v := by
    have e : ∃ w : V, loc w.val = loc v.val := ⟨v, rfl⟩
    rw [show d (loc v.val) = G.dist o e.choose from dite_eq_left e,
      show e.choose = v from Subtype.ext (loc_inj e.choose_spec)]
  have atLoc (v : V) : (ps.map d).getD (ps.idxOf (loc v.val)) 0 = G.dist o v := by
    have hi := List.idxOf_lt_length_of_mem (mem_loc v.val)
    rw [List.getD_eq_getElem _ _ (by simpa [ps] using hi), List.getElem_map,
      List.getElem_idxOf, de]
  have hc : Fintype.card V ≤ rows i * cols i := by
    simpa [Cell] using Fintype.card_subtype_le (fun p : Cell i => region i p = k)
  refine ⟨ps.map d, rankTest_iff.mpr ?_, by simp [ps, points, List.length_product], ?_⟩
  · refine ⟨loc o.val, mem_loc o.val, o.property, fun p hp hk => ?_⟩
    obtain ⟨v, rfl⟩ := exists_loc (i := i) hp
    let w : V := ⟨v, hk⟩
    by_cases hw : w = o
    · exact .inl (congrArg (fun a : V => loc a.val) hw)
    obtain ⟨u, hu, he⟩ := exists_parent h hw
    refine .inr ⟨loc u.val, mem_loc u.val, u.property, step_iff.mpr (induce_adj.mp hu), ?_⟩
    change (ps.map d).getD (ps.idxOf (loc u.val)) 0 < (ps.map d).getD (ps.idxOf (loc w.val)) 0
    rw [atLoc, atLoc, ← he]
    exact Nat.lt_succ_self _
  · intro v hv
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    unfold d
    split
    next e =>
      obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist o e.choose
      exact (hw ▸ (w.isPath_of_length_eq_dist hw).length_lt : G.dist o e.choose <
        Fintype.card V).trans_le hc
    next => exact (Fintype.card_pos_iff.mpr ⟨o⟩).trans_le hc

/-! ### Loop verifier -/

private def valid (i : NagenawaInstance) (L : Loop) : Bool :=
  decide (L.1 < L.2.2.1) && (decide (L.2.2.1 < rows i) &&
    (decide (L.2.1 < L.2.2.2) && decide (L.2.2.2 < cols i)))

private def corner (L : Loop) (p : Point) : Bool :=
  (decide (p.1 = L.1) || decide (p.1 = L.2.2.1)) &&
    (decide (p.2 = L.2.1) || decide (p.2 = L.2.2.2))

private def horizontal (L : Loop) (p : Point) : Bool :=
  (decide (p.1 = L.1) || decide (p.1 = L.2.2.1)) &&
    (decide (L.2.1 ≤ p.2) && decide (p.2 + 1 ≤ L.2.2.2))

private def vertical (L : Loop) (p : Point) : Bool :=
  (decide (p.2 = L.2.1) || decide (p.2 = L.2.2.2)) &&
    (decide (L.1 ≤ p.1) && decide (p.1 + 1 ≤ L.2.2.1))

private def separate (L M : Loop) (p : Point) : Bool :=
  !(corner L p && corner M p) &&
    (!(horizontal L p && horizontal M p) && !(vertical L p && vertical M p))

private def fit (i : NagenawaInstance) (S : List Loop) : Bool :=
  (List.range S.length).all fun a => (List.range S.length).all fun b =>
    !decide (a < b) || (points (rows i) (cols i)).all fun p =>
      separate (S.getD a (0, 0, 0, 0)) (S.getD b (0, 0, 0, 0)) p

private theorem fit_iff {i : NagenawaInstance} {S : List Loop}
    (h : ∀ L ∈ S, IsLoop (rows i) (cols i) L) : fit i S = true ↔ S.Pairwise Compatible := by
  have sep (L M : Loop) (p : Point) : separate L M p = true ↔
      ¬ (IsCorner L p.1 p.2 ∧ IsCorner M p.1 p.2) ∧
      ¬ (HasHorizontalEdge L p.1 p.2 ∧ HasHorizontalEdge M p.1 p.2) ∧
      ¬ (HasVerticalEdge L p.1 p.2 ∧ HasVerticalEdge M p.1 p.2) := by
    simp only [separate, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      corner, horizontal, vertical,
      Bool.or_eq_true, decide_eq_true_eq, IsCorner, HasHorizontalEdge, HasVerticalEdge]
  simp only [fit, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, decide_eq_true_eq, ← imp_iff_not_or, List.pairwise_iff_getElem, sep]
  constructor
  · intro ht a b ha hb hab r c
    by_cases hp : r < rows i ∧ c < cols i
    · have e := ht a ha b hb hab (r, c) (mem_points.mpr hp)
      rwa [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at e
    have hv := h _ (List.getElem_mem ha)
    unfold IsLoop at hv
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
      simp only [IsCorner, HasHorizontalEdge, HasVerticalEdge] at e <;> omega
  · intro ht a ha b hb hab p _
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    exact ht a b ha hb hab p.1 p.2

private def hit (L : Loop) (p : Point) : Bool :=
  ((decide (p.1 = L.1) || decide (p.1 = L.2.2.1)) &&
    (decide (L.2.1 ≤ p.2) && decide (p.2 ≤ L.2.2.2))) ||
  ((decide (p.2 = L.2.1) || decide (p.2 = L.2.2.2)) &&
    (decide (L.1 ≤ p.1) && decide (p.1 ≤ L.2.2.1)))

private def tally (i : NagenawaInstance) (S : List Loop) (k : ℕ) : ℕ :=
  ((points (rows i) (cols i)).filter fun p =>
    decide (label i p = k) && S.any fun L => hit L p).length

private theorem tally_eq (i : NagenawaInstance) (S : List Loop) (k : ℕ) :
    tally i S k = (covered i S k).ncard := by
  unfold tally
  rw [← list_ncard ((points_nodup _ _).filter _)]
  congr 1
  ext p
  simp [covered, visited, hit, Crosses]

private abbrev Cert := List Loop × List (List ℕ)

private def check (i : NagenawaInstance) (w : Cert) : Bool :=
  decide (0 < rows i) && (decide (0 < cols i) &&
  ((i.1.all fun r => decide (r.length = cols i)) &&
  ((i.1.all fun r => r.all fun k => decide (k < i.2.length)) &&
  (((List.range i.2.length).all fun k => rankTest i k (w.2.getD k [])) &&
  ((i.2.all fun e => e.1 || decide (e.2 = 0)) &&
  ((w.1.all (valid i)) && (fit i w.1 &&
  (List.range i.2.length).all fun k => !(i.2.getD k (false, 0)).1 ||
    decide (tally i w.1 k = (i.2.getD k (false, 0)).2))))))))

private theorem check_iff {i : NagenawaInstance} {w : Cert} : check i w = true ↔
    0 < rows i ∧ 0 < cols i ∧ (∀ r ∈ i.1, r.length = cols i) ∧
    (∀ r ∈ i.1, ∀ k ∈ r, k < i.2.length) ∧
    (∀ k < i.2.length, rankTest i k (w.2.getD k []) = true) ∧
    (∀ e ∈ i.2, e.1 = false → e.2 = 0) ∧ Solves i w.1 := by
  have he (b : Bool) (P : Prop) : (b = true ∨ P) ↔ (b = false → P) := by cases b <;> simp
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      ← imp_iff_not_or, valid, IsLoop, tally_eq, Solves,
    count_eq]
  simp only [he, Bool.not_eq_true]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun h => and_congr (fit_iff h) Iff.rfl

private theorem check_sound (i : NagenawaInstance) (w : Cert) (h : check i w = true) :
    WellFormed i ∧ NagenawaFeasible i := by
  obtain ⟨hr, hc, hw, hb, hd, he, hs⟩ := check_iff.mp h
  exact ⟨⟨hr, hc, hw, hb, fun k hk => connected_of_descent (rankTest_iff.mp (hd k hk)), he⟩,
    w.1, hs⟩

private theorem loop_bound {i : NagenawaInstance} {S : List Loop} (h : Solves i S) :
    S.length ≤ rows i * cols i := by
  let f (L : Loop) : Point := (L.1, L.2.1)
  have hn : (S.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine h.2.1.imp fun {L M} hc he => ?_
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact (hc L.1 L.2.1).1 ⟨⟨.inl rfl, .inl rfl⟩, .inl h₁, .inl h₂⟩
  have hs : (S.map f).toFinset ⊆ (points (rows i) (cols i)).toFinset := by
    intro p hp
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨a, b, c, d⟩ := h.1 L hL
    exact List.mem_toFinset.mpr (mem_points.mpr ⟨a.trans b, c.trans d⟩)
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hn, List.toFinset_card_of_nodup (points_nodup _ _)] at hc
  simpa [points, List.length_product] using hc

private theorem col_bound {x : List Bool} {i : NagenawaInstance} (hx : bitDecode x = some i) :
    cols i ≤ x.length := by
  obtain ⟨rs, es⟩ := i
  obtain ⟨u, v, rfl, hu, _⟩ := decoded_pair_parts hx
  cases rs with
  | nil => exact Nat.zero_le _
  | cons r rs =>
    have h := decoded_list_length_le (ListChecks.bitDecode_firstFrame_of_bitDecode_eq_cons hu)
    have hf := length_frames u
    change r.length ≤ _
    rw [List.length_append, length_delimit]
    omega

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  2 * (X * X * (2 * (7 * X + 3) + 1)) + 1 + X * (2 * (X * X * (2 * (X * X) + 1)) + 1)

private theorem check_complete (x : List Bool) (i : NagenawaInstance) (hx : bitDecode x = some i)
    (h : WellFormed i ∧ NagenawaFeasible i) :
    ∃ w, check i w = true ∧ (bitEncode w).length ≤ budget.eval x.length := by
  classical
  obtain ⟨⟨hr, hc, hw, hb, hg, he⟩, S, hs⟩ := h
  have hd : ∀ k, ∃ ds : List ℕ, k < i.2.length → rankTest i k ds = true ∧
      ds.length ≤ rows i * cols i ∧ ∀ v ∈ ds, v < rows i * cols i := by
    intro k
    by_cases hk : k < i.2.length
    · obtain ⟨d, h⟩ := rank_exists (hg k hk)
      exact ⟨d, fun _ => h⟩
    · exact ⟨[], fun e => (hk e).elim⟩
  choose d hd using hd
  let D := (List.range i.2.length).map d
  refine ⟨(S, D), check_iff.mpr ⟨hr, hc, hw, hb, ?_, he, hs⟩, ?_⟩
  · intro k hk
    change rankTest i k (D.getD k []) = true
    simp only [D, List.getD_eq_getElem _ _ (show k < D.length by simpa [D] using hk),
      List.getElem_map, List.getElem_range, (hd k hk).1]
  have h₁ : rows i ≤ x.length := decoded_fst_list_length_le hx
  have h₂ := col_bound hx
  have h₃ : i.2.length ≤ x.length := decoded_snd_list_length_le hx
  have harea := Nat.mul_le_mul h₁ h₂
  have small (a : ℕ) (ha : a < x.length) : a.size ≤ x.length :=
    Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
  have hS := MinimumEquivalentDigraph.length_encode_list_le S (7 * x.length + 3) (by
    intro L hL
    obtain ⟨a, b, c, e⟩ := hs.1 L hL
    have t₁ := small _ (a.trans (b.trans_le h₁))
    have t₂ := small _ (b.trans_le h₁)
    have t₃ := small _ (c.trans (e.trans_le h₂))
    have t₄ := small _ (e.trans_le h₂)
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    omega)
  have hD := MinimumEquivalentDigraph.length_encode_list_le D
    (x.length * x.length * (2 * (x.length * x.length) + 1)) (by
      intro ds hds
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hds
      obtain ⟨_, hl, hv⟩ := hd k (List.mem_range.mp hk)
      exact bounded_nat_list_encode_length_le _ _ (hl.trans harea)
        fun v h => (hv v h).trans_le harea)
  have hS' := hS.trans (Nat.mul_le_mul_right _ ((loop_bound hs).trans harea))
  have hD' := hD.trans (Nat.mul_le_mul_right _ (show D.length ≤ x.length by simpa [D] using h₃))
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  simp [budget]
  omega

private theorem rawFit : PolyRaw (fun p : NagenawaInstance × List Loop => fit p.1 p.2) := by
  simp only [fit, rows, cols, separate, corner, horizontal, vertical, List.headD_eq_getD]
  raw

private theorem rawTally : PolyRaw (fun p : NagenawaInstance × List Loop × ℕ =>
    tally p.1 p.2.1 p.2.2) := by
  simp only [tally, rows, cols, label, hit, List.headD_eq_getD]
  raw
  apply rawEq <;> raw

private theorem rawCheck : PolyRaw (fun p : NagenawaInstance × Cert => check p.1 p.2) := by
  have hr : PolyRaw (fun a : (NagenawaInstance × Cert) × ℕ =>
      (a.1.1, a.2, a.1.2.2.getD a.2 [])) := by raw
  have ht : PolyRaw (fun a : (NagenawaInstance × Cert) × ℕ =>
      (a.1.1, a.1.2.1, a.2)) := by raw
  have hf : PolyRaw (fun a : NagenawaInstance × Cert => (a.1, a.2.1)) := by raw
  simp only [check, rows, cols, List.headD_eq_getD]
  raw
  all_goals first
    | exact hf.comp rawFit
    | exact hr.comp rawRank
    | exact ht.comp rawTally
    | unfold valid; simp only [rows, cols, List.headD_eq_getD]; raw

private theorem membership : nagenawaDec ∈ NP := by
  classical
  have di : PolyDecodable NagenawaInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  have dc : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have ci : PolyCanonical NagenawaInstance :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
      (polyCanonical_list (polyCanonical_prod polyCanonical_bool polyCanonical_nat))
  have cc : PolyCanonical Cert :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
      (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  let readI := fun x => (bitDecode (α := NagenawaInstance) x).elim ([], []) id
  let readC := fun x => (bitDecode (α := Cert) x).elim ([], []) id
  have hi : IsPolyTime readI := PolyRaw.decodeElim ci di PolyRaw.id _
  have hc : IsPolyTime readC := PolyRaw.decodeElim cc dc PolyRaw.id _
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ NagenawaFeasible i) (check := check)
    (R := fun x w => check (readI x) (readC w)) (fun x => ?_) ?_ di dc ?_ budget
    check_sound check_complete
  · cases hx : bitDecode (α := NagenawaInstance) x <;> simp [nagenawaDec, hx]
  · intro x w i c hx hw
    simp [readI, readC, hx, hw]
  · intro X W hX hW
    exact (((PolyRaw.of_bits (hX.comp hi)).pair (PolyRaw.of_bits (hW.comp hc))).comp
      rawCheck).isPolyTime

/-! ### Reduction from exact hitting set

There are three tracks per occurrence, not per element of the binary-encoded universe.
The witness uses a rectangle from the first to the second or third track of each triple.
Only the second track of an element's first occurrence is tested. The first numbered row
counts all selected tracks; each subsequent one counts them again, together with one extra
cell (a tooth in the preceding row) for each element of a listed set.
-/

private abbrev Family := List (List ℕ)

private def size (F : Family) := F.flatten.length
private def gap (F : Family) := 2 * size F + 2
private def width (F : Family) := 3 * size F * gap F + 1
private def lastRow (F : Family) := 2 * F.length + 4
private def cells (F : Family) := points (lastRow F + 1) (width F)
private def track (F : Family) (x : ℕ) := (3 * F.flatten.idxOf x + 1) * gap F
private def onTrack (F : Family) (c : ℕ) := decide (c / gap F * gap F = c)
private def testRow (F : Family) (r : ℕ) :=
  decide (0 < r) && (decide (r < lastRow F) && decide (2 * (r / 2) = r))
private def extra (F : Family) (r : ℕ) : List ℕ :=
  if decide (r = 2) then [] else F.getD (r / 2 - 2) []
private def tooth (F : Family) (r c : ℕ) : Bool :=
  (extra F r).any fun x => decide (track F x = c)
private def target (F : Family) (r : ℕ) := 2 * size F + if decide (r = 2) then 0 else 1

-- A region is named by its leftmost cell on the numbered row, or by its only cell.
private def root (F : Family) (p : Point) : Point :=
  if testRow F p.1 then (p.1, 0)
  else if testRow F (p.1 + 1) && tooth F (p.1 + 1) p.2 then (p.1 + 1, 0)
  else p

private def number (F : Family) (p : Point) : Bool × ℕ :=
  if testRow F p.1 then (true, target F p.1)
  else (decide (0 < p.1) && (decide (p.1 < lastRow F) && !onTrack F p.2), 0)

private def roots (F : Family) : List Point := (cells F).filter fun p => root F p == p

private def board (F : Family) : NagenawaInstance :=
  ((List.range (lastRow F + 1)).map fun r => (List.range (width F)).map fun c =>
    (roots F).idxOf (root F (r, c)), (roots F).map (number F))

private theorem test_iff {F : Family} {r : ℕ} : testRow F r = true ↔
    0 < r ∧ r < lastRow F ∧ 2 * (r / 2) = r := by simp [testRow]

private theorem in_cells {F : Family} {p : Point} :
    p ∈ cells F ↔ p.1 ≤ lastRow F ∧ p.2 < width F := by
  rw [cells, mem_points, Nat.lt_succ_iff]

private theorem test_root {F : Family} {r : ℕ} (hr : testRow F r = true) (c : ℕ) :
    root F (r, c) = (r, 0) := by simp [root, hr]

private theorem root_cases (F : Family) (p : Point) : root F p = p ∨
    (testRow F (root F p).1 = true ∧ (root F p).2 = 0) := by
  unfold root
  split
  next h => exact .inr ⟨h, rfl⟩
  split
  next h => exact .inr ⟨(Bool.and_eq_true _ _ |>.mp h).1, rfl⟩
  exact .inl rfl

private theorem root_test_iff {F : Family} {r : ℕ} (hr : testRow F r = true) (p : Point) :
    root F p = (r, 0) ↔ p.1 = r ∨ (p.1 + 1 = r ∧ tooth F r p.2 = true) := by
  have := test_iff.mp hr
  by_cases h : testRow F p.1 = true
  · have := test_iff.mp h
    simp only [root, h, ↓reduceIte, Prod.mk.injEq, and_true]
    omega
  · have hn : p.1 ≠ r := fun e => h (e ▸ hr)
    have ne : p ≠ (r, 0) := fun eq => hn (congrArg Prod.fst eq)
    by_cases e : p.1 + 1 = r
    · cases ht : tooth F r p.2 <;> simp [root, h, hn, e, hr, ht, ne]
    · simp only [root, h, Bool.false_eq_true, ↓reduceIte, hn, e, false_and, or_self, iff_false]
      split
      · exact fun he => e (Prod.mk.inj he).1
      · exact ne

private theorem single_root {F : Family} {p q : Point} (h : testRow F p.1 ≠ true)
    (he : root F q = p) : q = p := by
  rcases root_cases F q with e | e
  · exact e.symm.trans he
  · rw [he] at e
    exact (h e.1).elim

private theorem mem_roots {F : Family} {p : Point} :
    p ∈ roots F ↔ p ∈ cells F ∧ root F p = p := by simp [roots]

private theorem test_mem {F : Family} {r : ℕ} (h : testRow F r = true) : (r, 0) ∈ roots F :=
  mem_roots.mpr ⟨in_cells.mpr ⟨(test_iff.mp h).2.1.le, Nat.succ_pos _⟩, test_root h _⟩

private theorem root_mem {F : Family} {p : Point} (hp : p ∈ cells F) : root F p ∈ roots F := by
  rcases root_cases F p with h | ⟨ht, hz⟩
  · rw [h]
    exact mem_roots.mpr ⟨hp, h⟩
  · have h := test_mem ht
    rwa [← hz] at h

private theorem dims (F : Family) : rows (board F) = lastRow F + 1 ∧
    cols (board F) = width F := by
  simp [rows, cols, board, List.range_succ_eq_map]

private theorem ps_board (F : Family) : points (rows (board F)) (cols (board F)) = cells F := by
  rw [(dims F).1, (dims F).2]; rfl

private theorem label_board {F : Family} {p : Point} (hp : p ∈ cells F) :
    label (board F) p = (roots F).idxOf (root F p) := by
  obtain ⟨hr, hc⟩ := mem_points.mp hp
  have h : p.1 < (board F).1.length := hr.trans_eq (dims F).1.symm
  rw [label, List.getD_eq_getElem _ _ h]
  simp only [board, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]

private theorem label_iff {F : Family} {p : Point} (hp : p ∈ cells F) (q : Point) :
    label (board F) p = (roots F).idxOf q ↔ root F p = q := by
  rw [label_board hp, List.idxOf_inj (root_mem hp)]

private theorem index_spec {F : Family} {p : Point} (hp : p ∈ roots F) :
    (roots F).idxOf p < (board F).2.length ∧
    (board F).2.getD ((roots F).idxOf p) (false, 0) = number F p := by
  have hl : (roots F).idxOf p < (board F).2.length := by
    simpa [board] using List.idxOf_lt_length_of_mem hp
  refine ⟨hl, ?_⟩
  rw [List.getD_eq_getElem _ _ hl]
  simp only [board, List.getElem_map, List.getElem_idxOf]

private theorem index_surj {F : Family} {k : ℕ} (hk : k < (board F).2.length) :
    ∃ p ∈ roots F, (roots F).idxOf p = k := by
  have h : k < (roots F).length := by simpa [board] using hk
  have hn : (roots F).Nodup := (points_nodup _ _).filter _
  exact ⟨(roots F)[k], List.getElem_mem h, List.get_idxOf hn ⟨k, h⟩⟩

private theorem root_descent {F : Family} {o : Point} (ho : o ∈ roots F) :
    descent (cells F) (label (board F)) ((roots F).idxOf o)
      (fun p => 2 * p.2 + (o.1 - p.1)) := by
  obtain ⟨ho, he⟩ := mem_roots.mp ho
  refine ⟨o, ho, (label_iff ho o).mpr he, fun p hp h => ?_⟩
  rw [label_iff hp] at h
  by_cases ht : testRow F o.1 = true
  · obtain ⟨r, c⟩ := o
    change testRow F r = true at ht
    rw [test_root ht] at he
    obtain rfl := (Prod.mk.inj he).2
    have hb := in_cells.mp hp
    have hr := test_iff.mp ht
    have aux (j : ℕ) (hj : j < width F) : (r, j) ∈ cells F ∧
        label (board F) (r, j) = (roots F).idxOf (r, 0) := by
      have hm : (r, j) ∈ cells F := in_cells.mpr ⟨hr.2.1.le, hj⟩
      exact ⟨hm, (label_iff hm _).mpr (test_root ht j)⟩
    rcases (root_test_iff ht p).mp h with ha | ⟨ha, _⟩
    · by_cases hc : p.2 = 0
      · exact .inl (Prod.ext ha hc)
      obtain ⟨hm, hi⟩ := aux (p.2 - 1) (by omega)
      refine .inr ⟨_, hm, hi, ?_, ?_⟩ <;> simp [step] <;> omega
    · obtain ⟨hm, hi⟩ := aux p.2 hb.2
      refine .inr ⟨_, hm, hi, ?_, ?_⟩ <;> simp [step] <;> omega
  · exact .inl (single_root ht h)

private theorem board_wf (F : Family) : WellFormed (board F) := by
  refine ⟨by rw [(dims F).1]; omega, by rw [(dims F).2]; exact Nat.succ_pos _,
    ?_, ?_, fun k hk => ?_, ?_⟩
  · intro r hr
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    rw [(dims F).2, List.length_map, List.length_range]
  · intro r hr k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
    exact (index_spec (root_mem (F := F) (p := (a, b)) (mem_points.mpr
      ⟨List.mem_range.mp ha, List.mem_range.mp hb⟩))).1
  · obtain ⟨p, hp, rfl⟩ := index_surj hk
    apply connected_of_descent (d := fun q => 2 * q.2 + (p.1 - q.1))
    rw [ps_board]
    exact root_descent hp
  · intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    unfold number
    split <;> simp

/-! ### No horizontal side can lie in the interior -/

private def marks (F : Family) (S : List Loop) (o : Point) : Set Point :=
  {p | p ∈ cells F ∧ root F p = o ∧ visited S p}

private theorem marks_finite (F : Family) (S : List Loop) (o : Point) :
    (marks F S o).Finite := (List.finite_toSet _).subset fun _ h => h.1

private theorem marks_eq (F : Family) (S : List Loop) (o : Point) :
    covered (board F) S ((roots F).idxOf o) = marks F S o := by
  ext p
  simp only [covered, marks, Set.mem_ofPred_eq, ps_board]
  exact and_congr_right fun h => and_congr (label_iff h o) Iff.rfl

private def satisfies (F : Family) (S : List Loop) : Prop :=
  ∀ p ∈ roots F, (number F p).1 = true → (marks F S p).ncard = (number F p).2

private theorem solves_iff (F : Family) (S : List Loop) : Solves (board F) S ↔
    (∀ L ∈ S, IsLoop (lastRow F + 1) (width F) L) ∧ S.Pairwise Compatible ∧ satisfies F S := by
  simp only [Solves, (dims F).1, (dims F).2, count_eq]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · intro h p hp
    have he := h _ (index_spec hp).1
    rwa [(index_spec hp).2, marks_eq] at he
  · intro h k hk
    obtain ⟨p, hp, rfl⟩ := index_surj hk
    rw [(index_spec hp).2, marks_eq]
    exact h p hp

private theorem gap_pos (F : Family) : 0 < gap F := Nat.succ_pos _

private theorem on_mul (F : Family) (j : ℕ) : onTrack F (j * gap F) = true := by
  simp [onTrack, Nat.mul_div_cancel _ (gap_pos F)]

private theorem spaced {F : Family} {a b : ℕ} (ha : onTrack F a = true)
    (hb : onTrack F b = true) (hab : a < b) : a + gap F ≤ b := by
  simp only [onTrack, decide_eq_true_eq] at ha hb
  have h : a / gap F < b / gap F := by
    apply Nat.lt_of_mul_lt_mul_right (a := gap F)
    rwa [ha, hb]
  have he := Nat.mul_le_mul_right (gap F) (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul, ha, hb] at he

private theorem guard_track {F : Family} {S : List Loop} (hs : satisfies F S)
    {r c : ℕ} (hr : 0 < r) (hr' : r < lastRow F) (hg : testRow F r ≠ true)
    (hc : c < width F) (hv : visited S (r, c)) : onTrack F c = true := by
  by_cases ht : tooth F (r + 1) c = true
  · obtain ⟨x, _, he⟩ := List.any_eq_true.mp ht
    have e : track F x = c := of_decide_eq_true he
    rw [← e]
    exact on_mul _ _
  by_contra hn
  rw [Bool.not_eq_true] at hn
  have hp : (r, c) ∈ cells F := in_cells.mpr ⟨hr'.le, hc⟩
  have he : root F (r, c) = (r, c) := by simp [root, hg, ht]
  have hn' : number F (r, c) = (true, 0) := by simp [number, hg, hr, hr', hn]
  have h := hs _ (mem_roots.mpr ⟨hp, he⟩)
  rw [hn'] at h
  have hpos := (Set.ncard_pos (marks_finite F S (r, c))).mpr ⟨(r, c), hp, he, hv⟩
  exact hpos.ne' (h rfl)

private theorem count_test {F : Family} {S : List Loop} (hs : satisfies F S)
    {r : ℕ} (h : testRow F r = true) : (marks F S (r, 0)).ncard = target F r := by
  have ht := hs _ (test_mem h)
  simpa [number, h] using ht

-- A guard row has no two consecutive usable cells. On a test row the two ends of a
-- horizontal side must continue into a neighboring guard row, so the side alone would
-- cover more cells than the clue permits.
private theorem no_side {F : Family} {S : List Loop} (hs : satisfies F S) {r a b s : ℕ}
    (hr : 0 < r) (hr' : r < lastRow F) (hab : a < b) (hb : b < width F)
    (side : ∀ c, a ≤ c → c ≤ b → visited S (r, c))
    (hadj : s + 1 = r ∨ r + 1 = s) (va : visited S (s, a)) (vb : visited S (s, b)) : False := by
  by_cases ht : testRow F r = true
  · have hr₂ := test_iff.mp ht
    have hl : lastRow F = 2 * F.length + 4 := rfl
    have hg : testRow F s ≠ true := fun e => by have := test_iff.mp e; omega
    have ha := guard_track hs (by omega) (by omega) hg (hab.trans hb) va
    have hb' := guard_track hs (by omega) (by omega) hg hb vb
    have hgap := spaced ha hb' hab
    let f : ℕ → Point := fun j => (r, a + j)
    have hin : Function.Injective f := fun _ _ e => Nat.add_left_cancel (Prod.mk.inj e).2
    have sub : {p | p ∈ (List.range (gap F)).map f} ⊆ marks F S (r, 0) := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have := List.mem_range.mp hj
      exact ⟨in_cells.mpr ⟨hr'.le, show a + j < width F by omega⟩, test_root ht _,
        side _ (Nat.le_add_right _ _) (by omega)⟩
    have h := Set.ncard_le_ncard sub (marks_finite _ _ _)
    rw [list_ncard (List.nodup_range.map hin), List.length_map, List.length_range,
      count_test hs ht] at h
    unfold gap target at h
    split at h <;> omega
  · have ha := guard_track hs hr hr' ht (hab.trans hb) (side a le_rfl hab.le)
    have ha' := guard_track hs hr hr' ht (by omega : a + 1 < width F)
      (side (a + 1) (by omega) hab)
    have := spaced ha ha' (by omega)
    unfold gap at this
    omega

private theorem spans {F : Family} {S : List Loop} (h : Solves (board F) S) :
    ∀ L ∈ S, L.1 = 0 ∧ L.2.2.1 = lastRow F := by
  obtain ⟨hv, _, hs⟩ := (solves_iff F S).mp h
  intro L hL
  obtain ⟨hr, he, hc, hb⟩ := hv L hL
  have top (c : ℕ) (a : L.2.1 ≤ c) (b : c ≤ L.2.2.2) : visited S (L.1, c) :=
    ⟨L, hL, .inl ⟨.inl rfl, a, b⟩⟩
  have bot (c : ℕ) (a : L.2.1 ≤ c) (b : c ≤ L.2.2.2) : visited S (L.2.2.1, c) :=
    ⟨L, hL, .inl ⟨.inr rfl, a, b⟩⟩
  have left (r : ℕ) (a : L.1 ≤ r) (b : r ≤ L.2.2.1) : visited S (r, L.2.1) :=
    ⟨L, hL, .inr ⟨.inl rfl, a, b⟩⟩
  have right (r : ℕ) (a : L.1 ≤ r) (b : r ≤ L.2.2.1) : visited S (r, L.2.2.2) :=
    ⟨L, hL, .inr ⟨.inr rfl, a, b⟩⟩
  constructor
  · by_contra hn
    exact no_side hs (by omega) (by omega) hc hb top (.inr rfl)
      (left _ (by omega) hr) (right _ (by omega) hr)
  · by_contra hn
    exact no_side hs (by omega) (by omega) hc hb bot (.inl (Nat.sub_add_cancel (by omega)))
      (left (L.2.2.1 - 1) (by omega) (by omega)) (right _ (by omega) (by omega))

/-! ### Counting the selected columns -/

private def sides (S : List Loop) := S.map (fun L => L.2.1) ++ S.map (fun L => L.2.2.2)

private theorem mem_sides {S : List Loop} {c : ℕ} :
    c ∈ sides S ↔ ∃ L ∈ S, c = L.2.1 ∨ c = L.2.2.2 := by
  simp only [sides, List.mem_append, List.mem_map]
  grind

private theorem sides_lt {F : Family} {S : List Loop}
    (hv : ∀ L ∈ S, IsLoop (lastRow F + 1) (width F) L) {c : ℕ}
    (hc : c ∈ sides S) : c < width F := by
  obtain ⟨L, hL, rfl | rfl⟩ := mem_sides.mp hc <;> have := hv L hL <;> unfold IsLoop at this <;>
    omega

private theorem interior {F : Family} {S : List Loop}
    (ht : ∀ L ∈ S, L.1 = 0 ∧ L.2.2.1 = lastRow F) {r c : ℕ} (hr : 0 < r)
    (he : r < lastRow F) : visited S (r, c) ↔ c ∈ sides S := by
  rw [mem_sides]
  refine exists_congr fun L => and_congr_right fun hL => ?_
  simp only [Crosses, (ht L hL).1, (ht L hL).2]
  omega

private theorem track_inj {F : Family} {x y : ℕ} (hx : x ∈ F.flatten)
    (h : track F x = track F y) : x = y := by
  have := Nat.eq_of_mul_eq_mul_right (gap_pos F) h
  apply (List.idxOf_inj hx).mp
  omega

private def agrees (F : Family) (S : List Loop) (W : Finset ℕ) : Prop :=
  ∀ x ∈ F.flatten, x ∈ W ↔ track F x ∈ sides S

private theorem marks_count {F : Family} {S : List Loop} {W : Finset ℕ}
    (hv : ∀ L ∈ S, IsLoop (lastRow F + 1) (width F) L)
    (ht : ∀ L ∈ S, L.1 = 0 ∧ L.2.2.1 = lastRow F) (hw : agrees F S W)
    {r : ℕ} (hr : testRow F r = true) (hn : (extra F r).Nodup)
    (hm : ∀ x ∈ extra F r, x ∈ F.flatten) :
    (marks F S (r, 0)).ncard = (sides S).toFinset.card + ((extra F r).filter (· ∈ W)).length := by
  let A : Set Point := Prod.mk r '' (↑(sides S).toFinset : Set ℕ)
  let t := (extra F r).filter (· ∈ W)
  let f (x : ℕ) : Point := (r - 1, track F x)
  let B : Set Point := f '' {x | x ∈ t}
  obtain ⟨hpos, hlt, heven⟩ := test_iff.mp hr
  have hprev : 0 < r - 1 := by omega
  have hprev' : r - 1 < lastRow F := by omega
  have eq : marks F S (r, 0) = A ∪ B := by
    ext p
    constructor
    · rintro ⟨hp, he, hu⟩
      rcases (root_test_iff hr p).mp he with h | ⟨h, htooth⟩
      · refine .inl ⟨p.2, List.mem_toFinset.mpr ?_, Prod.ext h.symm rfl⟩
        exact (interior ht (h.symm ▸ hpos) (h.symm ▸ hlt)).mp hu
      · obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp htooth
        have ec := of_decide_eq_true hc
        have e : f x = p := Prod.ext (show r - 1 = p.1 by omega) ec
        refine .inr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true ((hw _ (hm x hx)).mpr ?_)⟩, e⟩
        exact (interior ht hprev hprev').mp (show visited S (f x) by rwa [e])
    · rintro (⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩)
      · have h := List.mem_toFinset.mp hc
        exact ⟨in_cells.mpr ⟨hlt.le, sides_lt hv h⟩, test_root hr _,
          (interior ht hpos hlt).mpr h⟩
      · obtain ⟨hx, hwx⟩ := List.mem_filter.mp hx
        have h := (hw _ (hm x hx)).mp (of_decide_eq_true hwx)
        exact ⟨in_cells.mpr ⟨hprev'.le, sides_lt hv h⟩,
          (root_test_iff hr _).mpr (.inr ⟨Nat.sub_add_cancel hpos,
            List.any_eq_true.mpr ⟨x, hx, decide_eq_true rfl⟩⟩), (interior ht hprev hprev').mpr h⟩
  have dis : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, _, rfl⟩ ⟨x, _, h⟩
    have : r - 1 = r := (Prod.mk.inj h).1
    omega
  have ha : A.ncard = (sides S).toFinset.card := by
    unfold A
    rw [Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Set.ncard_coe_finset]
  have hf : Set.InjOn f {x | x ∈ t} := fun _ hx _ _ e =>
    track_inj (hm _ (List.mem_filter.mp hx).1) (Prod.mk.inj e).2
  have hb : B.ncard = t.length := hf.ncard_image.trans (list_ncard (hn.filter _))
  rw [eq, Set.ncard_union_eq dis (Set.Finite.image _ (Finset.finite_toSet _))
    (Set.Finite.image _ (List.finite_toSet _)), ha, hb]

private theorem baseline (F : Family) : testRow F 2 = true := by
  rw [test_iff, lastRow]; omega

private theorem listed {F : Family} {r : ℕ} (h : testRow F r = true) (hr : r ≠ 2) :
    extra F r ∈ F := by
  have := test_iff.mp h
  unfold lastRow at this
  simp only [extra, decide_eq_true_eq, hr, ↓reduceIte]
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

private theorem extract {i : ExactHittingSet.ExactHittingSetInstance}
    (hi : ExactHittingSet.WellFormed i)
    (h : NagenawaFeasible (board i.2)) : ExactHittingSet.ExactHittingSetFeasible i := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨hv, _, hs⟩ := (solves_iff _ _).mp hS
  let W := i.2.flatten.toFinset.filter fun x => track i.2 x ∈ sides S
  have hw : agrees i.2 S W := fun x hx => by simp [W, hx]
  have count {r : ℕ} (hr : testRow i.2 r = true) := marks_count hv (spans hS) hw hr
  have hb := count (baseline i.2) (by simp [extra]) (by simp [extra])
  rw [count_test hs (baseline i.2)] at hb
  have base : 2 * size i.2 = (sides S).toFinset.card := by simpa [target, extra] using hb
  refine ⟨W, ?_, fun s h => ?_⟩
  · intro x hx
    obtain ⟨s, hs, hx⟩ := List.mem_flatten.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
    exact (hi s hs).2 x hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
    let r := 2 * j + 4
    have hr : testRow i.2 r = true := by rw [test_iff, lastRow]; unfold r; omega
    have hn : r ≠ 2 := by unfold r; omega
    have he : extra i.2 r = i.2[j] := by
      simp only [extra, decide_eq_true_eq, hn, ↓reduceIte, show r / 2 - 2 = j by unfold r; omega]
      exact List.getD_eq_getElem _ _ hj
    have hc := count hr (he.symm ▸ (hi _ h).1) (by
      rw [he]; exact fun x hx => List.mem_flatten.mpr ⟨_, h, hx⟩)
    rw [count_test hs hr, he, ← base] at hc
    simp [target, hn] at hc
    exact hc.symm

/-! ### Drawing a solution from a hitting set -/

private def pick (F : Family) (W : Finset ℕ) (j : ℕ) :=
  3 * j + if F.flatten.getD j 0 ∈ W then 1 else 2

private theorem pick_bounds (F : Family) (W : Finset ℕ) (j : ℕ) :
    3 * j < pick F W j ∧ pick F W j < 3 * j + 3 := by
  unfold pick
  split <;> omega

private def draw (F : Family) (W : Finset ℕ) (j : ℕ) : Loop :=
  (0, 3 * j * gap F, lastRow F, pick F W j * gap F)

private def drawing (F : Family) (W : Finset ℕ) := (List.range (size F)).map (draw F W)

private theorem drawing_valid (F : Family) (W : Finset ℕ) :
    ∀ L ∈ drawing F W, IsLoop (lastRow F + 1) (width F) L := by
  intro L hL
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hL
  have hj' := List.mem_range.mp hj
  have hp := pick_bounds F W j
  exact ⟨by change 0 < 2 * F.length + 4; omega, Nat.lt_succ_self _,
    Nat.mul_lt_mul_of_pos_right hp.1 (gap_pos F),
    Nat.lt_succ_of_le (Nat.mul_le_mul_right (gap F) (show pick F W j ≤ 3 * size F by omega))⟩

private theorem drawing_spans (F : Family) (W : Finset ℕ) :
    ∀ L ∈ drawing F W, L.1 = 0 ∧ L.2.2.1 = lastRow F := by
  intro L hL
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hL
  exact ⟨rfl, rfl⟩

private theorem drawing_fit (F : Family) (W : Finset ℕ) :
    (drawing F W).Pairwise Compatible := by
  rw [drawing, List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {j k} hj r c => ?_
  have h₁ := pick_bounds F W j
  have h₂ := pick_bounds F W k
  have h := Nat.mul_lt_mul_of_pos_right (show pick F W j < 3 * k by omega) (gap_pos F)
  have a := Nat.mul_lt_mul_of_pos_right h₁.1 (gap_pos F)
  have b := Nat.mul_lt_mul_of_pos_right h₂.1 (gap_pos F)
  simp only [draw, IsCorner, HasHorizontalEdge, HasVerticalEdge]
  omega

private theorem drawing_count (F : Family) (W : Finset ℕ) :
    (sides (drawing F W)).toFinset.card = 2 * size F := by
  have hn : (sides (drawing F W)).Nodup := by
    simp only [sides, drawing, List.map_map, Function.comp_def, draw, List.nodup_append]
    refine ⟨List.nodup_range.map ?_, List.nodup_range.map ?_, ?_⟩
    · intro j k h
      have := Nat.eq_of_mul_eq_mul_right (gap_pos F) h
      omega
    · intro j k h
      have := Nat.eq_of_mul_eq_mul_right (gap_pos F) h
      have := pick_bounds F W j
      have := pick_bounds F W k
      omega
    · intro a ha b hb h
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
      have := Nat.eq_of_mul_eq_mul_right (gap_pos F) h
      have := pick_bounds F W k
      omega
  rw [List.toFinset_card_of_nodup hn]
  simp [sides, drawing, two_mul]

private theorem drawing_agrees (F : Family) (W : Finset ℕ) : agrees F (drawing F W) W := by
  intro x hx
  have hj := List.idxOf_lt_length_of_mem hx
  have key : F.flatten.getD (F.flatten.idxOf x) 0 = x := by
    rw [List.getD_eq_getElem _ _ hj, List.getElem_idxOf]
  rw [mem_sides]
  constructor
  · intro h
    exact ⟨_, List.mem_map.mpr ⟨F.flatten.idxOf x, List.mem_range.mpr hj, rfl⟩,
      .inr (by simp only [draw, pick, key, h, ↓reduceIte, track])⟩
  · rintro ⟨L, hL, h⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hL
    simp only [draw, track] at h
    rcases h with h | h
    · have := Nat.eq_of_mul_eq_mul_right (gap_pos F) h
      omega
    · have he := Nat.eq_of_mul_eq_mul_right (gap_pos F) h
      have := pick_bounds F W j
      obtain rfl : j = F.flatten.idxOf x := by omega
      unfold pick at he
      rw [key] at he
      split at he <;> first | assumption | omega

private theorem drawing_track {F : Family} {W : Finset ℕ} {c : ℕ}
    (hc : c ∈ sides (drawing F W)) : onTrack F c = true := by
  obtain ⟨L, hL, e⟩ := mem_sides.mp hc
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hL
  rcases e with rfl | rfl <;> exact on_mul _ _

private theorem realize {i : ExactHittingSet.ExactHittingSetInstance}
    (hi : ExactHittingSet.WellFormed i) (hw : ExactHittingSet.ExactHittingSetFeasible i) :
    NagenawaFeasible (board i.2) := by
  obtain ⟨W, _, hh⟩ := hw
  have hv := drawing_valid i.2 W
  have ht := drawing_spans i.2 W
  refine ⟨drawing i.2 W, (solves_iff _ _).mpr ⟨hv, drawing_fit _ _, ?_⟩⟩
  rintro ⟨r, c⟩ hp hnum
  by_cases hr : testRow i.2 r = true
  · have he := (mem_roots.mp hp).2
    rw [test_root hr] at he
    obtain rfl := (Prod.mk.inj he).2
    have count := marks_count hv ht (drawing_agrees i.2 W) hr
    by_cases h : r = 2
    · subst r
      rw [count (by simp [extra]) (by simp [extra]), drawing_count]
      simp [extra, number, hr, target]
    · have hs := listed hr h
      rw [count (hi _ hs).1 (fun x hx => List.mem_flatten.mpr ⟨_, hs, hx⟩), drawing_count, hh _ hs]
      simp [number, hr, target, h]
  · simp only [number, hr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at hnum
    have he : marks i.2 (drawing i.2 W) (r, c) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨_, h, hu⟩
      obtain rfl := single_root hr h
      have he := drawing_track ((interior ht hnum.1 hnum.2.1).mp hu)
      exact Bool.false_ne_true (hnum.2.2.symm.trans he)
    rw [he, Set.ncard_empty]
    simp [number, hr]

/-! ### Computing the board in polynomial time -/

private theorem rawTest {α : Type} [BitstringEncoding α] {f : α → Family} {r : α → ℕ}
    (hf : PolyRaw f) (hr : PolyRaw r) : PolyRaw (fun a => testRow (f a) (r a)) := by
  have h : PolyRaw (fun p : Family × ℕ => testRow p.1 p.2) := by
    unfold testRow lastRow
    raw
  exact (hf.pair hr).comp h

private theorem rawTooth : PolyRaw (fun p : Family × Point => tooth p.1 (p.2.1 + 1) p.2.2) := by
  unfold tooth
  apply rawAny
  · unfold extra
    apply PolyRaw.ite <;> raw
  · apply rawEq
    · unfold track gap size
      raw
    · raw

private theorem rawRoot : PolyRaw (fun p : Family × Point => root p.1 p.2) := by
  unfold root
  apply PolyRaw.ite
  · apply rawTest <;> raw
  · exact (rawFst PolyRaw.snd).pair (PolyRaw.const _)
  · apply PolyRaw.ite
    · exact PolyRaw.boolOp Bool.and (rawTest PolyRaw.fst ((rawFst PolyRaw.snd).comp
        PolyRaw.succ)) rawTooth
    · exact ((rawFst PolyRaw.snd).comp PolyRaw.succ).pair (PolyRaw.const _)
    · exact PolyRaw.snd

private theorem rawNumber : PolyRaw (fun p : Family × Point => number p.1 p.2) := by
  unfold number
  apply PolyRaw.ite
  · apply rawTest <;> raw
  · apply PolyRaw.pair
    · exact PolyRaw.const true
    · unfold target size
      apply PolyRaw.natAdd
      · raw
      · apply PolyRaw.ite <;> raw
  · apply PolyRaw.pair
    · unfold lastRow onTrack gap size
      raw
    · exact PolyRaw.const 0

private theorem rawHeight : PolyRaw (fun F : Family => List.range (lastRow F + 1)) := by
  refine PolyRaw.range (by unfold lastRow; raw) (2 * Polynomial.X + 5) fun F => ?_
  have := PolyRaw.length_le_encode_list F
  simp [lastRow]
  omega

private theorem rawWidth : PolyRaw (fun F : Family => List.range (width F)) := by
  have hw : PolyRaw (fun l : List ℕ => List.range (3 * l.length * (2 * l.length + 2) + 1)) := by
    refine PolyRaw.range (by raw) (3 * Polynomial.X * (2 * Polynomial.X + 2) + 1) fun l => ?_
    have h := PolyRaw.length_le_encode_list l
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (by omega)) _
  exact PolyRaw.flatten.comp hw

private theorem rawRoots : PolyRaw roots := by
  have hc : PolyRaw cells := rawPoints (m := fun F => lastRow F + 1) (n := width)
    rawHeight rawWidth
  exact rawFilter (q := fun F p => root F p == p) hc (rawPoint rawRoot PolyRaw.snd)

private theorem rawBoard : PolyRaw board := by
  have row : PolyRaw (fun p : Family × ℕ => (List.range (width p.1)).map fun c =>
      (roots p.1).idxOf (root p.1 (p.2, c))) := by
    have h : PolyRaw (fun p : (Family × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) := by raw
    exact PolyRaw.listMap (f := fun (p : Family × ℕ) c => (roots p.1).idxOf (root p.1 (p.2, c)))
      (PolyRaw.fst.comp rawWidth)
      (rawPointIdx ((rawFst PolyRaw.fst).comp rawRoots) (h.comp rawRoot))
  exact PolyRaw.pair (PolyRaw.listMap (f := fun F r => (List.range (width F)).map fun c =>
    (roots F).idxOf (root F (r, c))) rawHeight row)
    (PolyRaw.listMap (f := number) rawRoots rawNumber)

private def inputOK (i : ExactHittingSet.ExactHittingSetInstance) : Bool :=
  i.2.all fun s => s.all fun x =>
    decide (x < i.1) && decide ((s.filter fun y => decide (y = x)).length = 1)

private theorem inputOK_iff (i : ExactHittingSet.ExactHittingSetInstance) :
    inputOK i = true ↔ ExactHittingSet.WellFormed i := by
  simp only [inputOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ExactHittingSet.WellFormed, List.nodup_iff_count_eq_one, List.count_eq_length_filter,
    beq_eq_decide, forall_and, and_comm]

private theorem rawInputOK : PolyRaw inputOK := by
  unfold inputOK
  raw

private def translate (i : ExactHittingSet.ExactHittingSetInstance) : NagenawaInstance :=
  if inputOK i then board i.2 else ([], [])

private theorem reduction : Cslib.CookLevin.PolyManyOneRed ExactHittingSet.exactHittingSetDec
    nagenawaDec := by
  classical
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have ht : PolyRaw translate := rawInputOK.ite (PolyRaw.snd.comp rawBoard) (PolyRaw.const _)
  have hp := PolyRaw.decodeElim hc hd ht ([], [])
  refine ⟨_, hp.comp Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have bad : ¬ WellFormed ([], []) := fun h => Nat.lt_irrefl 0 h.1
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, nagenawaDec, ExactHittingSet.exactHittingSetDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  cases hx : bitDecode (α := ExactHittingSet.ExactHittingSetInstance) x with
  | none => simp [bad]
  | some i =>
    by_cases hi : ExactHittingSet.WellFormed i
    · simp only [Option.elim_some, translate, inputOK_iff, hi, ↓reduceIte, board_wf, true_and,
        decide_eq_true_eq]
      exact ⟨realize hi, extract hi⟩
    · simp [translate, inputOK_iff, hi, bad]

/-- **NAGENAWA is NP-complete.** Source: Bordin, Braga, de Mello and Feitosa (2026). -/
public theorem nagenawa_npComplete :
    nagenawaDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L nagenawaDec := by
  refine ⟨membership, fun L h => ?_⟩
  have sat := Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 L h
  exact Cslib.Complexity.PolyManyOneRed.trans sat (Cslib.Complexity.PolyManyOneRed.trans
    ExactHittingSet.satDec_polyManyOneRed_exactHittingSet reduction)

end MetaMathlibExt.Complexity.NPComplete.Nagenawa
