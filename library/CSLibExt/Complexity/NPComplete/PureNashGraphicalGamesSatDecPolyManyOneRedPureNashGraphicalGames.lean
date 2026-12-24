/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PureNashGraphicalGamesDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Sections

/-!
# SAT reduces to pure Nash equilibrium in graphical games

`satDec_polyManyOneRed_pureNashGraphicalGames` factors through three-coloring.
Each edge gets a checker and a player who copies it. The checker wants to
disagree with its copy exactly when the endpoints have equal colors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PureNashGraphicalGames

section Helpers

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory

private abbrev Edge := ℕ × ℕ
private abbrev Row := ℕ × List ℕ × List (List ℕ × ℕ)
private abbrev Score := List ℕ → ℕ

private def cells (k : ℕ) (f : Score) :=
  (List.replicate (k + 1) (List.range 3)).sections.map fun a => (a, f a)

private def row (ns : List ℕ) (f : Score) : Row := (3, ns, cells ns.length f)

private def checkEdge : Score
  | [a, b, u, v] => if u = v ∧ a = b then 0 else 1
  | _ => 0

private def copyAction : Score
  | [a, b] => if a = b then 1 else 0
  | _ => 0

private def vertex := row [] (fun _ => 1)

private def checker (b : ℕ) (e : Edge) := row [b, e.1, e.2] checkEdge

private def mirror (a : ℕ) := row [a] copyAction

-- One extra vertex makes the player set nonempty even for the empty graph.
private def board (n : ℕ) (es : List Edge) : PureNashGraphicalGamesInstance :=
  List.replicate (n + 1) vertex ++
    ((List.range es.length).map (fun j =>
      checker (n + 1 + es.length + j) (es.getD j (0, 0))) ++
    (List.range es.length).map (fun j => mirror (n + 1 + j)))

private theorem size_board (n : ℕ) (es : List Edge) :
    (board n es).length = n + 1 + (es.length + es.length) := by simp [board]

private abbrev atRow (i : PureNashGraphicalGamesInstance) (p : ℕ) :=
  i.getD p (0, [], [])

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem at_vertex {p : ℕ} (hp : p < n + 1) :
    atRow (board n es) p = vertex := by
  simp [atRow, List.getD, board, List.getElem?_append_left, hp]

private theorem at_checker {j : ℕ} (hj : j < es.length) :
    atRow (board n es) (n + 1 + j) = checker (n + 1 + es.length + j) es[j] := by
  simp [atRow, List.getD, board, List.getElem?_append_right, List.getElem?_append_left,
    hj]

private theorem at_mirror {j : ℕ} (hj : j < es.length) :
    atRow (board n es) (n + 1 + es.length + j) = mirror (n + 1 + j) := by
  rw [Nat.add_assoc (n + 1)]
  simp [atRow, List.getD, board, hj]

private theorem positions {p : ℕ} (hp : p < (board n es).length) :
    p < n + 1 ∨ (∃ j, j < es.length ∧ p = n + 1 + j) ∨
      ∃ j, j < es.length ∧ p = n + 1 + es.length + j := by
  rw [size_board] at hp
  by_cases h : p < n + 1
  · exact .inl h
  by_cases h' : p < n + 1 + es.length
  · exact .inr (.inl ⟨p - (n + 1), by omega, by omega⟩)
  exact .inr (.inr ⟨p - (n + 1 + es.length), by omega, by omega⟩)

private theorem actions (p : ℕ) (hp : p < (board n es).length) :
    numActions (board n es) p = 3 := by
  change (atRow _ _).1 = 3
  rcases positions hp with h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [at_vertex h]; rfl
  · rw [at_checker hj]; rfl
  · rw [at_mirror hj]; rfl

private def Good (n : ℕ) (es : List Edge) :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private theorem valid (hb : Good n es) : WellFormed (board n es) := by
  refine ⟨List.ne_nil_of_length_pos (by rw [size_board]; omega), fun p hp => ?_⟩
  suffices ∃ ns f, atRow (board n es) p = row ns f ∧ ns.Nodup ∧
      (∀ q ∈ ns, q < (board n es).length ∧ q ≠ p) ∧ ns.length ≤ 3 by
    obtain ⟨ns, f, he, hd, hr, hl⟩ := this
    have hn : neighbours (board n es) p = ns := congrArg (·.2.1) he
    have ht : table (board n es) p = cells ns.length f := congrArg (·.2.2) he
    refine ⟨by rw [actions p hp]; decide, by rwa [hn], ?_, ?_, ?_⟩
    · rwa [hn]
    · rwa [hn]
    · have hm : ns.map (numActions (board n es)) = List.replicate ns.length 3 := by
        rw [List.map_congr_left (g := fun _ => 3) (fun q h => actions q (hr q h).1)]
        simp
      have hm' : ns.map (fun q => List.range (numActions (board n es) q)) =
          List.replicate ns.length (List.range 3) := by
        simpa [Function.comp_def] using congrArg (List.map List.range) hm
      simp [Function.comp_def, ht, combinedStrategies, scope, hn, cells, actions p hp, hm',
        List.replicate_succ]
  rcases positions hp with h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact ⟨_, _, at_vertex h, by simp, by simp, by decide⟩
  · obtain ⟨h₁, h₂, hne⟩ := hb _ (List.getElem_mem hj)
    refine ⟨_, _, at_checker hj, ?_, ?_, by simp⟩
    · simp [hne]; omega
    · intro q h; rw [size_board]; simp at h; omega
  · refine ⟨_, _, at_mirror hj, by simp, ?_, by simp⟩
    intro q h; rw [size_board]; simp at h; omega

private theorem lookup_cells (f : Score) (a : List ℕ) (ks : List (List ℕ)) (ha : a ∈ ks) :
    (ks.map fun k => (k, f k)).lookup a = some (f a) := by
  induction ks with
  | nil => simp at ha
  | cons k ks ih =>
    by_cases h : a = k
    · subst k; simp
    · simp [List.lookup, beq_eq_false_iff_ne.mpr h, ih (by simpa [h] using ha)]

private theorem in_keys (a : List ℕ) (ha : ∀ v ∈ a, v < 3) :
    a ∈ (List.replicate a.length (List.range 3)).sections := by
  apply List.mem_sections.mpr
  induction a with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.length_cons, List.replicate_succ]
    exact .cons (List.mem_range.mpr (ha x (by simp))) (ih fun v h => ha v (by simp [h]))

private theorem utility_row {i : PureNashGraphicalGamesInstance} {p : ℕ}
    {ns : List ℕ} {f : Score} (he : atRow i p = row ns f)
    (x : ℕ → ℕ) (hx : ∀ q, x q < 3) :
    utility i p x = f (x p :: ns.map x) := by
  have hn : neighbours i p = ns := congrArg (·.2.1) he
  have ht : table i p = cells ns.length f := congrArg (·.2.2) he
  have hm := in_keys ((p :: ns).map x) (by
    intro v h
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
    exact hx q)
  simp only [List.length_map, List.length_cons] at hm
  unfold utility scope
  rw [hn, ht, cells, lookup_cells f _ _ hm]
  rfl

private theorem bounded {i : PureNashGraphicalGamesInstance}
    (ha : ∀ q < i.length, numActions i q = 3)
    (σ : ∀ q : Fin i.length, Fin (numActions i q)) (q : ℕ) : profileActions i σ q < 3 := by
  unfold profileActions
  split
  · rename_i h
    exact (σ ⟨q, h⟩).isLt.trans_eq (ha q h)
  · decide

private theorem best {i : PureNashGraphicalGamesInstance}
    (ha : ∀ q < i.length, numActions i q = 3) (hw : WellFormed i)
    (h : ∀ p : Fin i.length, 0 < numActions i p)
    (σ : ∀ q : Fin i.length, Fin (numActions i q)) (p : Fin i.length)
    {ns : List ℕ} {f : Score} (he : atRow i p = row ns f) :
    (game i h).IsBestResponse p σ (σ p) ↔
      ∀ t < 3, f (t :: ns.map (profileActions i σ)) ≤
        f (profileActions i σ p :: ns.map (profileActions i σ)) := by
  have hn : neighbours i p = ns := congrArg (·.2.1) he
  have hu (t : Fin (numActions i p)) :
      (game i h).payoff p (Function.update σ p t) =
        (f (t.val :: ns.map (profileActions i σ)) : ℝ) := by
    change (utility i p _ : ℝ) = _
    rw [utility_row he _ (bounded ha _)]
    have hm : ns.map (profileActions i (Function.update σ p t)) = ns.map (profileActions i σ) := by
      apply List.map_congr_left
      intro q hq
      obtain ⟨hq', hne⟩ := (hw.2 p p.isLt).2.2.1 q (hn.symm ▸ hq)
      have hqp : (⟨q, hq'⟩ : Fin i.length) ≠ p := fun e => hne (congrArg Fin.val e)
      simp [profileActions, hq', hqp]
    rw [hm]
    simp [profileActions, p.isLt]
  unfold MathlibExt.GameTheory.StrategicGame.IsBestResponse
  simp only [hu, Nat.cast_le]
  have hp : profileActions i σ p = (σ p).val := by simp [profileActions]
  rw [hp]
  constructor
  · intro H t ht
    exact H ⟨t, by rwa [ha p p.isLt]⟩
  · intro H t
    exact H t (t.isLt.trans_eq (ha p p.isLt))

private theorem feasible (hb : Good n es) :
    PureNashGraphicalGamesFeasible (board n es) ↔ ∃ c, ColProper c es := by
  have hw := valid hb
  constructor
  · rintro ⟨h, σ, hs⟩
    let x := profileActions (board n es) σ
    have hx : ∀ q, x q < 3 := bounded actions σ
    refine ⟨fun q => ⟨x q, hx q⟩, ?_⟩
    intro e he heq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    let a := n + 1 + j
    let b := n + 1 + es.length + j
    have ha : a < (board n es).length := by rw [size_board]; unfold a; omega
    have hb' : b < (board n es).length := by rw [size_board]; unfold b; omega
    have hm := (best actions hw h σ ⟨b, hb'⟩ (at_mirror hj)).mp (hs _) (x a) (hx a)
    change copyAction [x a, x a] ≤ copyAction [x b, x a] at hm
    have he' : x es[j].1 = x es[j].2 := congrArg Fin.val heq
    have hab : x b = x a := by
      by_contra hne
      simp [copyAction, hne] at hm
    let t := if x a = 0 then 1 else 0
    have ht : t < 3 ∧ t ≠ x a := by unfold t; split <;> omega
    have hc := (best actions hw h σ ⟨a, ha⟩ (at_checker hj)).mp (hs _) t ht.1
    change checkEdge [t, x b, x es[j].1, x es[j].2] ≤
      checkEdge [x a, x b, x es[j].1, x es[j].2] at hc
    simp [checkEdge, he', hab, ht.2] at hc
  · rintro ⟨c, hc⟩
    let x (q : ℕ) := if q < n then (c q).val else 0
    have hx (q : ℕ) : x q < 3 := by unfold x; split <;> simp
    let σ : ∀ p : Fin (board n es).length, Fin (numActions (board n es) p) :=
      fun p => ⟨x p, by rw [actions p p.isLt]; exact hx p⟩
    have he : profileActions (board n es) σ = x := by
      funext q
      unfold profileActions
      split
      · rfl
      · rename_i hq
        rw [size_board] at hq
        simp [x, show ¬q < n by omega]
    let h := fun p : Fin (board n es).length => (hw.2 p p.isLt).1
    refine ⟨h, σ, ?_⟩
    rintro ⟨p, hp⟩
    rcases positions hp with hv | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · apply (best actions hw h σ _ (at_vertex hv)).mpr
      intros; exact le_rfl
    · apply (best actions hw h σ _ (at_checker hj)).mpr
      obtain ⟨hu, hv, _⟩ := hb _ (List.getElem_mem hj)
      have hne : x es[j].1 ≠ x es[j].2 := by
        simpa [x, hu, hv, Fin.val_inj] using hc _ (List.getElem_mem hj)
      simp [he, checkEdge, hne]
    · apply (best actions hw h σ _ (at_mirror hj)).mpr
      have hu : ¬ n + 1 + j < n := by omega
      have hv : ¬ n + 1 + es.length + j < n := by omega
      intro t _
      simp only [he, List.map_cons, List.map_nil, x, copyAction, ite_eq_right hu,
        ite_eq_right hv, ite_true]
      split <;> decide

/-! ### Computing the player list

The first scan puts each edge in a separate frame. Its payload is a framed
unary first endpoint followed by the unary second endpoint. This allows
indexed access while keeping all player numbers polynomially bounded.
-/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private def zeros (k : ℕ) := List.replicate k false

private def frameStep : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, false])
  | none, false => (some true, [false])
  | some true, true => (some true, [true, true, true, false])
  | some true, false => (some false, [true, false])
  | some false, true => (some false, [true, false])
  | some false, false => (some true, [false])

private def readGraph := scan frameStep (fun _ => [])

private def payload (e : Edge) := delimit (zeros e.1) ++ zeros e.2

private def records (es : List Edge) := ((es.map payload).map delimit).flatten

private theorem readGraph_eq (n : ℕ) (es : List Edge) :
    readGraph none (encodeE n es) = delimit (zeros n) ++ records es := by
  have last (v : ℕ) (r : Bits) :
      readGraph (some false) (List.replicate v true ++ false :: r) =
        delimit (zeros v) ++ readGraph (some true) r := by
    induction v with
    | zero => rfl
    | succ v ih => exact congrArg (fun w => true :: false :: w) ih
  have edge (u v : ℕ) (r : Bits) :
      readGraph (some true) (List.replicate u true ++ false ::
        (List.replicate v true ++ false :: r)) =
        delimit (payload (u, v)) ++ readGraph (some true) r := by
    induction u with
    | zero => exact congrArg (fun w => true :: false :: w) (last v r)
    | succ u ih => exact congrArg (fun w => true :: true :: true :: false :: w) ih
  induction n with
  | succ n ih => exact congrArg (fun w => true :: false :: w) ih
  | zero =>
    unfold encodeE
    change false :: readGraph (some true) (es.flatMap _) = false :: records es
    congr 1
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append, edge, ih]
      rfl

private def count := blocks [] (fun _ => []) (fun _ => [false])

private theorem count_records (es : List Edge) : count (records es) = zeros es.length := by
  induction es with
  | nil => simp [count, records, zeros]
  | cons e es ih =>
    change count (delimit (payload e) ++ records es) = false :: zeros es.length
    unfold count at *
    rw [blocks_frame, ih]
    simp

private def num (s : Bits) := (firstFrame s).length + 1
private def total (s : Bits) := (count (afterFrame s)).length
private def entry (s : Bits) (j : ℕ) := frameAt (Computability.encodeNat j) (afterFrame s)
private def endsOf (s : Bits) (j : ℕ) : Edge :=
  ((firstFrame (entry s j)).length, (afterFrame (entry s j)).length)

private theorem entry_eq (n : ℕ) {j : ℕ} (hj : j < es.length) :
    endsOf (delimit (zeros n) ++ records es) j = es[j] := by
  have he : entry (delimit (zeros n) ++ records es) j = payload es[j] := by
    simp only [entry, afterFrame_delimit, records, frameAt, undelimitBlocks_flatten_delimit,
      Computability.decode_encodeNat]
    simp [List.getD, hj]
  rw [endsOf, he]
  simp [payload, zeros]

private def Unary (f : Bits → ℕ) := IsPolyTime fun s => zeros (f s)

private theorem unaryLength {f : Bits → Bits} (hf : IsPolyTime f) :
    Unary fun s => (f s).length := by
  have h : IsPolyTime (fun s : Bits => zeros s.length) := by
    convert polyScan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) () using 1
    funext s
    induction s with
    | nil => rfl
    | cons b s ih => exact congrArg (false :: ·) ih
  exact hf.comp h

private theorem addUnary {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary fun s => f s + g s := by
  unfold Unary zeros at *
  simpa only [List.replicate_add] using polyAppend hf hg

private theorem binary {f : Bits → ℕ} (hf : Unary f) :
    IsPolyTime fun s => Computability.encodeNat (f s) := by
  have h := (IsPolyTime.comp hf CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have hd (w : Bits) : firstFrame (delimit w) = w := by
    simpa only [List.append_nil] using firstFrame_delimit w []
  simpa only [Function.comp_def, hd, zeros, List.length_replicate] using h

private theorem unaryNum : Unary num :=
  addUnary (unaryLength polyFirstFrame) (g := fun _ => 1) (polyConst [false])

private theorem unaryTotal : Unary total :=
  unaryLength (polyAfterFrame.comp (show IsPolyTime count from polyBlocks _ _ _))

private theorem unaryIndex : Unary fun s => (firstFrame s).length := unaryLength polyFirstFrame

private theorem liftUnary {f : Bits → ℕ} (hf : Unary f) : Unary fun s => f (afterFrame s) :=
  polyAfterFrame.comp hf

private theorem polyEntry : IsPolyTime fun s => entry (afterFrame s) (firstFrame s).length :=
  polyFrameAt (binary unaryIndex) (polyAfterFrame.comp polyAfterFrame)

private def emit (r : Row) := delimit (bitEncode r)

private theorem polyRow (f : Score) (k : ℕ) {ns : Bits → List ℕ}
    (hn : IsPolyTime fun s => bitEncode (ns s)) (hk : ∀ s, (ns s).length = k) :
    IsPolyTime fun s => emit (row (ns s) f) := by
  have h := (polyPack (polyConst (bitEncode (3 : ℕ)))
    (polyPack hn (polyConst (bitEncode (cells k f))))).comp polyDelimit
  convert h using 1
  funext s
  unfold emit row
  rw [hk]
  rfl

private theorem polyCons {a : Bits → ℕ} {l : Bits → List ℕ} (ha : Unary a)
    (hl : IsPolyTime fun s => bitEncode (l s)) :
    IsPolyTime fun s => bitEncode (a s :: l s) :=
  polyPack (binary ha) hl

private def writeBoard (s : Bits) :=
  (List.range (num s)).flatMap (fun _ => emit vertex) ++
    ((List.range (total s)).flatMap (fun j =>
      emit (checker (num s + total s + j) (endsOf s j))) ++
    (List.range (total s)).flatMap (fun j => emit (mirror (num s + j))))

private theorem polyWrite : IsPolyTime writeBoard := by
  unfold writeBoard
  apply polyAppend
  · exact polyFlatMapRange (f := fun _ _ => emit vertex) unaryNum (polyConst _)
  apply polyAppend
  · apply polyFlatMapRange (f := fun s j =>
      emit (checker (num s + total s + j) (endsOf s j))) unaryTotal
    apply polyRow checkEdge 3 _ (fun _ => rfl)
    exact polyCons (addUnary (liftUnary (addUnary unaryNum unaryTotal)) unaryIndex)
      (polyCons (unaryLength (polyEntry.comp polyFirstFrame))
        (polyCons (unaryLength (polyEntry.comp polyAfterFrame))
          (l := fun _ => []) (polyConst [])))
  · apply polyFlatMapRange (f := fun s j => emit (mirror (num s + j))) unaryTotal
    apply polyRow copyAction 1 _ (fun _ => rfl)
    exact polyCons (addUnary (liftUnary unaryNum) unaryIndex) (l := fun _ => []) (polyConst [])

private theorem write_eq (n : ℕ) (es : List Edge) :
    writeBoard (readGraph none (encodeE n es)) = bitEncode (board n es) := by
  rw [readGraph_eq]
  let s := delimit (zeros n) ++ records es
  have hn : num s = n + 1 := by simp [s, num, zeros]
  have ht : total s = es.length := by simp [s, total, count_records, zeros]
  have he : (List.range es.length).flatMap (fun j =>
      emit (checker (n + 1 + es.length + j) (endsOf s j))) =
      (List.range es.length).flatMap (fun j =>
        emit (checker (n + 1 + es.length + j) (es.getD j (0, 0)))) := by
    apply List.flatMap_congr
    intro j hj
    have h := List.mem_range.mp hj
    rw [entry_eq n h]
    simp [List.getD, h]
  have code (rs : List Row) : bitEncode rs = (rs.map emit).flatten := by
    change ((rs.map bitEncode).map delimit).flatten = _
    rw [List.map_map]
    rfl
  change writeBoard s = _
  unfold writeBoard
  rw [hn, ht, he, code]
  simp [board, List.flatMap_def, Function.comp_def]

end Helpers

open Cslib.Complexity.Karp BitstringEncoding

/-- **SAT reduces to PURE NASH EQUILIBRIUM in graphical games (3-bounded neighbourhood).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Gottlob, Greco and Scarcello (2005), Theorem 3.1. -/
public theorem satDec_polyManyOneRed_pureNashGraphicalGames :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pureNashGraphicalGamesDec
    := by
  classical
  have hscan : ComplexityTheory.IsPolyTime (readGraph none) :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan _ _ _
  refine ⟨_, (isPolyTime_reduceCol.comp hscan).comp polyWrite, ?_⟩
  intro x
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he, write_eq,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [pureNashGraphicalGamesDec, bitDecode_bitEncode, decide_eq_true_eq, valid hb,
    true_and, feasible hb]

end MetaMathlibExt.Complexity.NPComplete.PureNashGraphicalGames
