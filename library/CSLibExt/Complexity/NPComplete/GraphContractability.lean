/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphContractabilityMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphContractability

/-!
# SAT reduces to GRAPH CONTRACTABILITY

`satDec_polyManyOneRed_graphContractability` reduces SAT to contraction onto a four-vertex path.
-/

section Helpers

open Cslib.Complexity.Karp (edgeGraph)

private inductive Vertex (n : ℕ)
  | tip (side : Bool)
  | lit (i : Fin n) (sign : Bool)
  | clause (i : Fin n) (pair side : Bool)

private abbrev Incidence (n : ℕ) := Fin n → Bool → Fin n → Bool → Prop

private def linked {n : ℕ} (I : Incidence n) : Vertex n → Vertex n → Prop
  | .tip s, .clause _ _ t | .clause _ _ t, .tip s => s = t
  | .lit i b, .lit j c => (i, b) ≠ (j, c)
  | .clause _ _ s, .clause _ _ t => s ≠ t
  | .lit i b, .clause j p _ | .clause j p _, .lit i b => I i b j p
  | _, _ => False

private def source {n : ℕ} (I : Incidence n) : SimpleGraph (Vertex n) where
  Adj := linked I
  symm := ⟨by
    intro u v
    cases u <;> cases v <;> intro h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by intro u; cases u <;> simp [linked]⟩

private abbrev pathEdges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3)]
private abbrev path : SimpleGraph (Fin 4) := edgeGraph 4 pathEdges

private def tipLabel : Bool → Fin 4
  | false => 0
  | true => 3

private def midLabel : Bool → Fin 4
  | false => 1
  | true => 2

private theorem labels (x : Fin 4) :
    (∃ b, x = tipLabel b) ∨ (∃ b, x = midLabel b) := by
  fin_cases x
  · exact Or.inl ⟨false, rfl⟩
  · exact Or.inr ⟨false, rfl⟩
  · exact Or.inr ⟨true, rfl⟩
  · exact Or.inl ⟨true, rfl⟩

private theorem mid_injective : Function.Injective midLabel := by
  intro s t h
  cases s <;> cases t <;> first
    | rfl
    | exact ((by decide : ¬ midLabel false = midLabel true) h).elim
    | exact ((by decide : ¬ midLabel true = midLabel false) h).elim

private theorem tip_injective : Function.Injective tipLabel := by
  intro s t h
  cases s <;> cases t <;> first
    | rfl
    | exact ((by decide : ¬ tipLabel false = tipLabel true) h).elim
    | exact ((by decide : ¬ tipLabel true = tipLabel false) h).elim

private theorem path_adj (x y : Fin 4) :
    path.Adj x y ↔ x.val + 1 = y.val ∨ y.val + 1 = x.val := by
  fin_cases x <;> fin_cases y <;> simp [edgeGraph, SimpleGraph.fromRel]

private theorem tip_tip (s t : Bool) : ¬ path.Adj (tipLabel s) (tipLabel t) := by
  rw [path_adj]
  cases s <;> cases t <;> decide

private theorem tip_mid (s t : Bool) : path.Adj (tipLabel s) (midLabel t) ↔ s = t := by
  rw [path_adj]
  cases s <;> cases t <;> decide

private theorem mid_mid (s t : Bool) : path.Adj (midLabel s) (midLabel t) ↔ s ≠ t := by
  rw [path_adj]
  cases s <;> cases t <;> decide

private theorem tip_ne_mid (s t : Bool) : tipLabel s ≠ midLabel t := by
  cases s <;> cases t <;> decide

private theorem tip_ne_flip (s : Bool) : tipLabel s ≠ tipLabel (!s) := by
  cases s <;> decide

private theorem close_vertices {n : ℕ} {I : Incidence n} (base : Fin n) (own : ∀ i b, I i b i true)
    (u v : Vertex n) (ne : u ≠ v)
    (noTip : ∀ s, u = .tip s → v ≠ .tip (!s)) :
    (source I).Adj u v ∨ ∃ w, (source I).Adj u w ∧ (source I).Adj w v := by
  cases u with
  | tip s =>
    cases v with
    | tip t =>
      exfalso
      apply noTip s rfl
      cases s <;> cases t <;> simp_all
    | lit i b => exact Or.inr ⟨.clause i true s, rfl, own i b⟩
    | clause j p t =>
      by_cases h : s = t
      · exact Or.inl h
      · exact Or.inr ⟨.clause base true s, rfl, h⟩
  | lit i b =>
    cases v with
    | tip t => exact Or.inr ⟨.clause i true t, own i b, rfl⟩
    | lit j c =>
      exact Or.inl fun h => ne (by cases Prod.mk.inj h with | intro h₁ h₂ => rw [h₁, h₂])
    | clause j p t =>
      exact Or.inr ⟨.clause i true (!t), own i b, show (!t) ≠ t by cases t <;> decide⟩
  | clause i p s =>
    cases v with
    | tip t =>
      by_cases h : t = s
      · exact Or.inl h
      · exact Or.inr ⟨.clause base true t, Ne.symm h, rfl⟩
    | lit j c => exact Or.inr ⟨.clause j true (!s), show s ≠ !s by cases s <;> decide, own j c⟩
    | clause j q t =>
      by_cases h : s = t
      · exact Or.inr ⟨.tip s, rfl, h⟩
      · exact Or.inl h

private theorem in_fiber_neighbor {α β : Type} {G : SimpleGraph α} {f : α → β}
    {u v : α} (hne : u ≠ v) (hv : f v = f u)
    (hc : (G.induce {w | f w = f u}).Connected) :
    ∃ w, G.Adj u w ∧ f w = f u := by
  obtain ⟨p⟩ := hc.preconnected ⟨u, rfl⟩ ⟨v, hv⟩
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ h _ => exact ⟨w.val, h, w.property⟩

private theorem coloring_of_contraction {n : ℕ} {I : Incidence n}
    (base : Fin n) (own : ∀ i b, I i b i true)
    {f : Vertex n → Fin 4}
    (hc : ∀ x, ((source I).induce {v | f v = x}).Connected)
    (hm : (source I).map f = path) :
    ∃ color : Fin n → Bool → Bool, ∀ j p s, ∃ i b, I i b j p ∧ color i b = s := by
  classical
  have edge {u v} (h : (source I).Adj u v) :
      f u = f v ∨ path.Adj (f u) (f v) := by
    by_cases he : f u = f v
    · exact Or.inl he
    · exact Or.inr (hm ▸ ⟨he, u, v, h, rfl, rfl⟩)
  have opposite {u v} {s : Bool} (hu : f u = tipLabel s) (hv : f v = tipLabel (!s)) :
      ∃ t, u = .tip t ∧ v = .tip (!t) := by
    by_contra hn
    have ne : u ≠ v := fun h => tip_ne_flip s (hu.symm.trans (h ▸ hv))
    rcases close_vertices base own u v ne (fun t ht h => hn ⟨t, ht, h⟩) with
      h | ⟨w, h₁, h₂⟩
    · have he := edge h
      rw [hu, hv] at he
      exact he.elim (tip_ne_flip s) (tip_tip s (!s))
    · have e₁ := edge h₁
      have e₂ := edge h₂
      rw [hu] at e₁
      rw [hv] at e₂
      rcases labels (f w) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht] at e₁ e₂
        exact tip_ne_flip s ((e₁.resolve_right (tip_tip _ _)).trans
          (e₂.resolve_right (tip_tip _ _)))
      · rw [ht] at e₁ e₂
        have hst := (tip_mid s t).mp (e₁.resolve_left (tip_ne_mid _ _))
        have hts := (tip_mid (!s) t).mp
          (e₂.resolve_left (Ne.symm (tip_ne_mid _ _))).symm
        cases s <;> simp_all
  obtain ⟨⟨u, hu : f u = tipLabel false⟩⟩ := (hc (tipLabel false)).nonempty
  obtain ⟨⟨v, hv : f v = tipLabel true⟩⟩ := (hc (tipLabel true)).nonempty
  obtain ⟨t, rfl, rfl⟩ := opposite hu hv
  let side (b : Bool) := b != t
  have side_inv (b : Bool) : side (side b) = b := by cases t <;> cases b <;> rfl
  have side_flip (b : Bool) : side (!b) = !(side b) := by cases t <;> cases b <;> rfl
  have tip (b : Bool) : f (.tip b) = tipLabel (side b) := by
    cases t <;> cases b <;> first | exact hu | exact hv
  have uniqueTip (b : Bool) {w : Vertex n} (hw : f w = tipLabel (side b)) :
      w = .tip b := by
    obtain ⟨q, hq, hflip⟩ := opposite hw ((tip (!b)).trans (congrArg tipLabel (side_flip b)))
    have hb := Vertex.tip.inj hflip
    have : q = b := by revert hb; cases b <;> cases q <;> decide
    exact hq.trans (congrArg Vertex.tip this)
  have clause (j : Fin n) (p b : Bool) : f (.clause j p b) = midLabel (side b) := by
    have he := edge (u := .tip b) (v := .clause j p b) (show b = b from rfl)
    rw [tip] at he
    rcases labels (f (.clause j p b)) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hh := he.resolve_right (by rw [hq]; exact tip_tip _ _)
      cases uniqueTip b hh.symm
    · rw [hq] at he
      exact hq.trans (congrArg midLabel ((tip_mid _ _).mp
        (he.resolve_left (tip_ne_mid _ _))).symm)
  have lit (i : Fin n) (b : Bool) : ∃ s, f (.lit i b) = midLabel s := by
    rcases labels (f (.lit i b)) with ⟨q, hq⟩ | h
    · have hh := uniqueTip (side q) (hq.trans (congrArg tipLabel (side_inv q).symm))
      cases hh
    · exact h
  let color (i : Fin n) (b : Bool) := (lit i b).choose
  refine ⟨color, fun j p s => ?_⟩
  let b := s != t
  have hs : side b = s := side_inv s
  have hj := (clause j p b).trans (congrArg midLabel hs)
  have hv := (clause j (!p) b).trans (congrArg midLabel hs)
  obtain ⟨w, haw, hw⟩ := in_fiber_neighbor
    (u := .clause j p b) (v := .clause j (!p) b)
    (by intro h; have hp := (Vertex.clause.inj h).2.1; revert hp; cases p <;> decide)
    (hv.trans hj.symm) (hc _)
  rw [hj] at hw
  cases w with
  | tip q => exact (tip_ne_mid _ _ ((tip q).symm.trans hw)).elim
  | lit i c => exact ⟨i, c, haw, mid_injective ((lit i c).choose_spec.symm.trans hw)⟩
  | clause i q r =>
    have he : side r = side b := mid_injective ((clause i q r).symm.trans
      (hw.trans (congrArg midLabel hs.symm)))
    have hr : r = b := (side_inv r).symm.trans ((congrArg side he).trans (side_inv b))
    exact ((show b ≠ r from haw) hr.symm).elim

private theorem contraction_of_coloring {n : ℕ} {I : Incidence n} (base : Fin n)
    (color : Fin n → Bool → Bool)
    (hit : ∀ j p s, ∃ i b, I i b j p ∧ color i b = s) :
    ∃ f : Vertex n → Fin 4,
      (∀ x, ((source I).induce {v | f v = x}).Connected) ∧ (source I).map f = path := by
  classical
  let f : Vertex n → Fin 4
    | .tip b => tipLabel b
    | .lit i b => midLabel (color i b)
    | .clause _ _ b => midLabel b
  have center (s : Bool) : ∃ i b, color i b = s := by
    obtain ⟨i, b, _, h⟩ := hit base true s
    exact ⟨i, b, h⟩
  have step {s} {u v : Vertex n} (hu : f u = midLabel s) (hv : f v = midLabel s)
      (h : (source I).Adj u v) :
      ((source I).induce {v | f v = midLabel s}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
    (show ((source I).induce {v | f v = midLabel s}).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h).reachable
  refine ⟨f, ?_, ?_⟩
  · intro x
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    rcases labels x with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · refine ⟨⟨.tip s, rfl⟩, fun ⟨v, hv⟩ => ?_⟩
      cases v with
      | tip t =>
        have : t = s := tip_injective hv
        subst t
        rfl
      | lit i b => exact (tip_ne_mid _ _ hv.symm).elim
      | clause i p b => exact (tip_ne_mid _ _ hv.symm).elim
    · obtain ⟨i, b, hi⟩ := center s
      have hi' : f (.lit i b) = midLabel s := congrArg midLabel hi
      have litReach (j c) (hj : f (.lit j c) = midLabel s) :
          ((source I).induce {v | f v = midLabel s}).Reachable
            ⟨.lit i b, hi'⟩ ⟨.lit j c, hj⟩ := by
        by_cases h : (i, b) = (j, c)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rfl
        · exact step (s := s) (u := .lit i b) (v := .lit j c) hi' hj h
      refine ⟨⟨.lit i b, hi'⟩, fun ⟨v, hv⟩ => ?_⟩
      cases v with
      | tip t => exact (tip_ne_mid _ _ hv).elim
      | lit j c => exact litReach j c hv
      | clause j p t =>
        have : t = s := mid_injective hv
        subst t
        obtain ⟨k, d, hk, he⟩ := hit j p s
        have he' : f (.lit k d) = midLabel s := congrArg midLabel he
        exact (litReach k d he').trans
          (step (s := s) (u := .lit k d) (v := .clause j p s) he' hv hk)
  · ext x y
    constructor
    · rintro ⟨hn, u, v, h, rfl, rfl⟩
      change linked I u v at h
      cases u <;> cases v <;> simp only [linked] at h
      all_goals first
        | exact (tip_mid _ _).mpr h
        | exact ((tip_mid _ _).mpr h).symm
        | exact (mid_mid _ _).mpr (fun e => hn (congrArg midLabel e))
    · intro h
      have left (b : Bool) : ((source I).map f).Adj (tipLabel b) (midLabel b) :=
        ⟨tip_ne_mid _ _, .tip b, .clause base true b, rfl, rfl, rfl⟩
      rcases labels x with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;>
        rcases labels y with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact (tip_tip _ _ h).elim
      · rw [(tip_mid _ _).mp h]
        exact left t
      · rw [(tip_mid _ _).mp h.symm]
        exact (left s).symm
      · have hn := (mid_mid _ _).mp h
        exact ⟨h.ne, .clause base true s, .clause base true t, hn, rfl, rfl⟩

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.DenseSAT
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize)

private abbrev Word := List Bool
private def slots (w : Word) := w.length + 2
private def spare (w : Word) : Fin (slots w) := ⟨w.length + 1, by simp [slots]⟩

private def frameList (ps : List Word) : Word := (ps.map delimit).flatten
private def clauseBits (c : Clause) : Word := frameList (c.map Option.toList)
private def escape (x : Word) : Word := x.flatMap fun b => [true, b]

-- A completed row is terminated immediately. Closing the final partial row enables
-- frame lookup, and the row count drops that last row.
private def readToken : Option Bool → Bool → Option Bool × Word
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, escape (delimit []))
  | some true, b => (none, escape (delimit [!b]))

private def table := scan readToken (fun _ => [false]) none

private theorem table_rows (w : Word) (c : Clause) :
    ∃ tail, escape (clauseBits c.reverse) ++ table w =
      frameList ((decodeAux w c).map clauseBits ++ [tail]) := by
  have esc (x : Word) : escape x ++ [false] = delimit x := by
    simpa [escape, delimit] using (delimit_append x []).symm
  have push (s : Option Bool) (r : Clause) :
      escape (clauseBits (s :: r).reverse) =
        escape (clauseBits r.reverse) ++ escape (delimit s.toList) := by
    simp [escape, clauseBits, frameList]
  induction w, c using decodeAux.induct with
  | case1 w c ih =>
    obtain ⟨tail, ht⟩ := ih
    refine ⟨tail, ?_⟩
    change escape (clauseBits c.reverse) ++ ([false] ++ table w) = _
    rw [← List.append_assoc, esc, show table w = _ from ht, decodeAux]
    rfl
  | case2 w c ih =>
    obtain ⟨tail, ht⟩ := ih
    refine ⟨tail, ?_⟩
    rw [push, List.append_assoc] at ht
    exact ht
  | case3 b w c ih =>
    obtain ⟨tail, ht⟩ := ih
    refine ⟨tail, ?_⟩
    rw [push, List.append_assoc] at ht
    exact ht
  | case4 w c h₁ h₂ h₃ =>
    have hn : w.length < 2 := by
      cases w with
      | nil => simp
      | cons b w =>
        cases w with
        | nil => simp
        | cons d w => cases b <;> cases d <;> simp_all
    refine ⟨clauseBits c.reverse, ?_⟩
    cases w with
    | nil => simpa [table, scan, frameList, decodeAux] using esc (clauseBits c.reverse)
    | cons b w =>
      cases w with
      | nil =>
        cases b <;>
          simpa [table, scan, readToken, frameList, decodeAux] using esc (clauseBits c.reverse)
      | cons d w => simp at hn

private theorem table_spec (w : Word) :
    ∃ tail, table w = frameList ((decodeCNF w).map clauseBits ++ [tail]) := table_rows w []

private def clauseCount (w : Word) := (frameMarks (table w)).tail.length

private theorem clauseCount_spec (w : Word) : clauseCount w = (decodeCNF w).length := by
  obtain ⟨tail, ht⟩ := table_spec w
  rw [clauseCount, ht, frameList, frameMarks_frames]
  simp

private theorem clauseCount_le (w : Word) : clauseCount w ≤ w.length := by
  have bound (r : Word) (c : Clause) : (decodeAux r c).length ≤ r.length := by
    induction r, c using decodeAux.induct with
    | case1 r c ih => simp only [decodeAux, List.length_cons]; omega
    | case2 r c ih => simp only [decodeAux, List.length_cons]; omega
    | case3 b r c ih => simp only [decodeAux, List.length_cons]; omega
    | case4 r c h₁ h₂ h₃ => simp [decodeAux.eq_4 r c h₁ h₂ h₃]
  exact (clauseCount_spec w).symm ▸ bound w []

private theorem lookup_frame (ps : List Word) (k : ℕ) :
    frameAt (encodeNat k) (frameList ps) = ps[k]?.getD [] := by
  simp [frameAt, frameList, undelimitBlocks_flatten_delimit, decode_encodeNat,
    List.getD_eq_getElem?_getD]

private def lookup (w : Word) (i j : ℕ) :=
  frameAt (encodeNat i) (frameAt (encodeNat j) (table w))

private theorem lookup_spec {w : Word} {i j : ℕ} (hj : j < (decodeCNF w).length) (b : Bool) :
    lookup w i j = [b] ↔ (decodeCNF w)[j][i]? = some (some b) := by
  obtain ⟨tail, ht⟩ := table_spec w
  rw [lookup, ht, lookup_frame, List.getElem?_append_left (by simpa using hj),
    List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
    clauseBits, lookup_frame, List.getElem?_map]
  cases (decodeCNF w)[j][i]? with
  | none => simp
  | some a => cases a <;> simp

private def meets (w : Word) (i : ℕ) (b : Bool) (j : ℕ) (p : Bool) : Bool :=
  if p then i == j
  else if decide (j < clauseCount w) then
    (i == (spare w).val && !b) ||
      (!(lookup w i j).isEmpty && ((lookup w i j).headD false == b))
  else i == (spare w).val

private theorem lookup_shape (w : Word) (i j : ℕ) (hj : j < clauseCount w) :
    lookup w i j = [] ∨ ∃ b, lookup w i j = [b] := by
  have hj' := (clauseCount_spec w) ▸ hj
  obtain ⟨tail, ht⟩ := table_spec w
  rw [lookup, ht, lookup_frame, List.getElem?_append_left (by simpa using hj'),
    List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some,
    clauseBits, lookup_frame, List.getElem?_map]
  cases (decodeCNF w)[j][i]? with
  | none => simp
  | some a => cases a <;> simp

private theorem meets_clause {w : Word} {i j : ℕ} (b : Bool)
    (hj : j < (decodeCNF w).length) :
    meets w i b j false ↔ (i = (spare w).val ∧ b = false) ∨
      (decodeCNF w)[j][i]? = some (some b) := by
  have h : j < clauseCount w := (clauseCount_spec w).symm ▸ hj
  simp only [meets, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, h, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
  rw [← lookup_spec hj]
  rcases lookup_shape w i j h with he | ⟨a, he⟩ <;> simp [he]

private abbrev incidence (w : Word) : Incidence (slots w) :=
  fun i b j p => meets w i.val b j.val p

private theorem own_pair (w : Word) (i : Fin (slots w)) (b : Bool) :
    incidence w i b i true := by simp [incidence, meets]

private theorem dense_iff_coloring (w : Word) :
    SAT w ↔ ∃ color : Fin (slots w) → Bool → Bool,
      ∀ j p s, ∃ i b, incidence w i b j p ∧ color i b = s := by
  constructor
  · rintro ⟨a, ha⟩
    let value (i : Fin (slots w)) := if i = spare w then true else a[i.val]?.getD false
    let color (i : Fin (slots w)) (b : Bool) := b == value i
    have chooseSign (i : Fin (slots w)) (s : Bool) :
        color i (if s then value i else !(value i)) = s := by
      cases s <;> cases h : value i <;> simp [color, h]
    refine ⟨color, fun j p s => ?_⟩
    cases p
    · by_cases hj : j.val < (decodeCNF w).length
      · cases s
        · exact ⟨spare w, false, (meets_clause false hj).mpr (Or.inl ⟨rfl, rfl⟩),
            by simp [color, value]⟩
        · obtain ⟨i, b, hi, hb⟩ := ha _ (List.getElem_mem hj)
          have hil := (List.getElem?_eq_some_iff.mp hi).choose
          have hl : (decodeCNF w)[j.val].length ≤ w.length := by
            simpa using length_le_of_mem_decodeAux w [] _ (List.getElem_mem hj)
          let k : Fin (slots w) := ⟨i, by unfold slots; omega⟩
          have hk : k ≠ spare w := by
            intro h
            have he := congrArg Fin.val h
            change i = w.length + 1 at he
            omega
          exact ⟨k, b, (meets_clause b hj).mpr (Or.inr hi), by
            simp [color, value, hk, show k.val = i from rfl, hb]⟩
      · have h : ¬ j.val < clauseCount w := by simpa [clauseCount_spec] using hj
        exact ⟨spare w, _, by simp [incidence, meets, h], chooseSign (spare w) s⟩
    · exact ⟨j, _, own_pair w j _, chooseSign j s⟩
  · rintro ⟨color, hc⟩
    let goalColor := !(color (spare w) false)
    let value (i : Fin (slots w)) := color i true == goalColor
    have opposite (i : Fin (slots w)) : color i false ≠ color i true := by
      obtain ⟨j, b, hj, hb⟩ := hc i true false
      obtain ⟨k, d, hk, hd⟩ := hc i true true
      have hj' : j = i := Fin.ext (by simpa [incidence, meets] using hj)
      have hk' : k = i := Fin.ext (by simpa [incidence, meets] using hk)
      subst j
      subst k
      cases b <;> cases d <;> simp_all
    refine ⟨List.ofFn value, fun c hc' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
    let clauseIndex : Fin (slots w) := ⟨j, by
      have h := clauseCount_le w
      rw [clauseCount_spec] at h
      unfold slots
      omega⟩
    obtain ⟨i, b, hi, hb⟩ := hc clauseIndex false goalColor
    rcases (meets_clause b hj).mp hi with ⟨he, rfl⟩ | h
    · have e : i = spare w := Fin.ext he
      subst i
      cases h : color (spare w) false <;> simp [goalColor, h] at hb
    · refine ⟨i.val, b, h, ?_⟩
      have hv : value i = b := by
        have ho := opposite i
        cases b <;> cases h₁ : color i false <;> cases h₂ : color i true <;>
          simp_all [value]
      simpa [List.getElem?_ofFn, i.isLt] using congrArg some hv

private def code {n : ℕ} : Vertex n → ℕ
  | .tip false => 0
  | .tip true => 1
  | .lit i b => 2 + 6 * i.val + (if b then 1 else 0)
  | .clause i p s => 2 + 6 * i.val + ((if p then 2 else 4) + (if s then 1 else 0))

private theorem code_lt {n : ℕ} (v : Vertex n) : code v < 2 + 6 * n := by
  cases v with
  | tip s =>
    exact Nat.lt_of_lt_of_le (show code (Vertex.tip (n := n) s) < 2 by cases s <;> simp [code])
      (Nat.le_add_right 2 _)
  | lit i b => have := i.isLt; simp only [code]; split <;> omega
  | clause i p s => have := i.isLt; simp only [code]; split <;> split <;> omega

private noncomputable def numbering (n : ℕ) : Vertex n ≃ Fin (2 + 6 * n) :=
  Equiv.ofBijective (fun v => ⟨code v, code_lt v⟩) (by
    constructor
    · intro u v h
      have he := congrArg Fin.val h
      change code u = code v at he
      cases u <;> cases v
      all_goals repeat' casesm Bool
      all_goals
        simp only [code, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd] at he
        first | omega | rfl | (congr 1; exact Fin.ext (by omega))
    · intro k
      have hk := k.isLt
      by_cases h₀ : k.val = 0
      · exact ⟨.tip false, Fin.ext h₀.symm⟩
      by_cases h₁ : k.val = 1
      · exact ⟨.tip true, Fin.ext h₁.symm⟩
      let i : Fin n := ⟨(k.val - 2) / 6, by omega⟩
      have ht : (k.val - 2) % 6 < 6 := Nat.mod_lt _ (by decide)
      have he : k.val = 2 + 6 * i.val + (k.val - 2) % 6 := by dsimp [i]; omega
      generalize (k.val - 2) % 6 = t at ht he
      interval_cases t
      · exact ⟨.lit i false, Fin.ext (by change code (.lit i false) = _; rw [he]; rfl)⟩
      · exact ⟨.lit i true, Fin.ext (by change code (.lit i true) = _; rw [he]; rfl)⟩
      · exact ⟨.clause i true false, Fin.ext (by
          change code (.clause i true false) = _; rw [he]; rfl)⟩
      · exact ⟨.clause i true true, Fin.ext (by
          change code (.clause i true true) = _; rw [he]; rfl)⟩
      · exact ⟨.clause i false false, Fin.ext (by
          change code (.clause i false false) = _; rw [he]; rfl)⟩
      · exact ⟨.clause i false true, Fin.ext (by
          change code (.clause i false true) = _; rw [he]; rfl)⟩)

private def kind (u : ℕ) := (u - 2) % 6
private def index (u : ℕ) := (u - 2) / 6
private def right (u : ℕ) := (kind u == 3) || (kind u == 5)

private def touches (w : Word) (l c : ℕ) :=
  meets w (index l) (kind l == 1) (index c) (decide (kind c < 4))

private def adjTest (w : Word) (u v : ℕ) : Bool :=
  if decide (u < 2) then
    if decide (v < 2) || decide (kind v < 2) then false else (u == 1) == right v
  else if decide (v < 2) then
    if decide (kind u < 2) then false else (v == 1) == right u
  else if decide (kind u < 2) then
    if decide (kind v < 2) then u != v else touches w u v
  else if decide (kind v < 2) then touches w v u
  else right u != right v

private theorem index_code {n : ℕ} (i : Fin n) (k : ℕ) (hk : k < 6) :
    index (2 + 6 * i.val + k) = i.val := by unfold index; omega

private theorem kind_code {n : ℕ} (i : Fin n) (k : ℕ) (hk : k < 6) :
    kind (2 + 6 * i.val + k) = k := by unfold kind; omega

private theorem index_code_zero {n : ℕ} (i : Fin n) : index (2 + 6 * i.val) = i.val := by
  unfold index; omega

private theorem kind_code_zero {n : ℕ} (i : Fin n) : kind (2 + 6 * i.val) = 0 := by
  unfold kind; omega

private theorem adjTest_spec (w : Word) (u v : Vertex (slots w)) :
    adjTest w (code u) (code v) ↔ (source (incidence w)).Adj u v := by
  change adjTest w (code u) (code v) ↔ linked (incidence w) u v
  cases u <;> cases v
  all_goals repeat' casesm Bool
  all_goals simp only [code, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, linked]
  all_goals simp (disch := omega) [adjTest, touches, right, kind_code, index_code, kind_code_zero,
    index_code_zero, incidence, Fin.ext_iff, show ∀ a k : ℕ, ¬ (2 + a + k < 2) by omega,
    show ∀ a : ℕ, ¬ (2 + a < 2) by omega]
  all_goals omega

private def order (w : Word) := 2 + 6 * slots w

private def edgeList (w : Word) : List (ℕ × ℕ) :=
  ((List.range (order w)).product (List.range (order w))).filter
    fun e => decide (e.1 < e.2) && adjTest w e.1 e.2

private def instanceOf (w : Word) : GraphContractabilityInstance :=
  (order w, edgeList w, 4, pathEdges)

private theorem mem_edges (w : Word) (u v : ℕ) :
    (u, v) ∈ edgeList w ↔ u < order w ∧ v < order w ∧ u < v ∧ adjTest w u v := by
  simp [edgeList, and_assoc]

private theorem well_formed (w : Word) : WellFormed (instanceOf w) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_, ?_⟩
  · rintro ⟨u, v⟩ h
    obtain ⟨hu, hv, hlt, _⟩ := (mem_edges w u v).mp h
    exact ⟨hu, hv, hlt.ne, fun h' => hlt.not_gt ((mem_edges w v u).mp h').2.2.1⟩
  · change pathEdges.Nodup ∧
      ∀ e ∈ pathEdges, e.1 < 4 ∧ e.2 < 4 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ pathEdges
    simp

private noncomputable def sourceIso (w : Word) : source (incidence w) ≃g GraphG (instanceOf w) where
  toEquiv := numbering (slots w)
  map_rel_iff' := by
    intro u v
    change ((numbering (slots w) u ≠ numbering (slots w) v) ∧
      ((code u, code v) ∈ edgeList w ∨ (code v, code u) ∈ edgeList w)) ↔
        (source (incidence w)).Adj u v
    rw [mem_edges, mem_edges]
    simp only [order, code_lt, true_and, adjTest_spec]
    constructor
    · intro h
      exact h.2.elim And.right (fun h' => h'.2.symm)
    · intro h
      have hn : code u ≠ code v :=
        fun he => h.ne ((numbering (slots w)).injective (Fin.ext he))
      exact ⟨fun he => hn (congrArg Fin.val he), (lt_or_gt_of_ne hn).imp
        (fun hlt => ⟨hlt, h⟩) (fun hlt => ⟨hlt, h.symm⟩)⟩

private theorem transfer {α β γ : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (iso : G ≃g H) {P : SimpleGraph γ} (f : β → γ)
    (hc : ∀ x, (H.induce {v | f v = x}).Connected) (hm : H.map f = P) :
    (∀ x, (G.induce {v | f (iso v) = x}).Connected) ∧
      G.map (f ∘ iso) = P := by
  constructor
  · intro x
    let e : (G.induce {v | f (iso v) = x}) ≃g (H.induce {v | f v = x}) :=
      { toEquiv :=
          { toFun := fun v => ⟨iso v.1, v.2⟩
            invFun := fun v => ⟨iso.symm v.1, by
              change f (iso (iso.symm v.1)) = x
              rw [iso.apply_symm_apply]
              exact v.2⟩
            left_inv := fun v => Subtype.ext (iso.symm_apply_apply v.1)
            right_inv := fun v => Subtype.ext (iso.apply_symm_apply v.1) }
        map_rel_iff' := iso.map_rel_iff }
    exact e.connected_iff.mpr (hc x)
  · rw [← hm]
    ext x y
    constructor
    · rintro ⟨hne, u, v, h, hu, hv⟩
      exact ⟨hne, iso u, iso v, iso.map_rel_iff.mpr h, hu, hv⟩
    · rintro ⟨hne, u, v, h, hu, hv⟩
      exact ⟨hne, iso.symm u, iso.symm v, iso.symm.map_rel_iff.mpr h,
        by simpa [Function.comp_def] using hu, by simpa [Function.comp_def] using hv⟩

private theorem feasible_iff (w : Word) : SAT w ↔ GraphContractabilityFeasible (instanceOf w) := by
  rw [dense_iff_coloring]
  let base : Fin (slots w) := spare w
  constructor
  · rintro ⟨color, hc⟩
    obtain ⟨f, hf, hm⟩ := contraction_of_coloring base color hc
    exact ⟨_, transfer (sourceIso w).symm f hf hm⟩
  · rintro ⟨f, hf, hm⟩
    obtain ⟨hc, hmap⟩ := transfer (sourceIso w) f hf hm
    exact coloring_of_contraction base (own_pair w) hc hmap

private abbrev Unary (m : Word → ℕ) := IsPolyTime (fun x => List.replicate (m x) false)

private theorem unary_length {f : Word → Word} (hf : IsPolyTime f) :
    Unary (fun x => (f x).length) := by
  simpa [Function.comp_def] using hf.comp (polySize Polynomial.X)

open Cslib.Complexity.Karp in
private theorem poly_binary_length : IsPolyTime (fun x : Word => encodeNat x.length) := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (x.map fun _ => EmitSS.U)
  obtain ⟨v, T, ht, ho, -⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  refine ⟨v, T, ?_, ?_⟩
  · simpa [S, UnaryNat.component] using ht
  · change T .O = List.map id _
    simpa using ho

private theorem Unary.binary {m : Word → ℕ} (hm : Unary m) :
    IsPolyTime (fun x => encodeNat (m x)) := by
  simpa [Function.comp_def] using hm.comp poly_binary_length

private theorem Unary.lt {m n : Word → ℕ} (hm : Unary m) (hn : Unary n) :
    IsPolyTime (fun x => decide (m x < n x)) := by
  simpa only [decode_encodeNat] using polyNatLt hm.binary hn.binary

private theorem Unary.eq {m n : Word → ℕ} (hm : Unary m) (hn : Unary n) :
    IsPolyTime (fun x => m x == n x) := by
  simpa only [decode_encodeNat, ← Bool.beq_eq_decide_eq] using polyNatEq hm.binary hn.binary

private theorem unary_const (k : ℕ) : Unary (fun _ => k) := polyConst _

private theorem Unary.minusTwo {m : Word → ℕ} (hm : Unary m) :
    Unary (fun x => m x - 2) := by
  simpa [Function.comp_def, List.tail_replicate, Nat.sub_sub] using
    (hm.comp polyTail).comp polyTail

private def digitStep (emit : Bool) (q : Fin 6) (_ : Bool) : Fin 6 × Word :=
  (q + 1, if emit && q == 5 then [false] else [])

private theorem digits_run (emit : Bool) (finish : Fin 6 → Word) (k : ℕ) :
    scan (digitStep emit) finish 0 (List.replicate k false) =
      List.replicate (if emit then k / 6 else 0) false ++ finish ⟨k % 6, by omega⟩ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < 6
    · interval_cases k <;> cases emit <;> rfl
    · let t := k - 6
      have he : k = 6 + t := by omega
      have hh := ih t (by omega)
      conv_lhs => rw [he, List.replicate_add]
      have advance (x : Word) :
          scan (digitStep emit) finish 0 (List.replicate 6 false ++ x) =
            (if emit then [false] else []) ++ scan (digitStep emit) finish 0 x := by
        cases emit <;> rfl
      rw [advance, hh]
      have hr : k % 6 = t % 6 := by omega
      have hd : k / 6 = t / 6 + 1 := by omega
      cases emit <;> simp [hr, hd, List.replicate_succ]

private theorem Unary.mod6 {m : Word → ℕ} (hm : Unary m) : Unary (fun x => kind (m x)) := by
  let finish (q : Fin 6) := List.replicate q.val false
  simpa [Unary, Function.comp_def, digits_run, kind, finish] using
    hm.minusTwo.comp (polyScan (digitStep false) finish 0)

private theorem Unary.div6 {m : Word → ℕ} (hm : Unary m) :
    Unary (fun x => index (m x)) := by
  simpa [Unary, Function.comp_def, digits_run, index] using
    hm.minusTwo.comp (polyScan (digitStep true) (fun _ => []) 0)

private theorem poly_meets {w : Word → Word} {i j : Word → ℕ} {b p : Word → Bool}
    (hw : IsPolyTime w) (hi : Unary i) (hj : Unary j)
    (hb : IsPolyTime b) (hp : IsPolyTime p) :
    IsPolyTime (fun x => meets (w x) (i x) (b x) (j x) (p x)) := by
  have ht : IsPolyTime (fun x => table (w x)) := hw.comp (polyScan _ _ _)
  have hn : Unary (fun x => clauseCount (w x)) :=
    unary_length ((ht.comp (polyScan _ _ _)).comp polyTail)
  have hs : Unary (fun x => (spare (w x)).val) := by
    simpa [Unary, spare, List.replicate_add] using polyAppend (unary_length hw) (unary_const 1)
  have hl : IsPolyTime (fun x => lookup (w x) (i x) (j x)) :=
    polyFrameAt hi.binary (polyFrameAt hj.binary ht)
  exact polyIteB hp (hi.eq hj) (polyIteB (hj.lt hn)
    (IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.and (hi.eq hs) (polyNotB hb))
      (IsPolyTime.combine Bool.and (polyNotB (hl.comp polyIsEmpty))
        (IsPolyTime.combine (· == ·) (polyHead hl) hb))) (hi.eq hs))

private theorem poly_adjTest {w : Word → Word} {u v : Word → ℕ}
    (hw : IsPolyTime w) (hu : Unary u) (hv : Unary v) :
    IsPolyTime (fun x => adjTest (w x) (u x) (v x)) := by
  have hr {a : Word → ℕ} (ha : Unary a) : IsPolyTime (fun x => right (a x)) :=
    IsPolyTime.combine Bool.or (ha.mod6.eq (unary_const 3)) (ha.mod6.eq (unary_const 5))
  have ht {a b : Word → ℕ} (ha : Unary a) (hb : Unary b) :
      IsPolyTime (fun x => touches (w x) (a x) (b x)) :=
    poly_meets hw ha.div6 hb.div6 (ha.mod6.eq (unary_const 1)) (hb.mod6.lt (unary_const 4))
  have hf : IsPolyTime (fun _ : Word => false) := polyHead (polyConst [false])
  have h₂ := unary_const 2
  have h₁ := unary_const 1
  unfold adjTest
  exact polyIteB (hu.lt h₂)
    (polyIteB (IsPolyTime.combine Bool.or (hv.lt h₂) (hv.mod6.lt h₂)) hf
      (IsPolyTime.combine (· == ·) (hu.eq h₁) (hr hv)))
    (polyIteB (hv.lt h₂)
      (polyIteB (hu.mod6.lt h₂) hf (IsPolyTime.combine (· == ·) (hv.eq h₁) (hr hu)))
      (polyIteB (hu.mod6.lt h₂)
        (polyIteB (hv.mod6.lt h₂) (polyNotB (hu.eq hv)) (ht hu hv))
        (polyIteB (hv.mod6.lt h₂) (ht hv hu) (polyNotB (IsPolyTime.combine (· == ·)
          (hr hu) (hr hv))))))

private theorem encode_edges (w : Word) : bitEncode (edgeList w) =
    (List.range (order w)).flatMap fun u => (List.range (order w)).flatMap fun v =>
      if decide (u < v) && adjTest w u v then delimit (delimit (encodeNat u) ++ encodeNat v)
      else [] := by
  let keep (e : ℕ × ℕ) := decide (e.1 < e.2) && adjTest w e.1 e.2
  have flatten (pairs : List (ℕ × ℕ)) :
      bitEncode (pairs.filter keep) =
        pairs.flatMap (fun (u, v) => if keep (u, v) then
          delimit (delimit (encodeNat u) ++ encodeNat v) else []) := by
    induction pairs with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      cases h : keep (u, v)
      · simpa only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
          List.nil_append] using ih
      · simp only [List.filter_cons, h, ↓reduceIte, List.flatMap_cons, ← ih]
        rfl
  change bitEncode (((List.range (order w)).product (List.range (order w))).filter keep) = _
  rw [flatten]
  simp [List.product, List.flatMap_assoc, List.flatMap_map, keep]

private theorem unary_order {w : Word → Word} (hw : IsPolyTime w) :
    Unary (fun x => order (w x)) := by
  have h := hw.comp (polySize (Polynomial.C 6 * Polynomial.X + Polynomial.C 14))
  convert h using 2 with x
  simp [order, slots, Nat.mul_add]
  omega

private theorem reduction_poly : IsPolyTime (fun w => bitEncode (instanceOf w)) := by
  have hid : IsPolyTime (fun w : Word => w) := polyDecode polyEncode
  have he : IsPolyTime (fun w => bitEncode (edgeList w)) := by
    simp only [encode_edges]
    apply polyFlatMapRange (unary_order hid)
    apply polyFlatMapRange (unary_order polyAfterFrame)
    have hu := unary_length (polyAfterFrame.comp polyFirstFrame)
    have hv := unary_length polyFirstFrame
    exact polyIte (IsPolyTime.combine Bool.and (hu.lt hv)
      (poly_adjTest (polyAfterFrame.comp polyAfterFrame) hu hv))
      ((polyPack hu.binary hv.binary).comp polyDelimit) (polyConst [])
  exact polyPack (unary_order hid).binary (polyPack he
    (polyConst (bitEncode ((4 : ℕ), pathEdges))))

end Helpers

/-- **SAT reduces to GRAPH CONTRACTABILITY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT51] (Statman, unpublished);
Brouwer and Veldman (1987). -/
public theorem satDec_polyManyOneRed_graphContractability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphContractabilityDec
    := by
  apply (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    cook_levin_SAT_np_complete.1).trans
  refine ⟨_, reduction_poly, fun w => ?_⟩
  rw [Bool.eq_iff_iff]
  simpa [Cslib.Complexity.DenseSAT.denseSatDec, graphContractabilityDec,
    BitstringEncoding.bitDecode_bitEncode, well_formed] using
    feasible_iff w

end MetaMathlibExt.Complexity.NPComplete.GraphContractability
