/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.ListBasic
import Mathlib.Data.List.Enum

/-!
# BANDWIDTH for caterpillars with hairs of length at most 3 belongs to NP

This module proves `bandwidthCaterpillarsHairLengthThree_mem_NP`: BANDWIDTH for caterpillars with
hairs of length at most 3 belongs to `Cslib.Complexity.NP`. The proof is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree

open MetaMathlibExt BitstringEncoding DecodedInputTests
open Bandwidth (BandwidthInstance BandwidthFeasible)
open GraphColoring.Verification (ok)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit

private abbrev Edge := ℕ × ℕ

-- A certificate for an instance `(n, E, K)` is a tuple `(C, P, B, R)`: colors for the endpoints
-- of every edge of `E` (the GRAPH COLORING certificate `GraphColoring.Verification.ok` with `n`
-- colors, which certifies that `E` is a simple edge list), the ordering `P` of the vertices, the
-- body `B` of the caterpillar, and records `(v, p, t, d, w, a, b)`: vertex `v` stands at position
-- `p` of `P`, `t = p + K`, `d` is its depth (`0` on the body), `w` is its parent (adjacent, one
-- level closer to the body) and `a`, `b` are its neighbours when `d > 0`.
private abbrev Rec := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev Cert := List Edge × List ℕ × List ℕ × List Rec

private def key (x : Rec) : ℕ := x.1
private def pos (x : Rec) : ℕ := x.2.1
private def top (x : Rec) : ℕ := x.2.2.1
private def depth (x : Rec) : ℕ := x.2.2.2.1
private def parent (x : Rec) : ℕ := x.2.2.2.2.1
private def nb₁ (x : Rec) : ℕ := x.2.2.2.2.2.1
private def nb₂ (x : Rec) : ℕ := x.2.2.2.2.2.2

/-! ### The decoded check -/

private def linked (E : List Edge) (u v : ℕ) : Bool :=
  E.any fun e => decide (e.1 = u) && decide (e.2 = v) || decide (e.1 = v) && decide (e.2 = u)

-- Consecutive body vertices are adjacent; the last one is paired with the sentinel `n`.
private def chainZip (n : ℕ) (E : List Edge) (B : List ℕ) : Bool :=
  (B.zip (B.tail ++ [n])).all fun p => decide (p.2 = n) || linked E p.1 p.2

private def chainOk (n : ℕ) (E : List Edge) (B : List ℕ) : Bool :=
  decide (B.length = (B.tail ++ [n]).length) && chainZip n E B

-- Every edge at the vertex ends in one of its two listed neighbours.
private def hairOk (E : List Edge) (x : Rec) : Bool :=
  E.all fun e => (!decide (e.1 = key x) || decide (e.2 = nb₁ x) || decide (e.2 = nb₂ x)) &&
    (!decide (e.2 = key x) || decide (e.1 = nb₁ x) || decide (e.1 = nb₂ x))

private def recOk (K : ℕ) (E : List Edge) (P B : List ℕ) (R : List Rec) (x : Rec) : Bool :=
  decide (pos x < P.length) && decide (P.getD (pos x) 0 = key x) && decide (pos x + K = top x) &&
    (decide (depth x = 0) && B.contains (key x) ||
      !decide (depth x = 0) && decide (depth x ≤ 3) && linked E (key x) (parent x) &&
        R.any (fun y => decide (key y = parent x) && decide (depth y + 1 = depth x)) &&
        hairOk E x)

private def edgeOk (R : List Rec) (e : Edge) : Bool :=
  R.any fun x => decide (key x = e.1) &&
    R.any fun y => decide (key y = e.2) && !decide (top y < pos x) && !decide (top x < pos y)

private def check (n K : ℕ) (E C : List Edge) (P B : List ℕ) (R : List Rec) : Bool :=
  ok n n E C && !decide (K = 0) && !decide (n < K) && decide (E.length + 1 = n) &&
    decide (P.length = n) && decide P.Nodup && P.all (fun p => decide (p < n)) &&
    decide B.Nodup && B.all (fun b => decide (b < n)) && chainOk n E B &&
    P.all (fun p => R.any fun x => decide (key x = p)) && R.all (recOk K E P B R) &&
    E.all (edgeOk R)

private theorem check_iff (n K : ℕ) (E C : List Edge) (P B : List ℕ) (R : List Rec) :
    check n K E C P B R = true ↔ ok n n E C = true ∧ 0 < K ∧ K ≤ n ∧ E.length + 1 = n ∧
      P.length = n ∧ P.Nodup ∧ (∀ p ∈ P, p < n) ∧ B.Nodup ∧ (∀ b ∈ B, b < n) ∧
      chainOk n E B = true ∧ (∀ p ∈ P, ∃ x ∈ R, key x = p) ∧
      (∀ x ∈ R, recOk K E P B R x = true) ∧ ∀ e ∈ E, edgeOk R e = true := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, not_lt, and_assoc,
    Nat.pos_iff_ne_zero]

private theorem linked_iff (E : List Edge) (u v : ℕ) :
    linked E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  rw [linked, List.any_eq_true]
  constructor
  · rintro ⟨⟨a, b⟩, he, h⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl he, Or.inr he]
  · rintro (h | h)
    · exact ⟨_, h, by simp⟩
    · exact ⟨_, h, by simp⟩

private theorem recOk_iff {K : ℕ} {E : List Edge} {P B : List ℕ} {R : List Rec} {x : Rec} :
    recOk K E P B R x = true ↔ pos x < P.length ∧ P.getD (pos x) 0 = key x ∧
      pos x + K = top x ∧ ((depth x = 0 ∧ key x ∈ B) ∨ (depth x ≠ 0 ∧ depth x ≤ 3 ∧
        ((key x, parent x) ∈ E ∨ (parent x, key x) ∈ E) ∧
        (∃ y ∈ R, key y = parent x ∧ depth y + 1 = depth x) ∧ hairOk E x = true)) := by
  simp only [recOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.contains_iff_mem, List.any_eq_true,
    linked_iff, and_assoc]

/-! ### Soundness -/

private theorem adj_iff {n : ℕ} {E : List Edge} {u v : Fin n} :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj u v ↔ u ≠ v ∧ ((u.1, v.1) ∈ E ∨ (v.1, u.1) ∈ E) :=
  Iff.rfl

-- A nodup list of `n` numbers below `n` is an ordering of `0, …, n - 1`.
private theorem perm_range {n : ℕ} {P : List ℕ} (hnd : P.Nodup) (hl : P.length = n)
    (hlt : ∀ p ∈ P, p < n) : P.Perm (List.range n) := by
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 fun a => ?_
  rw [List.mem_range]
  refine ⟨hlt a, fun ha => ?_⟩
  have hsub : P.toFinset ⊆ Finset.range n := fun p hp =>
    Finset.mem_range.mpr (hlt p (List.mem_toFinset.mp hp))
  have hcard : (Finset.range n).card ≤ P.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hl]
  rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hsub hcard]
  exact Finset.mem_range.mpr ha

-- The body list, read as vertices.
private def bodyOf {n : ℕ} (B : List ℕ) (hB : ∀ b ∈ B, b < n) : List (Fin n) :=
  B.pmap Fin.mk hB

private theorem mem_bodyOf {n : ℕ} {B : List ℕ} {hB : ∀ b ∈ B, b < n} {v : Fin n} :
    v ∈ bodyOf B hB ↔ v.1 ∈ B := by
  simp only [bodyOf, List.mem_pmap]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨v.1, h, rfl⟩

private theorem chain_of_chainOk {n : ℕ} {E : List Edge} {B : List ℕ} (hB : ∀ b ∈ B, b < n)
    (hnd : B.Nodup) (h : chainZip n E B = true) :
    (bodyOf B hB).IsChain (Cslib.Complexity.Karp.edgeGraph n E).Adj := by
  induction B with
  | nil => exact List.IsChain.nil
  | cons a B ih =>
    cases B with
    | nil => exact List.IsChain.singleton _
    | cons b B =>
      have hab : a ≠ b := fun h' => (List.nodup_cons.mp hnd).1 (h' ▸ List.mem_cons_self ..)
      simp only [chainZip, List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨h₁, h₂⟩ := h
      have hb := hB b (by simp)
      have hrest : chainZip n E (b :: B) = true := by
        simpa [chainZip] using h₂
      have ih' := ih (fun c hc => hB c (List.mem_cons_of_mem _ hc)) (List.nodup_cons.mp hnd).2
        hrest
      simp only [bodyOf, List.pmap] at ih' ⊢
      refine List.IsChain.cons_cons ?_ ih'
      rw [adj_iff]
      refine ⟨fun h' => hab (Fin.mk.inj h'), ?_⟩
      rcases h₁ with h₁ | h₁
      · omega
      · exact (linked_iff E a b).1 h₁

private theorem reachable_of_chain {n : ℕ} {G : SimpleGraph (Fin n)} {l : List (Fin n)}
    (h : l.IsChain G.Adj) : ∀ a ∈ l, ∀ b ∈ l, G.Reachable a b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih h.tail
    have hx : ∀ b ∈ l, G.Reachable x b := by
      cases l with
      | nil => simp
      | cons y l =>
        have hxy : G.Reachable x y := (List.isChain_cons_cons.mp h).1.reachable
        intro b hb
        exact hxy.trans (ih' y (List.mem_cons_self ..) b hb)
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact SimpleGraph.Reachable.refl _
    · exact hx b hb'
    · exact (hx a ha').symm
    · exact ih' a ha' b hb'

-- Following parents from a record of depth `d` reaches the body by a walk of length at most `d`.
private theorem walk_to_body {n K : ℕ} {E : List Edge} {P B : List ℕ} {R : List Rec}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)
    (hrec : ∀ x ∈ R, recOk K E P B R x = true) (d : ℕ) :
    ∀ u : Fin n, (∃ x ∈ R, key x = u.1 ∧ depth x = d) →
      ∃ w : Fin n, w.1 ∈ B ∧ ∃ p : (Cslib.Complexity.Karp.edgeGraph n E).Walk u w,
        p.length ≤ d := by
  induction d with
  | zero =>
    rintro u ⟨x, hx, hxu, hxd⟩
    obtain ⟨-, -, -, h⟩ := recOk_iff.mp (hrec x hx)
    rcases h with ⟨-, hB⟩ | ⟨hne, -⟩
    · exact ⟨u, hxu ▸ hB, SimpleGraph.Walk.nil, le_rfl⟩
    · exact absurd hxd hne
  | succ d ih =>
    rintro u ⟨x, hx, hxu, hxd⟩
    obtain ⟨-, -, -, h⟩ := recOk_iff.mp (hrec x hx)
    rcases h with ⟨h0, -⟩ | ⟨-, -, hl, ⟨y, hy, hyp, hyd⟩, -⟩
    · omega
    · have hbound : parent x < n ∧ key x ≠ parent x := by
        rcases hl with hl | hl
        · exact ⟨(hE _ hl).2.1, (hE _ hl).2.2.1⟩
        · exact ⟨(hE _ hl).1, fun h => (hE _ hl).2.2.1 h.symm⟩
      let w : Fin n := ⟨parent x, hbound.1⟩
      have hadj : (Cslib.Complexity.Karp.edgeGraph n E).Adj u w := by
        rw [adj_iff]
        refine ⟨fun h => hbound.2 (hxu.trans (congrArg Fin.val h)), ?_⟩
        rw [← hxu]
        exact hl
      obtain ⟨b, hb, p, hp⟩ := ih w ⟨y, hy, hyp, by omega⟩
      exact ⟨b, hb, SimpleGraph.Walk.cons hadj p, by simp; omega⟩

private theorem sound {n K : ℕ} {E C : List Edge} {P B : List ℕ} {R : List Rec}
    (h : check n K E C P B R = true) :
    WellFormed (n, E, K) ∧ BandwidthFeasible (n, E, K) := by
  classical
  obtain ⟨hok, hK, hKn, hEn, hPl, hPnd, hPlt, hBnd, hBlt, hchain, hcov, hrec, hedge⟩ :=
    (check_iff n K E C P B R).1 h
  obtain ⟨hEnd, hE⟩ := (GraphColoring.Verification.sound hok).1
  have hperm := perm_range hPnd hPl hPlt
  have hmemP {v : ℕ} (hv : v < n) : v ∈ P := hperm.symm.subset (List.mem_range.mpr hv)
  let G := Cslib.Complexity.Karp.edgeGraph n E
  -- Every vertex reaches the body.
  have hreach (u : Fin n) : ∃ x ∈ R, key x = u.1 ∧ ∃ w : Fin n, w.1 ∈ B ∧
      ∃ p : G.Walk u w, p.length ≤ depth x := by
    obtain ⟨x, hx, hxu⟩ := hcov u.1 (hmemP u.2)
    exact ⟨x, hx, hxu, walk_to_body hE hrec (depth x) u ⟨x, hx, hxu, rfl⟩⟩
  have hbody := chain_of_chainOk hBlt hBnd (Bool.and_eq_true _ _ ▸ hchain).2
  have hconn : G.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨-, -, -, w₁, hw₁, p₁, -⟩ := hreach u
    obtain ⟨-, -, -, w₂, hw₂, p₂, -⟩ := hreach v
    exact (p₁.reachable.trans (reachable_of_chain hbody w₁ (mem_bodyOf.mpr hw₁) w₂
      (mem_bodyOf.mpr hw₂))).trans p₂.reachable.symm
  have htree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [TreeMinorContainment.card_edgeSet_edgeGraph hEnd hE, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    exact hEn
  refine ⟨⟨⟨hEnd, hE⟩, ⟨htree, bodyOf B hBlt, ?_, hbody, fun v hv => ?_⟩, hK, hKn⟩, P, hperm,
    fun e he => ?_⟩
  · exact hBnd.pmap fun _ _ _ _ h => Fin.mk.inj h
  · -- A vertex off the body: its record has positive depth.
    have hvB : v.1 ∉ B := fun h => hv (mem_bodyOf.mpr h)
    obtain ⟨x, hx, hxv, w, hw, p, hp⟩ := hreach v
    obtain ⟨-, -, -, hcase⟩ := recOk_iff.mp (hrec x hx)
    rcases hcase with ⟨-, hB⟩ | ⟨-, hd3, -, -, hhair⟩
    · exact absurd (hxv ▸ hB) hvB
    refine ⟨?_, w, mem_bodyOf.mpr hw, (SimpleGraph.dist_le p).trans (hp.trans hd3)⟩
    -- Its neighbours are among `nb₁ x` and `nb₂ x`.
    have hsub : G.neighborFinset v ⊆
        Finset.univ.filter fun w : Fin n => w.1 = nb₁ x ∨ w.1 = nb₂ x := by
      intro w hw'
      rw [SimpleGraph.mem_neighborFinset, adj_iff] at hw'
      simp only [hairOk, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq] at hhair
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw'.2 with he' | he'
      · rcases (hhair _ he').1 with (h | h) | h
        · exact absurd hxv.symm h
        · exact Or.inl h
        · exact Or.inr h
      · rcases (hhair _ he').2 with (h | h) | h
        · exact absurd hxv.symm h
        · exact Or.inl h
        · exact Or.inr h
    have hcard : (Finset.univ.filter fun w : Fin n => w.1 = nb₁ x ∨ w.1 = nb₂ x).card ≤ 2 := by
      rw [← Finset.card_map Fin.valEmbedding]
      refine (Finset.card_le_card fun a ha => ?_).trans (Finset.card_le_two (a := nb₁ x)
        (b := nb₂ x))
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply] at ha
      obtain ⟨w, hw, rfl⟩ := ha
      rcases hw with hw | hw <;> simp [hw]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans hcard
  · -- Each edge has records within `K`.
    have h := hedge e he
    simp only [edgeOk, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, not_lt] at h
    obtain ⟨x, hx, hx₁, y, hy, ⟨hy₁, h₁⟩, h₂⟩ := h
    obtain ⟨hxl, hxP, hxt, -⟩ := recOk_iff.mp (hrec x hx)
    obtain ⟨hyl, hyP, hyt, -⟩ := recOk_iff.mp (hrec y hy)
    have ix : P.idxOf e.1 = pos x := by
      rw [← hx₁, ← hxP, List.getD_eq_getElem _ _ hxl, hPnd.idxOf_getElem]
    have iy : P.idxOf e.2 = pos y := by
      rw [← hy₁, ← hyP, List.getD_eq_getElem _ _ hyl, hPnd.idxOf_getElem]
    dsimp only
    rw [ix, iy]
    unfold Nat.dist
    omega

/-! ### Completeness -/

private theorem chainZip_of_chain {n : ℕ} {E : List Edge} {l : List (Fin n)}
    (h : l.IsChain (Cslib.Complexity.Karp.edgeGraph n E).Adj) :
    chainZip n E (l.map Fin.val) = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp [chainZip]
    | cons b l =>
      obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
      have ih' := ih hrest
      simp only [chainZip, List.map_cons, List.tail_cons, List.cons_append, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true] at ih' ⊢
      refine ⟨?_, by simpa using ih'⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ((linked_iff E a.1 b.1).2 (adj_iff.mp hab).2)

private theorem chainOk_of_chain {n : ℕ} {E : List Edge} {l : List (Fin n)} (hl : l ≠ [])
    (h : l.IsChain (Cslib.Complexity.Karp.edgeGraph n E).Adj) :
    chainOk n E (l.map Fin.val) = true := by
  rw [chainOk, chainZip_of_chain h, Bool.and_true, decide_eq_true_eq]
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => simp

private theorem mem_two {l : List ℕ} (hl : l.length ≤ 2) {x : ℕ} (hx : x ∈ l) :
    x = l.getD 0 0 ∨ x = l.getD 1 0 := by
  match l, hl, hx with
  | [a], _, hx => simp at hx; simp [hx]
  | [a, b], _, hx =>
    rcases List.mem_pair.mp hx with rfl | rfl
    · simp
    · simp

private theorem complete_math {n K : ℕ} {E : List Edge} (hw : WellFormed (n, E, K))
    (hf : BandwidthFeasible (n, E, K)) :
    ∃ (C : List Edge) (P B : List ℕ) (R : List Rec), check n K E C P B R = true ∧
      C.length = E.length ∧ (∀ c ∈ C, c.1 < 2 * E.length ∧ c.2 < 2 * E.length) ∧
      E.length + 1 = n ∧ P.length = n ∧ (∀ p ∈ P, p < n) ∧ B.length ≤ n ∧ (∀ b ∈ B, b < n) ∧
      R.length = n ∧ ∀ x ∈ R, key x < 2 * n + 4 ∧ pos x < 2 * n + 4 ∧ top x < 2 * n + 4 ∧
        depth x < 2 * n + 4 ∧ parent x < 2 * n + 4 ∧ nb₁ x < 2 * n + 4 ∧ nb₂ x < 2 * n + 4 := by
  classical
  obtain ⟨⟨hnd, hE⟩, ⟨htree, body, hbnd, hbchain, hoff⟩, hK, hKn⟩ := hw
  obtain ⟨perm, hperm, hdist⟩ := hf
  dsimp only at hnd hE hK hKn hperm hdist
  let G := Cslib.Complexity.Karp.edgeGraph n E
  have hG : Graph (n, E, K) = G := rfl
  rw [hG] at htree hbchain hoff
  have hconn : G.Connected := (SimpleGraph.isTree_iff_connected_and_card.mp htree).1
  have hEn : E.length + 1 = n := by
    have := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    rwa [TreeMinorContainment.card_edgeSet_edgeGraph hnd hE, Nat.card_eq_fintype_card,
      Fintype.card_fin] at this
  -- The body is not empty.
  obtain ⟨b₀, hb₀⟩ : ∃ b, b ∈ body := by
    by_cases h : (⟨0, by omega⟩ : Fin n) ∈ body
    · exact ⟨_, h⟩
    · obtain ⟨-, b, hb, -⟩ := hoff _ h
      exact ⟨b, hb⟩
  -- The depth of a vertex: its distance to the body.
  have hex (v : Fin n) : ∃ d, ∃ b ∈ body, G.dist v b = d := ⟨_, b₀, hb₀, rfl⟩
  let dep : Fin n → ℕ := fun v => Nat.find (hex v)
  have dep_spec (v : Fin n) : ∃ b ∈ body, G.dist v b = dep v := Nat.find_spec (hex v)
  have dep_le {v b : Fin n} (hb : b ∈ body) : dep v ≤ G.dist v b :=
    Nat.find_min' (hex v) ⟨b, hb, rfl⟩
  have dep_zero {v : Fin n} : dep v = 0 ↔ v ∈ body := by
    constructor
    · intro h
      obtain ⟨b, hb, hd⟩ := dep_spec v
      rw [h, SimpleGraph.Reachable.dist_eq_zero_iff (hconn.preconnected v b)] at hd
      rwa [hd]
    · intro h
      have := dep_le (v := v) h
      rw [SimpleGraph.dist_self] at this
      omega
  have dep_le_three (v : Fin n) : dep v ≤ 3 := by
    by_cases h : v ∈ body
    · rw [dep_zero.mpr h]
      omega
    · obtain ⟨-, b, hb, hd⟩ := hoff v h
      exact (dep_le hb).trans hd
  -- A parent one level closer to the body.
  have hpar (v : Fin n) (hv : dep v ≠ 0) : ∃ w, G.Adj v w ∧ dep w + 1 = dep v := by
    obtain ⟨b, hb, hd⟩ := dep_spec v
    obtain ⟨p, hp⟩ := (hconn.preconnected v b).exists_walk_length_eq_dist
    cases p with
    | nil =>
      simp only [SimpleGraph.Walk.length_nil] at hp
      omega
    | @cons _ w _ hadj q =>
      refine ⟨w, hadj, le_antisymm ?_ ?_⟩
      · have h₁ : dep w ≤ q.length := (dep_le hb).trans (SimpleGraph.dist_le q)
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      · obtain ⟨b', hb', hd'⟩ := dep_spec w
        have h₁ := dep_le (v := v) hb'
        have h₂ := hconn.dist_triangle (u := v) (v := w) (w := b')
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h₂
        omega
  let par : Fin n → Fin n := fun v => if h : dep v ≠ 0 then Classical.choose (hpar v h) else v
  have par_spec (v : Fin n) (hv : dep v ≠ 0) : G.Adj v (par v) ∧ dep (par v) + 1 = dep v := by
    simp only [par, hv, ne_eq, not_false_eq_true, dite_true]
    exact Classical.choose_spec (hpar v hv)
  -- Up to two neighbours of a vertex off the body.
  let nbs : Fin n → List ℕ := fun v => ((G.neighborFinset v).toList).map Fin.val
  have nbs_len (v : Fin n) (hv : v ∉ body) : (nbs v).length ≤ 2 := by
    simp only [nbs, List.length_map, Finset.length_toList,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact (hoff v hv).1
  have nbs_mem {v w : Fin n} (h : G.Adj v w) : w.1 ∈ nbs v := by
    simp only [nbs, List.mem_map, Finset.mem_toList, SimpleGraph.mem_neighborFinset]
    exact ⟨w, h, rfl⟩
  let rec_ : Fin n → Rec := fun v => (v.1, perm.idxOf v.1, perm.idxOf v.1 + K, dep v,
    (par v).1, (nbs v).getD 0 0, (nbs v).getD 1 0)
  have hmem {v : ℕ} (hv : v < n) : v ∈ perm := hperm.symm.subset (List.mem_range.mpr hv)
  have hpermlt {p : ℕ} (hp : p ∈ perm) : p < n := List.mem_range.mp (hperm.subset hp)
  have hpnd : perm.Nodup := hperm.nodup_iff.mpr List.nodup_range
  obtain ⟨C, hok, hClen, hCb⟩ := GraphColoring.Verification.complete (n := n) (K := n) (es := E)
    ⟨hnd, hE⟩ (by
      unfold GraphColoring.GraphColoringFeasible
      simpa using (GraphColoring.Graph (n, E, n)).colorable_of_fintype)
  let R : List Rec := (List.finRange n).map rec_
  have hR {v : Fin n} : rec_ v ∈ R := List.mem_map_of_mem (List.mem_finRange v)
  refine ⟨C, perm, body.map Fin.val, R, ?_, hClen, hCb, hEn, by simp [hperm.length_eq], fun p hp =>
    hpermlt hp, by simpa using (hbnd.length_le_card).trans (by simp), fun b hb => ?_, by simp [R],
    fun x hx => ?_⟩
  · rw [check_iff]
    refine ⟨hok, hK, hKn, hEn, by simp [hperm.length_eq], hpnd, fun p hp => hpermlt hp,
      hbnd.map Fin.val_injective, fun b hb => ?_, chainOk_of_chain (List.ne_nil_of_mem hb₀) hbchain,
      fun p hp => ?_,
      fun x hx => ?_, fun e he => ?_⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
      exact v.2
    · exact ⟨rec_ ⟨p, hpermlt hp⟩, hR, rfl⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
      have hvp : v.1 ∈ perm := hmem v.2
      have hlt : perm.idxOf v.1 < perm.length := List.idxOf_lt_length_of_mem hvp
      rw [recOk_iff]
      refine ⟨hlt, ?_, rfl, ?_⟩
      · change perm.getD (perm.idxOf v.1) 0 = v.1
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
      by_cases h0 : dep v = 0
      · exact Or.inl ⟨h0, List.mem_map_of_mem (dep_zero.mp h0)⟩
      · have hvb : v ∉ body := fun h => h0 (dep_zero.mpr h)
        obtain ⟨hadj, hd⟩ := par_spec v h0
        refine Or.inr ⟨h0, dep_le_three v, (adj_iff.mp hadj).2, ⟨rec_ (par v), hR, rfl, hd⟩, ?_⟩
        simp only [hairOk, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq]
        intro e he
        have hb := hE e he
        constructor
        · by_cases h1 : e.1 = v.1
          · rw [or_assoc]
            right
            have hadj' : G.Adj v ⟨e.2, hb.2.1⟩ := by
              rw [adj_iff]
              refine ⟨fun h => hb.2.2.1 (h1.trans (congrArg Fin.val h)), Or.inl ?_⟩
              have : (v.1, e.2) = e := Prod.ext h1.symm rfl
              rw [this]
              exact he
            exact mem_two (nbs_len v hvb) (nbs_mem hadj')
          · exact Or.inl (Or.inl h1)
        · by_cases h2 : e.2 = v.1
          · rw [or_assoc]
            right
            have hadj' : G.Adj v ⟨e.1, hb.1⟩ := by
              rw [adj_iff]
              refine ⟨fun h => hb.2.2.1 ((congrArg Fin.val h).symm.trans h2.symm), Or.inr ?_⟩
              have : (e.1, v.1) = e := Prod.ext rfl h2.symm
              rw [this]
              exact he
            exact mem_two (nbs_len v hvb) (nbs_mem hadj')
          · exact Or.inl (Or.inl h2)
    · have hb := hE e he
      have h := hdist e he
      simp only [edgeOk, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
      refine ⟨rec_ ⟨e.1, hb.1⟩, hR, rfl, rec_ ⟨e.2, hb.2.1⟩, hR, ⟨rfl, ?_⟩, ?_⟩ <;>
      · simp only [rec_, top, pos]
        unfold Nat.dist at h
        omega
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
    exact v.2
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    have hlt : perm.idxOf v.1 < perm.length := List.idxOf_lt_length_of_mem (hmem v.2)
    rw [hperm.length_eq, List.length_range] at hlt
    have hd := dep_le_three v
    have hn1 : 0 < n := by omega
    have h₁ : (nbs v).getD 0 0 < n ∨ (nbs v).getD 0 0 = 0 := by
      rcases Nat.lt_or_ge 0 (nbs v).length with h | h
      · left
        rw [List.getD_eq_getElem _ _ h]
        simp only [nbs, List.getElem_map]
        exact Fin.isLt _
      · right
        rw [List.getD_eq_default _ _ h]
    have h₂ : (nbs v).getD 1 0 < n ∨ (nbs v).getD 1 0 = 0 := by
      rcases Nat.lt_or_ge 1 (nbs v).length with h | h
      · left
        rw [List.getD_eq_getElem _ _ h]
        simp only [nbs, List.getElem_map]
        exact Fin.isLt _
      · right
        rw [List.getD_eq_default _ _ h]
    simp only [rec_, key, pos, top, depth, parent, nb₁, nb₂]
    refine ⟨by omega, by omega, by omega, by omega, by have := (par v).2; omega, by omega,
      by omega⟩

/-! ### Polynomial-time checks on decoded data -/

private abbrev Bits := List Bool

private def accepts (i : BandwidthInstance) (c : Cert) : Bool :=
  check i.1 i.2.2 i.2.1 c.1 c.2.1 c.2.2.1 c.2.2.2

-- Executable entry point for the certificate tests.
private def verify (q : Bits × Bits) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some c => accepts i c
  | _, _ => false

section

variable {α : Type} [BitstringEncoding α]

-- Both indexed lists and consecutive pairs are lists of pairs of naturals.
private theorem readPairs [Decodable α] {f : α → List Edge} (hf : PolyRaw f) : Reads f := by
  obtain ⟨C, hC, hc⟩ := Decodable.canon (α := α)
  obtain ⟨F, hF, h⟩ := hf
  refine ⟨_, hC.comp hF, fun e => ?_⟩
  rw [Function.comp_apply, hc _ _ e, h, bitDecode_bitEncode]

private theorem checkNodup {l : α → List ℕ} (hl : Reads l) : Checks (fun x => (l x).Nodup) := by
  have hi : Reads (fun x => (l x).zipIdx) := Decoded.Reads.comp hl (readPairs PolyRaw.zipIdx)
  have unique : Checks (fun x => ∀ u ∈ (l x).zipIdx, ∀ v ∈ (l x).zipIdx,
      u.1 = v.1 → u.2 = v.2) := by
    apply Checks.all hi
    apply Checks.all hi.lift
    exact (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).imp
      (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.snd)
  simpa only [List.nodup_iff_injective_get, Function.Injective, Fin.forall_iff, Fin.mk.injEq,
    List.get_eq_getElem, List.forall_mem_zipIdx'] using unique

private theorem checkChain {n : α → ℕ} {E : α → List Edge} {B : α → List ℕ}
    (hn : Reads n) (he : Reads E) (hb : Reads B) :
    Checks (fun x => chainOk (n x) (E x) (B x) = true) := by
  have tail : PolyRaw (fun p : List ℕ × ℕ => p.1.tail) :=
    exists_raw (polyListTail PolyRaw.fst.isPolyTime)
  have pairs : PolyRaw (fun p : List ℕ × ℕ => p.1.zip (p.1.tail ++ [p.2])) :=
    (PolyRaw.fst.pair (tail.append PolyRaw.snd.singleton)).comp PolyRaw.zip
  have len (b : List ℕ) (m : ℕ) : b.length = (b.tail ++ [m]).length ↔ ¬b.length = 0 := by
    cases b <;> simp
  simp only [chainOk, chainZip, Bool.and_eq_true, decide_eq_true_eq, len, List.all_eq_true,
    Bool.or_eq_true, linked_iff]
  apply Checks.and (Checks.lengthEq hb (Reads.const 0)).not
  apply Checks.all (Decoded.Reads.comp (hb.pair hn) (readPairs pairs))
  apply Checks.or (Checks.eq Reads.self.snd.snd hn.lift)
  exact (Checks.edge he.lift Reads.self.snd.fst Reads.self.snd.snd).or
    (Checks.edge he.lift Reads.self.snd.snd Reads.self.snd.fst)

private theorem checkRec {K : α → ℕ} {E : α → List Edge} {P B : α → List ℕ}
    {R : α → List Rec} {r : α → Rec} (hk : Reads K) (he : Reads E) (hp : Reads P)
    (hb : Reads B) (hr : Reads R) (hx : Reads r) :
    Checks (fun x => recOk (K x) (E x) (P x) (B x) (R x) (r x) = true) := by
  have d := hx.snd.snd.snd.fst
  have w := hx.snd.snd.snd.snd.fst
  have a := hx.snd.snd.snd.snd.snd.fst
  have b := hx.snd.snd.snd.snd.snd.snd
  simp only [recOk_iff]
  apply Checks.and (Decoded.Reads.ltLen hx.snd.fst hp)
  apply Checks.and (Checks.eq (Decoded.Readable.get hp hx.snd.fst 0) hx.fst)
  apply Checks.and (Checks.eq (Decoded.Readable.add hx.snd.fst hk) hx.snd.snd.fst)
  apply Checks.or ((Checks.eq d (Reads.const 0)).and (Checks.mem hx.fst hb))
  apply Checks.and (Checks.eq d (Reads.const 0)).not
  apply Checks.and (Decoded.Test.le d (Reads.const 3))
  apply Checks.and ((Checks.edge he hx.fst w).or (Checks.edge he w hx.fst))
  apply Checks.and
  · apply Checks.any hr
    exact (Checks.eq Reads.self.snd.fst w.lift).and
      (Checks.eq (Decoded.Readable.add Reads.self.snd.snd.snd.snd.fst (Reads.const 1)) d.lift)
  · simp only [hairOk, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    apply Checks.all he
    exact (((Checks.eq Reads.self.snd.fst hx.fst.lift).not.or
      (Checks.eq Reads.self.snd.snd a.lift)).or (Checks.eq Reads.self.snd.snd b.lift)).and
      (((Checks.eq Reads.self.snd.snd hx.fst.lift).not.or
        (Checks.eq Reads.self.snd.fst a.lift)).or (Checks.eq Reads.self.snd.fst b.lift))

end

private theorem checkPoly :
    Checks (fun z : BandwidthInstance × Cert => accepts z.1 z.2 = true) := by
  have z : Reads (fun z : BandwidthInstance × Cert => z) := Reads.self
  have n := z.fst.fst
  have e := z.fst.snd.fst
  have k := z.fst.snd.snd
  have p := z.snd.snd.fst
  have b := z.snd.snd.snd.fst
  have r := z.snd.snd.snd.snd
  simp only [accepts, check_iff]
  apply Checks.and (Checks.colour n e z.snd.fst)
  apply Checks.and (Checks.lt (Reads.const 0) k)
  apply Checks.and (Decoded.Test.le k n)
  apply Checks.and (Checks.eq (Decoded.Readable.add (Decoded.Readable.len e) (Reads.const 1)) n)
  apply Checks.and (Checks.lengthEq p n)
  apply Checks.and (checkNodup p)
  apply Checks.and
  · apply Checks.all p
    exact Checks.lt Reads.self.snd n.lift
  apply Checks.and (checkNodup b)
  apply Checks.and
  · apply Checks.all b
    exact Checks.lt Reads.self.snd n.lift
  apply Checks.and (checkChain n e b)
  apply Checks.and
  · apply Checks.all p
    apply Checks.any r.lift
    exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd
  apply Checks.and
  · apply Checks.all r
    exact checkRec k.lift e.lift p.lift b.lift r.lift Reads.self.snd
  · simp only [edgeOk, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    apply Checks.all e
    apply Checks.any r.lift
    apply Checks.and (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst)
    apply Checks.any r.lift.lift
    exact ((Checks.eq Reads.self.snd.fst Reads.self.fst.fst.snd.snd).and
      (Checks.lt Reads.self.snd.snd.snd.fst Reads.self.fst.snd.snd.fst).not).and
      (Checks.lt Reads.self.fst.snd.snd.snd.fst Reads.self.snd.snd.fst).not

/-! ### The certificate is short -/

private theorem short {x : Bits} {n K : ℕ} {E : List Edge} (hx : bitDecode x = some (n, E, K))
    {C : List Edge} {P B : List ℕ} {R : List Rec} (hC : C.length = E.length)
    (hC' : ∀ c ∈ C, c.1 < 2 * E.length ∧ c.2 < 2 * E.length) (hEn : E.length + 1 = n)
    (hP : P.length = n) (hP' : ∀ p ∈ P, p < n) (hB : B.length ≤ n) (hB' : ∀ b ∈ B, b < n)
    (hR : R.length = n)
    (hR' : ∀ z ∈ R, key z < 2 * n + 4 ∧ pos z < 2 * n + 4 ∧ top z < 2 * n + 4 ∧
      depth z < 2 * n + 4 ∧ parent z < 2 * n + 4 ∧ nb₁ z < 2 * n + 4 ∧ nb₂ z < 2 * n + 4) :
    (bitEncode (C, P, B, R)).length ≤ 512 * (x.length + 1) ^ 3 := by
  have hm := decoded_middle_list_length_le hx
  have sizeBound {a m : ℕ} (ha : a < m) : a.size ≤ m :=
    (size_le_self a).trans ha.le
  set M := 2 * x.length + 6 with hM
  have hnM : 2 * n + 4 ≤ M := by omega
  have eC := GraphColoring.Verification.witness_length_le C _ hC'
  have eP := list_nat_encode_length_le P M fun p hp => sizeBound ((hP' p hp).trans (by omega))
  have eB := list_nat_encode_length_le B M fun b hb => sizeBound ((hB' b hb).trans (by omega))
  have row_cost (z : Rec) (hz : z ∈ R) : (bitEncode z).length ≤ 14 * M + 6 := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hR' z hz
    have := sizeBound (h₁.trans_le hnM)
    have := sizeBound (h₂.trans_le hnM)
    have := sizeBound (h₃.trans_le hnM)
    have := sizeBound (h₄.trans_le hnM)
    have := sizeBound (h₅.trans_le hnM)
    have := sizeBound (h₆.trans_le hnM)
    have := sizeBound (h₇.trans_le hnM)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    simp only [key, pos, top, depth, parent, nb₁, nb₂] at *
    omega
  have eR := length_bitEncode_list_le row_cost
  simp only [length_bitEncode_prod]
  rw [hC] at eC
  rw [hP] at eP
  rw [hR] at eR
  have f₁ : (bitEncode C).length ≤ x.length * (12 * x.length + 3) :=
    eC.trans (Nat.mul_le_mul hm (by omega))
  have f₂ : (bitEncode P).length ≤ (x.length + 1) * (2 * M + 1) :=
    eP.trans (Nat.mul_le_mul (by omega) le_rfl)
  have f₃ : (bitEncode B).length ≤ (x.length + 1) * (2 * M + 1) :=
    eB.trans (Nat.mul_le_mul (by omega) le_rfl)
  have f₄ : (bitEncode R).length ≤ (x.length + 1) * (2 * (14 * M + 6) + 1) :=
    eR.trans (Nat.mul_le_mul (by omega) le_rfl)
  rw [hM] at f₂ f₃ f₄
  nlinarith [Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 2)]

/-- **BANDWIDTH for caterpillars with hairs of length at most 3 belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem bandwidthCaterpillarsHairLengthThree_mem_NP :
    bandwidthCaterpillarsHairLengthThreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ BandwidthFeasible i)
    (check := fun i c => accepts i c = true)
    (fun _ h => h.comp (Decodable.isSome (α := BandwidthInstance)))
    (fun _ h => h.comp (Decodable.isSome (α := Cert)))
    (Polynomial.C 512 * (Polynomial.X + 1) ^ 3) (fun x => ?_) checkPoly
    (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := BandwidthInstance) x <;>
      simp [bandwidthCaterpillarsHairLengthThreeDec, hx]
  · rintro x ⟨n, E, K⟩ hx ⟨hwf, hfeas⟩
    obtain ⟨C, P, B, R, hok, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := complete_math hwf hfeas
    exact ⟨(C, P, B, R), hok, by simpa using short hx h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉⟩

end MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree
