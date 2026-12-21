/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# BANDWIDTH for caterpillars with hairs of length at most 3 belongs to NP

This module proves `bandwidthCaterpillarsHairLengthThree_mem_NP`: BANDWIDTH for caterpillars with
hairs of length at most 3 belongs to `Cslib.Complexity.NP`. The proof is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Bandwidth (BandwidthInstance BandwidthFeasible)
open GraphColoring.Verification (ok)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open BanksWinner (nodupRaw nodupRaw_nat polyNodupRaw)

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

/-! ### The check on bit strings -/

private abbrev Bits := List Bool

-- The bit string after the first `k` frames.
private def skip (k : ℕ) (b : Bits) : Bits := afterFrame^[k] b

private def recOf (b : Bits) : Rec :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (skip 1 b)), decodeNat (firstFrame (skip 2 b)),
    decodeNat (firstFrame (skip 3 b)), decodeNat (firstFrame (skip 4 b)),
    decodeNat (firstFrame (skip 5 b)), decodeNat (skip 6 b))

-- With context `delimit u ++ v`: the edge `e` joins `u` and `v`.
private def edgeRaw (c e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c)) ||
    decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c))

private def linkedRaw (E u v : Bits) : Bool := anyF edgeRaw (delimit u ++ v) E

-- With context `delimit N ++ E`: the pair `(b, q)` of consecutive body entries.
private def stepRaw (c b q : Bits) : Bool :=
  decide (decodeNat q = decodeNat (firstFrame c)) || linkedRaw (afterFrame c) b q

private def chainRaw (N E B : Bits) : Bool :=
  all2 stepRaw (delimit N ++ E) B (afterFrame B ++ delimit N)

-- With context the record `x`: the edge `e` ends in a listed neighbour of `x`.
private def hairRaw (x e : Bits) : Bool :=
  (!decide (decodeNat (firstFrame e) = (recOf x).1) ||
      decide (decodeNat (afterFrame e) = nb₁ (recOf x)) ||
      decide (decodeNat (afterFrame e) = nb₂ (recOf x))) &&
    (!decide (decodeNat (afterFrame e) = (recOf x).1) ||
      decide (decodeNat (firstFrame e) = nb₁ (recOf x)) ||
      decide (decodeNat (firstFrame e) = nb₂ (recOf x)))

-- With context the record `x`: the record `y` is a parent record of `x`.
private def parentRaw (x y : Bits) : Bool :=
  decide (key (recOf y) = parent (recOf x)) && decide (depth (recOf y) + 1 = depth (recOf x))

-- With context `delimit K ++ (delimit E ++ (delimit P ++ (delimit B ++ R)))`.
private def recRaw (c x : Bits) : Bool :=
  frameLt (firstFrame (skip 1 x)) (firstFrame (skip 2 c)) &&
    decide (decodeNat (frameAt (firstFrame (skip 1 x)) (firstFrame (skip 2 c))) = key (recOf x)) &&
    decide (pos (recOf x) + decodeNat (firstFrame c) = top (recOf x)) &&
    ((firstFrame (skip 3 x)).isEmpty && natMemRaw (firstFrame (skip 3 c)) (firstFrame x) ||
      !(firstFrame (skip 3 x)).isEmpty && !decide (3 < depth (recOf x)) &&
        linkedRaw (firstFrame (skip 1 c)) (firstFrame x) (firstFrame (skip 4 x)) &&
        anyF parentRaw x (skip 4 c) && allF hairRaw x (firstFrame (skip 1 c)))

-- With context `delimit x ++ e`: the record `y` is a record of `e.2` within `K` of `x`.
private def nearRaw (c y : Bits) : Bool :=
  decide (key (recOf y) = decodeNat (afterFrame (afterFrame c))) &&
    !decide (top (recOf y) < pos (recOf (firstFrame c))) &&
    !decide (top (recOf (firstFrame c)) < pos (recOf y))

-- With context `delimit e ++ R`: the record `x` is a record of `e.1` with a partner.
private def sideRaw (c x : Bits) : Bool :=
  decide (key (recOf x) = decodeNat (firstFrame (firstFrame c))) &&
    anyF nearRaw (delimit x ++ firstFrame c) (afterFrame c)

private def edgeOkRaw (R e : Bits) : Bool := anyF sideRaw (delimit e ++ R) R

-- With context `N`: the number `p` is below `N`.
private def belowRaw (N p : Bits) : Bool := decide (decodeNat p < decodeNat N)

-- With context `R`: some record has key `p`.
private def coverRaw (R p : Bits) : Bool :=
  anyF (fun p x => decide (decodeNat (firstFrame x) = decodeNat p)) p R

private def checkRaw (N E K C P B R : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) C && !K.isEmpty &&
    !decide (decodeNat N < decodeNat K) && frameCountEq N (delimit [] ++ E) &&
    frameCountEq N P && nodupRaw true P && allF belowRaw N P && nodupRaw true B &&
    allF belowRaw N B && chainRaw N E B && allF coverRaw R P &&
    allF recRaw (delimit K ++ (delimit E ++ (delimit P ++ (delimit B ++ R)))) R &&
    allF edgeOkRaw R E

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := BandwidthInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    checkRaw (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (skip 1 q.2)) (firstFrame (skip 2 q.2)) (skip 3 q.2)

/-! ### Reading the bit-string check on decoded data -/

private theorem nat_eq {b : Bits} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

@[simp] private theorem skip_zero (b : Bits) : skip 0 b = b := rfl

private theorem skip_succ (k : ℕ) (b : Bits) : skip (k + 1) b = skip k (afterFrame b) := rfl

private theorem skip_delimit (k : ℕ) (u v : Bits) : skip (k + 1) (delimit u ++ v) = skip k v := by
  rw [skip_succ, afterFrame_delimit]

private theorem recOf_eq {b : Bits} {r : Rec} (h : bitDecode b = some r) : recOf b = r := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
  obtain ⟨h₇, h₈⟩ := decode_pair_fields h₆
  obtain ⟨h₉, h₁₀⟩ := decode_pair_fields h₈
  obtain ⟨h₁₁, h₁₂⟩ := decode_pair_fields h₁₀
  simp only [recOf, skip, Function.iterate_succ, Function.comp_apply, Function.iterate_zero,
    id_eq, nat_eq h₁, nat_eq h₃, nat_eq h₅, nat_eq h₇, nat_eq h₉, nat_eq h₁₁, nat_eq h₁₂]

private theorem linkedRaw_eq {E : Bits} {es : List Edge} (hE : bitDecode E = some es)
    (u v : Bits) : linkedRaw E u v = linked es (decodeNat u) (decodeNat v) :=
  anyF_decode hE fun e p he => by
    simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit,
      nat_eq (decode_pair_fields he).1, nat_eq (decode_pair_fields he).2]

-- Dropping the first entry of a list of numbers and appending `m`.
private theorem decode_shift {B N : Bits} {bs : List ℕ} {m : ℕ} (hB : bitDecode B = some bs)
    (hN : bitDecode N = some m) :
    bitDecode (α := List ℕ) (afterFrame B ++ delimit N) = some (bs.tail ++ [m]) := by
  change (undelimitBlocks B).bind (List.mapM bitDecode) = _ at hB
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  obtain ⟨cs, hcs, hm⟩ := Option.bind_eq_some_iff.mp hB
  rw [blocks_decode_sound hcs]
  cases cs with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    rw [show afterFrame ((([] : List Bits).map delimit).flatten) ++ delimit N =
      (([N] : List Bits).map delimit).flatten by simp, undelimitBlocks_flatten_delimit]
    simp [hN]
  | cons c cs =>
    rw [List.mapM_cons] at hm
    obtain ⟨b, hb, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨bs', hbs', hm⟩ := Option.bind_eq_some_iff.mp hm
    simp only [Option.pure_def, Option.some.injEq] at hm
    subst hm
    rw [show afterFrame (((c :: cs).map delimit).flatten) ++ delimit N =
      ((cs ++ [N]).map delimit).flatten by simp [afterFrame_delimit],
      undelimitBlocks_flatten_delimit]
    simp [List.mapM_append, hbs', hN]

private theorem chainRaw_eq {N E B : Bits} {n : ℕ} {es : List Edge} {bs : List ℕ}
    (hN : bitDecode N = some n) (hE : bitDecode E = some es) (hB : bitDecode B = some bs) :
    chainRaw N E B = chainOk n es bs := by
  rw [chainRaw, all2_decode hB (decode_shift hB hN) (Q := fun a q => decide (q = n) ||
    linked es a q)]
  · rfl
  · intro x y a b hx hy
    simp only [stepRaw, firstFrame_delimit, afterFrame_delimit, linkedRaw_eq hE, nat_eq hx,
      nat_eq hy, nat_eq hN]

private theorem hairRaw_eq {E x : Bits} {es : List Edge} {r : Rec} (hE : bitDecode E = some es)
    (hx : bitDecode x = some r) : allF hairRaw x E = hairOk es r := by
  refine allF_decode hE fun e p he => ?_
  simp only [hairRaw, recOf_eq hx, nat_eq (decode_pair_fields he).1,
    nat_eq (decode_pair_fields he).2]
  rfl

private theorem frame_eq {P j : Bits} {ps : List ℕ} (hP : bitDecode P = some ps) (k : ℕ) :
    (frameLt j P && decide (decodeNat (frameAt j P) = k)) =
      (decide (decodeNat j < ps.length) && decide (ps.getD (decodeNat j) 0 = k)) := by
  rw [frameLt_decode hP]
  by_cases h : decodeNat j < ps.length
  · rw [nat_eq (frameAt_decode hP h), List.getD_eq_getElem _ _ h]
  · simp [h]

private theorem recRaw_eq {K E P B R x : Bits} {k : ℕ} {es : List Edge} {ps bs : List ℕ}
    {rs : List Rec} {r : Rec} (hK : bitDecode K = some k) (hE : bitDecode E = some es)
    (hP : bitDecode P = some ps) (hB : bitDecode B = some bs) (hR : bitDecode R = some rs)
    (hx : bitDecode x = some r) :
    recRaw (delimit K ++ (delimit E ++ (delimit P ++ (delimit B ++ R)))) x =
      recOk k es ps bs rs r := by
  have hr := recOf_eq hx
  have hpos : decodeNat (firstFrame (skip 1 x)) = pos r := by rw [← hr]; rfl
  have hkey : decodeNat (firstFrame x) = key r := by rw [← hr]; rfl
  have hpar : decodeNat (firstFrame (skip 4 x)) = parent r := by rw [← hr]; rfl
  have hdep : (firstFrame (skip 3 x)).isEmpty = decide (depth r = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← decodeNat_eq_zero_iff, ← hr]
    rfl
  have hany : anyF parentRaw x R =
      rs.any fun y => decide (key y = parent r) && decide (depth y + 1 = depth r) :=
    anyF_decode hR fun y a hy => by simp only [parentRaw, recOf_eq hy, hr]
  simp only [recRaw, skip_delimit, skip_zero, firstFrame_delimit, Bool.and_assoc]
  rw [← Bool.and_assoc, frame_eq hP, hpos, hdep, natMemRaw_eq hB, hkey, hany, hairRaw_eq hE hx,
    linkedRaw_eq hE, hkey, hpar, nat_eq hK, hr]
  have h3 : (!decide (3 < depth r)) = decide (depth r ≤ 3) := by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
  simp only [recOk, Bool.and_assoc, List.contains, h3]

private theorem edgeOkRaw_eq {R e : Bits} {rs : List Rec} {p : Edge} (hR : bitDecode R = some rs)
    (he : bitDecode e = some p) : edgeOkRaw R e = edgeOk rs p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  refine anyF_decode hR fun x a hx => ?_
  simp only [sideRaw, firstFrame_delimit, afterFrame_delimit, recOf_eq hx, nat_eq h₁]
  congr 1
  refine anyF_decode hR fun y b hy => ?_
  simp only [nearRaw, firstFrame_delimit, afterFrame_delimit, recOf_eq hx, recOf_eq hy,
    nat_eq h₂, Bool.and_assoc]

-- Prepending an empty frame adds one frame.
private theorem frameCountEq_pad {E : Bits} {es : List Edge} (hE : bitDecode E = some es)
    (N : Bits) : frameCountEq N (delimit [] ++ E) = decide (es.length + 1 = decodeNat N) := by
  change (undelimitBlocks E).bind (List.mapM bitDecode) = _ at hE
  obtain ⟨cs, hcs, hm⟩ := Option.bind_eq_some_iff.mp hE
  have hlen : cs.length = es.length := by
    clear hcs hE
    induction cs generalizing es with
    | nil => simp at hm; simp [hm]
    | cons c cs ih =>
      rw [List.mapM_cons] at hm
      obtain ⟨y, -, hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨ys, hys, hm⟩ := Option.bind_eq_some_iff.mp hm
      simp only [Option.pure_def, Option.some.injEq] at hm
      subst hm
      simp [ih hys]
  rw [blocks_decode_sound hcs, show delimit [] ++ (cs.map delimit).flatten =
    ((([] : Bits) :: cs).map delimit).flatten from rfl]
  simp only [frameCountEq, undelimitBlocks_flatten_delimit, List.length_cons, hlen]

private theorem verify_eq {x w : Bits} {n K : ℕ} {E C : List Edge} {P B : List ℕ}
    {R : List Rec} (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (C, P, B, R)) :
    verify (x, w) = check n K E C P B R := by
  obtain ⟨hn₀, hek⟩ := decode_pair_fields hx
  obtain ⟨he₀, hk₀⟩ := decode_pair_fields hek
  obtain ⟨hc₀, hpbr⟩ := decode_pair_fields hw
  obtain ⟨hp₀, hbr⟩ := decode_pair_fields hpbr
  obtain ⟨hb₀, hr₀⟩ := decode_pair_fields hbr
  have hcol : bitDecode (α := GraphColoring.GraphColoringInstance) (delimit (firstFrame x) ++
      (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) = some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      hn₀, he₀, Option.bind_some, Option.map_some]
  have hz : (afterFrame (afterFrame x)).isEmpty = decide (K = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← nat_eq hk₀, decodeNat_eq_zero_iff]
  have hp₁ : bitDecode (firstFrame (skip 1 w)) = some P := hp₀
  have hb₁ : bitDecode (firstFrame (skip 2 w)) = some B := hb₀
  have hr₁ : bitDecode (skip 3 w) = some R := hr₀
  have hbelow {L : Bits} {ls : List ℕ} (hL : bitDecode L = some ls) :
      allF belowRaw (firstFrame x) L = ls.all fun p => decide (p < n) :=
    allF_decode hL fun _ _ h => by simp only [belowRaw, nat_eq h, nat_eq hn₀]
  have hcover : allF coverRaw (skip 3 w) (firstFrame (skip 1 w)) =
      P.all fun p => R.any fun x => decide (key x = p) :=
    allF_decode hp₁ fun p a hp => anyF_decode hr₁ fun y b hy => by
      simp only [nat_eq hp, nat_eq (decode_pair_fields hy).1]
      rfl
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, check,
    GraphColoring.Verification.gcCheck, hcol, hc₀, hz, nat_eq hn₀, nat_eq hk₀,
    frameCountEq_pad he₀, frameCountEq_decode hp₁, nodupRaw_nat hp₁, nodupRaw_nat hb₁,
    hbelow hp₁, hbelow hb₁, chainRaw_eq hn₀ he₀ hb₁, hcover]
  rw [allF_decode hr₁ fun _ _ h => recRaw_eq hk₀ he₀ hp₁ hb₁ hr₁ h,
    allF_decode he₀ fun _ _ h => edgeOkRaw_eq hr₁ h]

/-! ### Polynomial time -/

private theorem polySkip (k : ℕ) {b : Bits → Bits} (hb : IsPolyTime b) :
    IsPolyTime fun s => skip k (b s) := by
  induction k generalizing b with
  | zero => exact hb
  | succ k ih => exact ih (hb.comp polyAfterFrame)

-- The seven fields of a record given by a polynomial-time map.
private theorem polyFields {x : Bits → Bits} (hx : IsPolyTime x) :
    (∀ k, IsPolyTime fun s => firstFrame (skip k (x s))) ∧ IsPolyTime fun s => skip 6 (x s) :=
  ⟨fun k => (polySkip k hx).comp polyFirstFrame, polySkip 6 hx⟩

private theorem polyEdgeRaw : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) := by
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyNatEq (p₂.comp p₁) (p₁.comp p₁)) (polyNatEq (p₂.comp p₂) (p₁.comp p₂)))
    (combine Bool.and (polyNatEq (p₂.comp p₁) (p₁.comp p₂)) (polyNatEq (p₂.comp p₂) (p₁.comp p₁)))

private theorem polyLinkedRaw {E u v : Bits → Bits} (hE : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => linkedRaw (E s) (u s) (v s) :=
  polyAnyF polyEdgeRaw (polyPack hu hv) hE

private theorem polyChainRaw {N E B : Bits → Bits} (hN : IsPolyTime N) (hE : IsPolyTime E)
    (hB : IsPolyTime B) : IsPolyTime fun s => chainRaw (N s) (E s) (B s) := by
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame
  have hstep : IsPolyTime fun s => stepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (p₂.comp p₂) (p₁.comp p₁))
      (polyLinkedRaw (p₁.comp p₂) (p₂.comp p₁) (p₂.comp p₂))
  exact polyAll2 hstep (polyPack hN hE) hB
    (StreamScan.polyAppend (hB.comp p₂) (hN.comp StreamScan.polyDelimit))

private theorem polyHairRaw : IsPolyTime fun s => hairRaw (firstFrame s) (afterFrame s) := by
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame
  obtain ⟨hf, h6⟩ := polyFields p₁
  have e₁ := p₂.comp p₁
  have e₂ := p₂.comp p₂
  exact combine Bool.and
    (combine Bool.or (combine Bool.or (polyNotB (polyNatEq e₁ (hf 0))) (polyNatEq e₂ (hf 5)))
      (polyNatEq e₂ h6))
    (combine Bool.or (combine Bool.or (polyNotB (polyNatEq e₂ (hf 0))) (polyNatEq e₁ (hf 5)))
      (polyNatEq e₁ h6))

private theorem polyParentRaw : IsPolyTime fun s => parentRaw (firstFrame s) (afterFrame s) := by
  obtain ⟨hx, -⟩ := polyFields polyFirstFrame
  obtain ⟨hy, -⟩ := polyFields polyAfterFrame
  exact combine Bool.and (polyNatEq (hy 0) (hx 4))
    (MaximumWeightConnectedSubgraph.polyNatAdd (hy 3) (polyConst [true]) (hx 3))

private theorem polyRecRaw : IsPolyTime fun s => recRaw (firstFrame s) (afterFrame s) := by
  obtain ⟨hc, -⟩ := polyFields polyFirstFrame
  obtain ⟨hx, -⟩ := polyFields polyAfterFrame
  have hR := polySkip 4 polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameLt (hx 1) (hc 2)) (polyNatEq (polyFrameAt (hx 1) (hc 2)) (hx 0)))
    (MaximumWeightConnectedSubgraph.polyNatAdd (hx 1) (hc 0) (hx 2)))
    (combine Bool.or (combine Bool.and ((hx 3).comp polyIsEmpty) (polyNatMemRaw (hc 3) (hx 0)))
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
        (polyNotB ((hx 3).comp polyIsEmpty)) (polyNotB (polyNatLt (polyConst [true, true]) (hx 3))))
        (polyLinkedRaw (hc 1) (hx 0) (hx 4))) (polyAnyF polyParentRaw polyAfterFrame hR))
        (polyAllF polyHairRaw polyAfterFrame (hc 1))))

private theorem polyEdgeOkRaw : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) := by
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame
  -- In `nearRaw` the context is `delimit x ++ e` and the element is `y`.
  obtain ⟨hcx, -⟩ := polyFields (p₁.comp p₁)
  obtain ⟨hy, -⟩ := polyFields p₂
  have hnear : IsPolyTime fun s => nearRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (hy 0) ((p₁.comp p₂).comp p₂))
      (polyNotB (polyNatLt (hy 2) (hcx 1)))) (polyNotB (polyNatLt (hcx 2) (hy 1)))
  obtain ⟨hx, -⟩ := polyFields p₂
  have hside : IsPolyTime fun s => sideRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hx 0) ((p₁.comp p₁).comp p₁))
      (polyAnyF hnear (polyPack p₂ (p₁.comp p₁)) (p₁.comp p₂))
  exact polyAnyF hside (polyPack p₂ p₁) p₁

private theorem polyCheckRaw {N E K C P B R : Bits → Bits} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hC : IsPolyTime C) (hP : IsPolyTime P)
    (hB : IsPolyTime B) (hR : IsPolyTime R) :
    IsPolyTime fun s => checkRaw (N s) (E s) (K s) (C s) (P s) (B s) (R s) := by
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame
  have hcol := (StreamScan.polyPair (polyPack hN (polyPack hE hN)) hC).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hbelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) := polyNatLt p₂ p₁
  have hcover : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (P := fun p x => decide (decodeNat (firstFrame x) = decodeNat p))
      (polyNatEq (p₂.comp p₁) p₁) p₂ p₁
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hcol (polyNotB (hK.comp polyIsEmpty)))
    (polyNotB (polyNatLt hN hK))) (polyFrameCountEq hN (polyPack (polyConst []) hE)))
    (polyFrameCountEq hN hP)) (polyNodupRaw true hP)) (polyAllF hbelow hN hP))
    (polyNodupRaw true hB)) (polyAllF hbelow hN hB)) (polyChainRaw hN hE hB))
    (polyAllF hcover hR hP))
    (polyAllF polyRecRaw (polyPack hK (polyPack hE (polyPack hP (polyPack hB hR)))) hR))
    (polyAllF polyEdgeOkRaw hR hE)

private theorem polyVerify : IsPolyTime verify := by
  have dn := polyDecodable_nat
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  have dInst : PolyDecodable BandwidthInstance := polyDecodable_prod dn (polyDecodable_prod de dn)
  have dRec : PolyDecodable Rec := polyDecodable_prod dn (polyDecodable_prod dn
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_prod dn dn)))))
  have dCert : PolyDecodable Cert := polyDecodable_prod de (polyDecodable_prod
    (polyDecodable_list dn) (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dRec)))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame
  have hcheck := polyCheckRaw (hx.comp p₁) ((hx.comp p₂).comp p₁) ((hx.comp p₂).comp p₂)
    (hw.comp p₁) ((polySkip 1 hw).comp p₁) ((polySkip 2 hw).comp p₁) (polySkip 3 hw)
  refine polyFromRaw (combine Bool.and (combine Bool.and (dInst _ hx) (dCert _ hw)) hcheck)
    fun ⟨u, v⟩ => ?_
  have hpair : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [Function.comp_apply, hpair, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]
  rfl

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
    Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
  set M := 2 * x.length + 6 with hM
  have hnM : 2 * n + 4 ≤ M := by omega
  have eC := GraphColoring.Verification.witness_length_le C _ hC'
  have eP := list_nat_encode_length_le P M fun p hp => sizeBound ((hP' p hp).trans (by omega))
  have eB := list_nat_encode_length_le B M fun b hb => sizeBound ((hB' b hb).trans (by omega))
  -- A record costs at most `2 (14 M + 6) + 1` bits.
  have row_cost (z : Rec) (hz : z ∈ R) : (delimit (bitEncode z)).length ≤ 2 * (14 * M + 6) + 1 := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hR' z hz
    have := sizeBound (h₁.trans_le hnM)
    have := sizeBound (h₂.trans_le hnM)
    have := sizeBound (h₃.trans_le hnM)
    have := sizeBound (h₄.trans_le hnM)
    have := sizeBound (h₅.trans_le hnM)
    have := sizeBound (h₆.trans_le hnM)
    have := sizeBound (h₇.trans_le hnM)
    change (delimit (delimit (bitEncode z.1) ++ (delimit (bitEncode z.2.1) ++
      (delimit (bitEncode z.2.2.1) ++ (delimit (bitEncode z.2.2.2.1) ++
        (delimit (bitEncode z.2.2.2.2.1) ++ (delimit (bitEncode z.2.2.2.2.2.1) ++
          bitEncode z.2.2.2.2.2.2))))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    simp only [key, pos, top, depth, parent, nb₁, nb₂] at *
    omega
  have eR : (bitEncode R).length ≤ R.length * (2 * (14 * M + 6) + 1) := by
    change ((R.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten, List.map_map, List.map_map]
    refine (List.sum_le_length_nsmul _ (2 * (14 * M + 6) + 1) fun c hc => ?_).trans (by simp)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    exact row_cost z hz
  change (delimit (bitEncode C) ++ (delimit (bitEncode P) ++ (delimit (bitEncode B) ++
    bitEncode R))).length ≤ _
  simp only [List.length_append, length_delimit]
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
  refine ⟨Polynomial.C 512 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  change (match bitDecode (α := BandwidthInstance) x with
    | some i => decide (WellFormed i ∧ BandwidthFeasible i)
    | none => false) = true ↔ _
  match hx : bitDecode (α := BandwidthInstance) x with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w _ hw
    simp [verify, hx] at hw
  | some (n, E, K) =>
    simp only [decide_eq_true_eq]
    refine ⟨fun ⟨hwf, hfeas⟩ => ?_, fun ⟨w, _, hw⟩ => ?_⟩
    · obtain ⟨C, P, B, R, hok, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := complete_math hwf hfeas
      have hcert := bitDecode_bitEncode (C, P, B, R)
      exact ⟨_, by simpa using short hx h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉,
        (verify_eq hx hcert).trans hok⟩
    · match hc : bitDecode (α := Cert) w with
      | none => simp [verify, hc] at hw
      | some (C, P, B, R) => exact sound ((verify_eq hx hc).symm.trans hw)

end MetaMathlibExt.Complexity.NPComplete.BandwidthCaterpillarsHairLengthThree
