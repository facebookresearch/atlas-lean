/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzleDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to EDGE-MATCHING PUZZLE

Use one row. Each vertex-color pair controls a sequence of tiles, with two possible
horizontal pairs per tile. At each private color between successive choices, a forced
tile to the hub makes parity enforce agreement. A loop at a demand color can be placed
only if the row visits that color. Vertex demands require at least one selected color,
and edge demands require that at least one endpoint omit each color. Conversely, duplicate
each visit so that a proper coloring gives explicit round trips from the hub.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open BitstringEncoding ComplexityTheory

private abbrev Tile := ℕ × ℕ × ℕ × ℕ
private abbrev Move := Tile × Fin 4
private def left (m : Move) := (rotate^[m.2.val] m.1).2.2.2
private def right (m : Move) := (rotate^[m.2.val] m.1).2.1

private def Walk (a : ℕ) : List Move → ℕ → Prop
  | [], b => a = b
  | m :: ms, b => a = left m ∧ Walk (right m) ms b

private theorem walk_ofFn {n : ℕ} (f : Fin n → Move)
    (h : ∀ i j, j.val = i.val + 1 → right (f i) = left (f j)) :
    ∃ a b, Walk a (List.ofFn f) b := by
  induction n with
  | zero => exact ⟨0, 0, by simp [Walk]⟩
  | succ n ih =>
    rw [List.ofFn_succ]
    cases n with
    | zero => exact ⟨_, right (f 0), rfl, by simp [Walk]⟩
    | succ n =>
      obtain ⟨a, b, hb⟩ := ih (fun i => f i.succ) (fun i j hij =>
        h _ _ (congrArg Nat.succ hij))
      refine ⟨_, b, rfl, ?_⟩
      rw [List.ofFn_succ, Walk] at hb ⊢
      exact ⟨h 0 (Fin.succ 0) rfl, hb.2⟩

private theorem Walk.adjacent {ms : List Move} {a b : ℕ} (h : Walk a ms b)
    (i j : Fin ms.length) (hij : j.val = i.val + 1) :
    right (ms.get i) = left (ms.get j) := by
  induction ms generalizing a with
  | nil => exact Fin.elim0 i
  | cons m ms ih =>
    rw [Walk] at h
    rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨j, hj⟩ <;> dsimp at hij <;> subst j
    · cases ms with
      | nil => simp at hj
      | cons m' ms => exact h.2.1
    · exact ih h.2 ⟨i, by simpa using hi⟩ ⟨i + 1, by simpa using hj⟩ rfl

-- Lifting a permutation through a map keeps the indices of identical tiles distinct.
private theorem lift_perm {α β : Type} (f : α → β) {ts : List β} {ms : List α}
    (h : ts.Perm (ms.map f)) : ∃ ns : List α, ts = ns.map f ∧ ns.Perm ms := by
  exact (congrFun (congrFun (List.eq_map_comp_perm f) ts) ms).mpr h

private theorem of_walk {ts : List Tile} {ms : List Move} {a b : ℕ}
    (hp : (ms.map Prod.fst).Perm ts) (hw : Walk a ms b) :
    EdgeMatchingPuzzleFeasible (ts, 1, ts.length) := by
  obtain ⟨is, hi, hperm⟩ := lift_perm ts.get (ms := List.finRange ts.length)
    (ts := ms.map Prod.fst) (by simpa using hp)
  have hl : is.length = ts.length := by simpa using hperm.length_eq
  have hm : ms.length = ts.length := by simpa using hp.length_eq
  let idx (x : Fin ts.length) := is.get (x.cast hl.symm)
  have hinj : Function.Injective idx := by
    intro i j h
    have he := (hperm.nodup_iff.mpr (List.nodup_finRange _)).injective_get h
    exact Fin.ext (congrArg (@Fin.val is.length) he)
  have heq (i : Fin ts.length) : ts.get (idx i) = (ms.get (i.cast hm.symm)).1 := by
    have h := congrArg (fun l => l[i.val]?) hi
    simpa [idx, List.getElem?_eq_getElem (show i.val < is.length by omega),
      List.getElem?_eq_getElem (show i.val < ms.length by omega)] using h.symm
  refine ⟨fun p => idx p.2, (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩,
    fun p => (ms.get (p.2.cast hm.symm)).2, ?_, ?_⟩
  · exact fun _ _ h => Prod.ext (Subsingleton.elim _ _) (hinj h)
  · simp
  · intro y i j hij
    change (rotate^[_] (ts.get (idx i))).2.1 = (rotate^[_] (ts.get (idx j))).2.2.2
    rw [heq, heq]
    exact hw.adjacent (i.cast hm.symm) (j.cast hm.symm) hij
  · intro y y' x h
    rw [Subsingleton.elim y' y] at h
    omega

private theorem to_walk {ts : List Tile} (h : EdgeMatchingPuzzleFeasible (ts, 1, ts.length)) :
    ∃ a b ms, (ms.map Prod.fst).Perm ts ∧ Walk a ms b := by
  obtain ⟨p, hp, r, hh, _⟩ := h
  let e : Equiv.Perm (Fin ts.length) :=
    (Equiv.uniqueProd _ (Fin 1)).symm.trans (Equiv.ofBijective p hp)
  let f (i : Fin ts.length) : Move := (ts.get (e i), r (0, i))
  obtain ⟨a, b, hw⟩ := walk_ofFn f (fun i j h => hh 0 i j h)
  refine ⟨a, b, _, ?_, hw⟩
  rw [List.map_ofFn]
  exact (e.ofFn_comp_perm ts.get).trans (by rw [List.ofFn_get])

private def fork (a b c d : ℕ) : Tile := (c, b, d, a)
private def wire (a b : ℕ) := fork a b a b

-- Count crossings of a singleton cut, ignoring loops.
private def cross (x a b : ℕ) := if a = x ↔ b = x then 0 else 1
private def hits (x : ℕ) (ms : List Move) := (ms.map fun m => cross x (left m) (right m)).sum

private theorem hits_append (x : ℕ) (ms ns : List Move) :
    hits x (ms ++ ns) = hits x ms + hits x ns := by simp [hits]

private theorem hits_cons (x : ℕ) (m : Move) (ms : List Move) :
    hits x (m :: ms) = cross x (left m) (right m) + hits x ms := by simp [hits]

private theorem cross_fork (x a b c d : ℕ) (r : Fin 4) :
    cross x (left (fork a b c d, r)) (right (fork a b c d, r)) =
      if r.val % 2 = 0 then cross x a b else cross x c d := by
  have symm (u v : ℕ) : cross x u v = cross x v u := by simp only [cross, iff_comm]
  fin_cases r <;> first | rfl | exact symm _ _

private theorem cross_wire (x a b : ℕ) (r : Fin 4) :
    cross x (left (wire a b, r)) (right (wire a b, r)) = cross x a b := by
  simp [wire, cross_fork]

private theorem Walk.parity {ms : List Move} {a b : ℕ} (h : Walk a ms b) (x : ℕ) :
    hits x ms % 2 = cross x a b := by
  induction ms generalizing a with
  | nil => rw [Walk] at h; simp [h, cross, hits]
  | cons m ms ih =>
    rw [Walk] at h
    rw [hits_cons, h.1]
    have ht := ih h.2
    by_cases hl : left m = x <;> by_cases hr : right m = x <;> by_cases hb : b = x <;>
      simp [cross, hl, hr, hb] at ht ⊢ <;> omega

private theorem Walk.no_visit {ms : List Move} {a b x : ℕ} (h : Walk a ms b)
    (ha : a ≠ x) (hz : hits x ms = 0) : ∀ m ∈ ms, left m ≠ x := by
  induction ms generalizing a with
  | nil => simp
  | cons m ms ih =>
    rw [Walk] at h
    rw [hits_cons, Nat.add_eq_zero_iff] at hz
    have hl : left m ≠ x := h.1 ▸ ha
    have hr : right m ≠ x := by simpa [cross, hl] using hz.1
    exact List.forall_mem_cons.mpr ⟨hl, ih h.2 hr hz.2⟩

/-! ### A sequence of linked choices -/

private abbrev Pair := ℕ × ℕ
private def port (q : Pair) (i : ℕ) := 3 * Nat.pair (Nat.pair q.1 q.2) i + 4
private def Demand (x : ℕ) := x % 3 = 0 ∧ x ≠ 0
private def Clean (ss : List Pair) := ∀ s ∈ ss, s.1 % 3 = 0 ∧ s.2 % 3 = 0
private def pick (b : Bool) (s : Pair) := if b then s.1 else s.2
private def twice (ss : List Pair) := ss.flatMap fun s => [s, s]

private theorem port_eq {q r : Pair} {i j : ℕ} : port q i = port r j ↔ q = r ∧ i = j := by
  simp [port, Nat.pair_eq_pair, Prod.ext_iff]

private theorem port_mod (q : Pair) (i : ℕ) : port q i % 3 ≠ 0 := by unfold port; omega

private theorem not_port {x : ℕ} (h : x % 3 = 0) (q : Pair) (i : ℕ) : port q i ≠ x := by
  intro he
  exact port_mod q i (he.symm ▸ h)

private def link (q : Pair) (s : Pair) (i : ℕ) :=
  [fork (port q i) s.1 (port q (i + 1)) s.2, wire (port q (i + 1)) 0]

private def chain (q : Pair) (i : ℕ) (ss : List Pair) :=
  (ss.zipIdx i).flatMap (fun t => link q t.1 t.2) ++ [fork (port q (i + ss.length)) 0 0 0]

private theorem chain_cons (q : Pair) (i : ℕ) (s : Pair) (ss : List Pair) :
    chain q i (s :: ss) = fork (port q i) s.1 (port q (i + 1)) s.2 ::
      wire (port q (i + 1)) 0 :: chain q (i + 1) ss := by
  simp [chain, link, List.zipIdx_cons, ← Nat.add_assoc, Nat.add_right_comm i 1]

private def block (q : Pair) (ss : List Pair) :=
  fork 0 0 (port q 0) 0 :: wire (port q 0) 0 :: chain q 0 (twice ss)

private theorem split_move {t : Tile} {ts : List Tile} {ms : List Move}
    (h : ms.map Prod.fst = t :: ts) :
    ∃ (r : Fin 4) (ns : List Move), ms = (t, r) :: ns ∧ ns.map Prod.fst = ts := by
  obtain ⟨⟨u, r⟩, ns, rfl, hu, hn⟩ := List.map_eq_cons_iff.mp h
  exact ⟨r, ns, by rw [← hu], hn⟩

private theorem chain_miss (q : Pair) (i : ℕ) (ss : List Pair) (hc : Clean ss)
    (ms : List Move) (hm : ms.map Prod.fst = chain q i ss)
    (x : ℕ) (hx : x % 3 ≠ 0) (hp : ∀ j ≥ i, port q j ≠ x) : hits x ms = 0 := by
  have hz : 0 ≠ x := by omega
  induction ss generalizing i ms with
  | nil =>
    obtain ⟨r, ns, rfl, hn⟩ := split_move hm
    simp only [List.map_eq_nil_iff] at hn
    rw [hn, hits_cons, cross_fork]
    simp [cross, hp i le_rfl, hz, hits]
  | cons s ss ih =>
    rw [chain_cons] at hm
    obtain ⟨r, ns, rfl, hn⟩ := split_move hm
    obtain ⟨t, ms, rfl, ht⟩ := split_move hn
    obtain ⟨⟨ha, hb⟩, hc'⟩ := List.forall_mem_cons.mp hc
    rw [hits_cons, hits_cons, cross_fork, cross_wire,
      ih (i + 1) hc' ms ht (fun j hj => hp j (by omega))]
    simp [cross, hp i le_rfl, hp (i + 1) (by omega), hz,
      show s.1 ≠ x by omega, show s.2 ≠ x by omega]

-- The leading port is crossed once precisely in the first mode. Parity at the
-- next port then forces the same mode in the suffix.
private theorem chain_sound (q : Pair) (i : ℕ) (ss : List Pair) (hc : Clean ss)
    (ms : List Move) (hm : ms.map Prod.fst = chain q i ss)
    (hp : ∀ j > i, hits (port q j) ms % 2 = 0) :
    ∃ b : Bool, hits (port q i) ms = (if b then 1 else 0) ∧
      ∀ x, Demand x → 0 < hits x ms → ∃ s ∈ ss, pick b s = x := by
  have hz (j : ℕ) : 0 ≠ port q j := (not_port (x := 0) rfl q j).symm
  induction ss generalizing i ms with
  | nil =>
    obtain ⟨r, ns, rfl, hn⟩ := split_move hm
    have hnil : ns = [] := List.map_eq_nil_iff.mp hn
    subst ns
    refine ⟨decide (r.val % 2 = 0), ?_, ?_⟩
    · rw [hits_cons, cross_fork]
      simp [cross, hz, hits]
    · intro x hx
      rw [hits_cons, cross_fork]
      simp [cross, not_port hx.1, Ne.symm hx.2, hits]
  | cons s ss ih =>
    rw [chain_cons] at hm
    obtain ⟨r, ns, rfl, hn⟩ := split_move hm
    obtain ⟨t, ms, rfl, ht⟩ := split_move hn
    obtain ⟨⟨ha, hb⟩, hc'⟩ := List.forall_mem_cons.mp hc
    have h₁ (j : ℕ) : s.1 ≠ port q j := (not_port ha q j).symm
    have h₂ (j : ℕ) : s.2 ≠ port q j := (not_port hb q j).symm
    simp only [hits_cons, cross_fork, cross_wire] at hp
    simp only [cross, hz, h₁, h₂, port_eq, true_and, iff_false] at hp
    obtain ⟨b, hb', hcover⟩ := ih (i + 1) hc' ms ht (by
      intro j hj
      simpa [show i ≠ j by omega, show i + 1 ≠ j by omega] using hp j (by omega))
    have he : (r.val % 2 = 0) ↔ b = true := by
      have h := hp (i + 1) (by omega)
      rw [hb'] at h
      cases b <;> by_cases hr : r.val % 2 = 0 <;> simp [hr] at h ⊢
    refine ⟨b, ?_, ?_⟩
    · have hmiss := chain_miss q (i + 1) ss hc' ms ht _ (port_mod q i)
        (fun j hj => by simp [port_eq, show j ≠ i by omega])
      rw [hits_cons, hits_cons, cross_fork, cross_wire, hmiss]
      simp [cross, port_eq, h₁, h₂, hz, he]
    · intro x hx h
      by_cases ht' : 0 < hits x ms
      · obtain ⟨u, hu, hu'⟩ := hcover x hx ht'
        exact ⟨u, List.mem_cons_of_mem _ hu, hu'⟩
      refine ⟨s, List.mem_cons_self, ?_⟩
      rw [hits_cons, hits_cons, cross_fork, cross_wire] at h
      have hm0 : hits x ms = 0 := by omega
      cases b <;> simp [cross, not_port hx.1, Ne.symm hx.2, hm0, he, pick] at h ⊢ <;>
        split_ifs at h <;> simp_all

private theorem mem_twice {s : Pair} {ss : List Pair} : s ∈ twice ss ↔ s ∈ ss := by
  simp [twice]

private def blocks (slots : Pair → List Pair) (vs : List Pair) :=
  vs.flatMap fun q => block q (slots q)

private def Covers (slots : Pair → List Pair) (vs : List Pair) (f : Pair → Bool) (x : ℕ) :=
  ∃ q ∈ vs, ∃ s ∈ slots q, pick (f q) s = x

private def tiles (slots : Pair → List Pair) (vs : List Pair) (ds : List ℕ) :=
  wire 1 0 :: wire 0 2 :: (ds.map (fun x => wire x x) ++ blocks slots vs)

private def board (ts : List Tile) : EdgeMatchingPuzzleInstance := (ts, 1, ts.length)

section Soundness

variable {slots : Pair → List Pair} {vs : List Pair} {ms : List Move}

private theorem block_tail {q : Pair} {ss : List Pair}
    (h : ms.map Prod.fst = block q ss) :
    ∃ ns : List Move, ns.map Prod.fst = chain q 0 (twice ss) ∧
      ∀ x, x ≠ 0 → port q 0 ≠ x → hits x ms = hits x ns := by
  obtain ⟨r, ms, rfl, hm⟩ := split_move h
  obtain ⟨t, ns, rfl, hn⟩ := split_move hm
  refine ⟨ns, hn, fun x hx hp => ?_⟩
  rw [hits_cons, hits_cons, cross_fork, cross_wire]
  simp [cross, Ne.symm hx, hp]

private theorem blocks_miss (hc : ∀ q, Clean (slots q)) (hm : ms.map Prod.fst = blocks slots vs)
    (x : ℕ) (hx : x % 3 ≠ 0) (hf : ∀ q ∈ vs, ∀ j, port q j ≠ x) : hits x ms = 0 := by
  induction vs generalizing ms with
  | nil => simp [blocks] at hm; simp [hm, hits]
  | cons q vs ih =>
    rw [blocks, List.flatMap_cons] at hm
    obtain ⟨us, ws, rfl, hu, hw⟩ := List.map_eq_append_iff.mp hm
    obtain ⟨ns, hn, h⟩ := block_tail hu
    obtain ⟨h₁, h₂⟩ := List.forall_mem_cons.mp hf
    rw [hits_append, h _ (by omega) (h₁ 0), ih hw h₂, Nat.add_zero]
    exact chain_miss q 0 _ (fun s hs => hc q s (mem_twice.mp hs)) ns hn x hx (fun j _ => h₁ j)

private theorem blocks_sound (hc : ∀ q, Clean (slots q)) (hd : vs.Nodup)
    (hm : ms.map Prod.fst = blocks slots vs)
    (hp : ∀ q ∈ vs, ∀ j, hits (port q j) ms % 2 = 0) :
    ∃ f : Pair → Bool, ∀ x, Demand x → 0 < hits x ms → Covers slots vs f x := by
  induction vs generalizing ms with
  | nil =>
    have hnil : ms = [] := List.map_eq_nil_iff.mp hm
    exact ⟨fun _ => false, by simp [hnil, hits]⟩
  | cons q vs ih =>
    obtain ⟨hq, hd'⟩ := List.nodup_cons.mp hd
    rw [blocks, List.flatMap_cons] at hm
    obtain ⟨us, ws, rfl, hu, hw⟩ := List.map_eq_append_iff.mp hm
    obtain ⟨ns, hn, h⟩ := block_tail hu
    have hclean : Clean (twice (slots q)) := fun s hs => hc q s (mem_twice.mp hs)
    obtain ⟨hpq, hpv⟩ := List.forall_mem_cons.mp hp
    obtain ⟨b, _, hb⟩ := chain_sound q 0 _ hclean ns hn (by
      intro j hj
      have hmiss := blocks_miss hc (vs := vs) hw _ (port_mod q j) (by
        intro r hr k
        simp [port_eq, show r ≠ q by rintro rfl; contradiction])
      have e := h (port q j) (by unfold port; omega) (by simp [port_eq, hj.ne])
      simpa [hits_append, e, hmiss] using hpq j)
    obtain ⟨f, hf⟩ := ih hd' hw (by
      intro r hr k
      have hmiss : hits (port r k) us = 0 :=
        blocks_miss hc (vs := [q]) (by simpa [blocks] using hu) _ (port_mod r k) (by
          simp [port_eq, show q ≠ r by rintro rfl; contradiction])
      simpa [hits_append, hmiss] using hpv r hr k)
    refine ⟨fun r => if r = q then b else f r, fun x hx hpos => ?_⟩
    by_cases hw' : 0 < hits x ws
    · obtain ⟨r, hr, s, hs, he⟩ := hf x hx hw'
      have hrq : r ≠ q := by rintro rfl; contradiction
      exact ⟨r, List.mem_cons_of_mem q hr, s, hs, by simpa [hrq] using he⟩
    rw [hits_append, h _ hx.2 (not_port hx.1 _ _)] at hpos
    obtain ⟨s, hs, he⟩ := hb x hx (by omega)
    exact ⟨q, List.mem_cons_self, s, mem_twice.mp hs, by simpa using he⟩

private theorem hits_loops {ds : List ℕ} (hm : ms.map Prod.fst = ds.map (fun x => wire x x))
    (x : ℕ) : hits x ms = 0 := by
  induction ds generalizing ms with
  | nil => simp at hm; simp [hm, hits]
  | cons d ds ih =>
    obtain ⟨r, ns, rfl, hn⟩ := split_move hm
    rw [hits_cons, cross_wire, ih hn]
    simp [cross]

private theorem sound {ds : List ℕ} (hc : ∀ q, Clean (slots q)) (hd : vs.Nodup)
    (hds : ∀ x ∈ ds, Demand x) (h : EdgeMatchingPuzzleFeasible (board (tiles slots vs ds))) :
    ∃ f : Pair → Bool, ∀ x ∈ ds, Covers slots vs f x := by
  obtain ⟨a, b, row, hp, hw⟩ := to_walk h
  obtain ⟨ms, he, hm⟩ := lift_perm _ hp.symm
  obtain ⟨r, ms, rfl, hm'⟩ := split_move he.symm
  obtain ⟨s, ms, rfl, hm''⟩ := split_move hm'
  obtain ⟨us, ws, rfl, hu, hv⟩ := List.map_eq_append_iff.mp hm''
  have count (x : ℕ) : hits x row = cross x 1 0 + (cross x 0 2 + hits x ws) := by
    unfold hits
    rw [← (hm.map _).sum_eq]
    change hits x _ = _
    rw [hits_cons, hits_cons, cross_wire, cross_wire, hits_append, hits_loops hu, zero_add]
    rfl
  have leaf (x : ℕ) (hx : x = 1 ∨ x = 2) : a = x ∨ b = x := by
    have hz : hits x ws = 0 := blocks_miss hc hv x (by omega) (by intros; unfold port; omega)
    have e := hw.parity x
    rw [count, hz] at e
    by_contra! hne
    rcases hx with rfl | rfl <;> simp [cross, hne.1, hne.2] at e
  have ha := leaf 1 (.inl rfl)
  have hb := leaf 2 (.inr rfl)
  have inner (x : ℕ) (hx : 2 < x) : hits x row = hits x ws ∧ hits x ws % 2 = 0 := by
    have e : hits x row = hits x ws := by
      rw [count]
      simp [cross, show 1 ≠ x by omega, show 0 ≠ x by omega, show 2 ≠ x by omega]
    refine ⟨e, ?_⟩
    rw [← e, hw.parity]
    simp [cross, show a ≠ x by omega, show b ≠ x by omega]
  obtain ⟨f, hf⟩ := blocks_sound hc hd hv (fun q _ j => (inner _ (by unfold port; omega)).2)
  refine ⟨f, fun x hx => hf x (hds x hx) ?_⟩
  have hdx := hds x hx
  unfold Demand at hdx
  rw [← (inner x (by omega)).1]
  by_contra! hz
  have hl : wire x x ∈ row.map Prod.fst := hp.mem_iff.mpr (by
    simp only [tiles, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inl (List.mem_map_of_mem (f := fun d => wire d d) hx))))
  obtain ⟨⟨t, k⟩, ht, heq⟩ := List.mem_map.mp hl
  change t = wire x x at heq
  subst t
  apply hw.no_visit (x := x) (by omega) (by omega) _ ht
  fin_cases k <;> rfl

end Soundness

/-! ### Assembling round trips and inserting loops -/

private theorem Walk.append {a b c : ℕ} {ms ns : List Move} (h : Walk a ms b) (k : Walk b ns c) :
    Walk a (ms ++ ns) c := by
  induction ms generalizing a with
  | nil => rw [Walk] at h; simpa [h]
  | cons m ms ih => exact ⟨h.1, ih h.2⟩

private def Tour (ts : List Tile) (P : ℕ → Prop) :=
  ∃ ms : List Move, (ms.map Prod.fst).Perm ts ∧ Walk 0 ms 0 ∧
    ∀ x, P x → ∃ m ∈ ms, left m = x

private theorem Tour.prepend {ts : List Tile} {P Q : ℕ → Prop} (h : Tour ts P)
    (us : List Move) (hw : Walk 0 us 0)
    (hv : ∀ x, Q x → (∃ m ∈ us, left m = x) ∨ P x)
    {ts' : List Tile} (hp : (us.map Prod.fst ++ ts).Perm ts') : Tour ts' Q := by
  obtain ⟨ms, hm, hm', hh⟩ := h
  refine ⟨us ++ ms, by rw [List.map_append]; exact (hm.append_left _).trans hp,
    hw.append hm', fun x hx => ?_⟩
  rcases hv x hx with ⟨m, hu, he⟩ | ht
  · exact ⟨m, List.mem_append_left _ hu, he⟩
  obtain ⟨m, hu, he⟩ := hh _ ht
  exact ⟨m, List.mem_append_right _ hu, he⟩

private theorem chain_true (q : Pair) (i : ℕ) (ss : List Pair) :
    Tour (wire (port q i) 0 :: chain q i (twice ss)) (fun x => ∃ s ∈ ss, s.1 = x) := by
  induction ss generalizing i with
  | nil =>
    exact ⟨[(wire (port q i) 0, 2), (fork (port q i) 0 0 0, 0)], List.Perm.refl _,
      ⟨rfl, rfl, rfl⟩, by simp⟩
  | cons s ss ih =>
    rw [show twice (s :: ss) = s :: s :: twice ss from rfl, chain_cons, chain_cons]
    let m : Move := (fork (port q (i + 1)) s.1 (port q (i + 2)) s.2, 2)
    refine (ih (i + 2)).prepend [(wire (port q i) 0, 2),
      (fork (port q i) s.1 (port q (i + 1)) s.2, 0), m, (wire (port q (i + 1)) 0, 0)]
      ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_ ((List.Perm.swap _ _ _).cons _ |>.cons _)
    rintro x ⟨t, ht, rfl⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .inl ⟨m, by simp, rfl⟩
    exact .inr ⟨_, ht, rfl⟩

private theorem chain_false (q : Pair) (i : ℕ) (ss : List Pair) :
    Tour (chain q i (twice ss)) (fun x => ∃ s ∈ ss, s.2 = x) := by
  induction ss generalizing i with
  | nil => exact ⟨[(fork (port q i) 0 0 0, 1)], List.Perm.refl _, ⟨rfl, rfl⟩, by simp⟩
  | cons s ss ih =>
    rw [show twice (s :: ss) = s :: s :: twice ss from rfl, chain_cons, chain_cons]
    let m : Move := (fork (port q (i + 1)) s.1 (port q (i + 2)) s.2, 1)
    refine (ih (i + 2)).prepend [(wire (port q (i + 1)) 0, 2),
      (fork (port q i) s.1 (port q (i + 1)) s.2, 3), m, (wire (port q (i + 2)) 0, 0)]
      ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_ (List.Perm.swap _ _ _)
    rintro x ⟨t, ht, rfl⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .inl ⟨m, by simp, rfl⟩
    exact .inr ⟨_, ht, rfl⟩

private theorem block_tour (q : Pair) (ss : List Pair) (b : Bool) :
    Tour (block q ss) (fun x => ∃ s ∈ ss, pick b s = x) := by
  cases b
  · exact (chain_false q 0 ss).prepend [(fork 0 0 (port q 0) 0, 1), (wire (port q 0) 0, 0)]
      ⟨rfl, rfl, rfl⟩ (fun _ hx => .inr hx) (List.Perm.refl _)
  · exact (chain_true q 0 ss).prepend [(fork 0 0 (port q 0) 0, 0)]
      ⟨rfl, rfl⟩ (fun _ hx => .inr hx) (List.Perm.refl _)

private theorem blocks_tour (slots : Pair → List Pair) (vs : List Pair) (f : Pair → Bool) :
    Tour (blocks slots vs) (Covers slots vs f) := by
  induction vs with
  | nil => exact ⟨[], List.Perm.nil, rfl, by simp [Covers]⟩
  | cons q vs ih =>
    obtain ⟨ms, hm, hw, hv⟩ := block_tour q (slots q) (f q)
    refine ih.prepend ms hw ?_ (hm.append_right _)
    rintro x ⟨r, hr, s, hs, he⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl (hv x ⟨s, hs, he⟩)
    exact .inr ⟨r, hr, s, hs, he⟩

private theorem Walk.insert_loop {a b x : ℕ} {ms : List Move} (hw : Walk a ms b)
    (hx : ∃ m ∈ ms, left m = x) :
    ∃ ns : List Move, ns.Perm ((wire x x, 0) :: ms) ∧ Walk a ns b := by
  induction ms generalizing a with
  | nil => simp at hx
  | cons m ms ih =>
    obtain ⟨u, hu, rfl⟩ := hx
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, List.Perm.refl _, hw.1, rfl, hw.2⟩
    obtain ⟨ns, hp, hn⟩ := ih hw.2 ⟨_, hu, rfl⟩
    exact ⟨_ :: ns, (hp.cons _).trans (List.Perm.swap _ _ _), hw.1, hn⟩

private theorem Tour.loops {ts : List Tile} {P : ℕ → Prop} (h : Tour ts P)
    (ds : List ℕ) (hd : ∀ d ∈ ds, P d) : Tour (ds.map (fun d => wire d d) ++ ts) P := by
  induction ds with
  | nil => exact h
  | cons d ds ih =>
    obtain ⟨hd₀, hd'⟩ := List.forall_mem_cons.mp hd
    obtain ⟨ms, hp, hw, hv⟩ := ih hd'
    obtain ⟨ns, hn, hw'⟩ := hw.insert_loop (hv d hd₀)
    refine ⟨ns, (hn.map Prod.fst).trans (hp.cons _), hw', fun x hx => ?_⟩
    obtain ⟨m, hm, he⟩ := hv _ hx
    exact ⟨m, hn.mem_iff.mpr (List.mem_cons_of_mem _ hm), he⟩

private theorem complete {slots : Pair → List Pair} {vs : List Pair} {ds : List ℕ}
    (f : Pair → Bool) (h : ∀ x ∈ ds, Covers slots vs f x) :
    EdgeMatchingPuzzleFeasible (board (tiles slots vs ds)) := by
  obtain ⟨ms, hp, hw, _⟩ := (blocks_tour slots vs f).loops ds h
  apply of_walk (ms := (wire 1 0, 0) :: (ms ++ [(wire 0 2, 0)])) (a := 1) (b := 2)
  · rw [List.map_cons, List.map_append]
    exact (List.perm_append_comm.trans (hp.cons _)).cons _
  · exact ⟨rfl, hw.append ⟨rfl, rfl⟩⟩

/-! ### Demands for a proper coloring -/

private abbrev Edges := List Pair
private def vertex (v : ℕ) := 6 * v + 3
private def edge (e : Pair) (k : ℕ) := 6 * Nat.pair (Nat.pair e.1 e.2) k + 6
private def bits (n : ℕ) := (List.range n).product (List.range 3)
private def demands (n : ℕ) (es : Edges) :=
  (List.range n).map vertex ++ es.flatMap fun e => (List.range 3).map (edge e)

-- The first mode selects the color. The second offers to satisfy the edge
-- demands for this color at every incident edge.
private def offers (es : Edges) (q : Pair) : List Pair :=
  (vertex q.1, 0) :: es.map fun e =>
    (0, if q.1 = e.1 ∨ q.1 = e.2 then edge e q.2 else 0)

private def puzzle (n : ℕ) (es : Edges) :=
  board (tiles (offers es) (bits n) (demands n es))

private theorem mem_demands {x n : ℕ} {es : Edges} :
    x ∈ demands n es ↔ (∃ v < n, vertex v = x) ∨ ∃ e ∈ es, ∃ k < 3, edge e k = x := by
  simp [demands]

private theorem offers_clean (es : Edges) (q : Pair) : Clean (offers es q) := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · simp [vertex, Nat.mul_mod]
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs
  simp only [edge]
  split <;> simp
  omega

private theorem edge_eq {e e' : Pair} {k k' : ℕ} :
    edge e k = edge e' k' ↔ e = e' ∧ k = k' := by
  simp [edge, Nat.pair_eq_pair, Prod.ext_iff]

private theorem from_vertex {n v : ℕ} {es : Edges} {f : Pair → Bool}
    (h : Covers (offers es) (bits n) f (vertex v)) : ∃ k : Fin 3, f (v, k.val) = true := by
  obtain ⟨⟨u, k⟩, hq, s, hs, he⟩ := h
  have hk := List.mem_range.mp (List.mem_product.mp hq).2
  refine ⟨⟨k, hk⟩, ?_⟩
  rcases List.mem_cons.mp hs with rfl | hs
  · simp only [pick, vertex] at he
    split at he
    · have huv : u = v := by omega
      subst u
      assumption
    · omega
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs
  simp only [pick, vertex, edge] at he
  split_ifs at he
  omega

private theorem from_edge {n k : ℕ} {e : Pair} {es : Edges} {f : Pair → Bool}
    (h : Covers (offers es) (bits n) f (edge e k)) :
    f (e.1, k) = false ∨ f (e.2, k) = false := by
  obtain ⟨⟨u, j⟩, _, s, hs, he⟩ := h
  rcases List.mem_cons.mp hs with rfl | hs
  · simp only [pick, vertex, edge] at he
    split at he <;> omega
  obtain ⟨e', _, rfl⟩ := List.mem_map.mp hs
  have hz : 0 ≠ edge e k := by unfold edge; omega
  simp only [pick] at he
  split at he
  · contradiction
  rename_i hfalse
  split at he
  · rename_i hin
    obtain ⟨rfl, rfl⟩ := edge_eq.mp he
    rcases hin with rfl | rfl <;> simp [hfalse]
  · contradiction

private theorem puzzle_iff {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    EdgeMatchingPuzzleFeasible (puzzle n es) ↔ (edgeGraph n es).Colorable 3 := by
  rw [colorable_iff_exists_colProper hb]
  constructor
  · intro h
    have hd : (bits n).Nodup := List.nodup_range.product List.nodup_range
    have hds : ∀ x ∈ demands n es, Demand x := by
      intro x hx
      rcases mem_demands.mp hx with ⟨v, _, rfl⟩ | ⟨e, _, k, _, rfl⟩
      · unfold Demand vertex; omega
      · unfold Demand edge; omega
    obtain ⟨f, hf⟩ := sound (offers_clean es) hd hds h
    have hv (v : ℕ) : ∃ k : Fin 3, v < n → f (v, k.val) = true := by
      by_cases hlt : v < n
      · obtain ⟨k, hk⟩ := from_vertex (hf _ (mem_demands.mpr (.inl ⟨v, hlt, rfl⟩)))
        exact ⟨k, fun _ => hk⟩
      exact ⟨0, fun h => (hlt h).elim⟩
    choose c hc using hv
    refine ⟨c, fun e he heq => ?_⟩
    have h₁ := hc _ (hb e he).1
    have h₂ := hc _ (hb e he).2.1
    rw [heq] at h₁
    have hno := from_edge (hf _ (mem_demands.mpr (.inr ⟨e, he, _, (c e.2).isLt, rfl⟩)))
    simp [h₁, h₂] at hno
  · rintro ⟨c, hc⟩
    apply complete (fun q => decide ((c q.1).val = q.2))
    intro x hx
    rcases mem_demands.mp hx with ⟨v, hv, rfl⟩ | ⟨e, he, k, hk, rfl⟩
    · exact ⟨(v, (c v).val), by simp [bits, hv], _, List.mem_cons_self, by simp [pick]⟩
    have hv : ∃ v < n, (v = e.1 ∨ v = e.2) ∧ (c v).val ≠ k := by
      by_cases ha : (c e.1).val = k
      · exact ⟨e.2, (hb e he).2.1, .inr rfl, fun h => hc e he (Fin.ext (ha.trans h.symm))⟩
      exact ⟨e.1, (hb e he).1, .inl rfl, ha⟩
    obtain ⟨v, hv, hi, hne⟩ := hv
    refine ⟨(v, k), by simp [bits, hv, hk], _, List.mem_cons_of_mem _
      (List.mem_map_of_mem he), ?_⟩
    simp [pick, hi, hne]

/-! ### Polynomial time on the actual encodings -/

section Polynomial

variable {α : Type} [BitstringEncoding α]

private theorem poly_pairing {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => Nat.pair (a x) (b x)) := by
  simpa only [Nat.pair, decide_eq_true_eq] using ((ha.pair hb).comp PolyRaw.natLt).ite
    ((hb.natMul hb).natAdd ha) (((ha.natMul ha).natAdd ha).natAdd hb)

private theorem poly_port {q : α → Pair} {i : α → ℕ} (hq : PolyRaw q) (hi : PolyRaw i) :
    PolyRaw (fun x => port (q x) (i x)) :=
  ((PolyRaw.const 3).natMul (poly_pairing (poly_pairing (hq.comp PolyRaw.fst)
    (hq.comp PolyRaw.snd)) hi)).natAdd (PolyRaw.const 4)

private theorem poly_fork {a b c d : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b)
    (hc : PolyRaw c) (hd : PolyRaw d) : PolyRaw (fun x => fork (a x) (b x) (c x) (d x)) :=
  hc.pair (hb.pair (hd.pair ha))

private theorem poly_wire {a b : α → ℕ} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => wire (a x) (b x)) := poly_fork ha hb ha hb

private theorem poly_block {q : α → Pair} {ss : α → List Pair} (hq : PolyRaw q) (hs : PolyRaw ss) :
    PolyRaw (fun x => block (q x) (ss x)) := by
  have hd : PolyRaw (fun x => twice (ss x)) := PolyRaw.listFlatMap
    (f := fun _ s => [s, s]) hs (PolyRaw.snd.cons PolyRaw.snd.singleton)
  have p := poly_port hq (PolyRaw.const 0)
  have z := PolyRaw.const (α := α) (0 : ℕ)
  unfold block chain
  refine (poly_fork z z p z).cons ((poly_wire p z).cons (PolyRaw.append ?_ ?_))
  · refine PolyRaw.listFlatMapIdx (f := fun x t => link (q x) t.1 t.2) hd ?_
    have g : PolyRaw (fun x : α × Pair × ℕ => q x.1) := PolyRaw.fst.comp hq
    have pn := poly_port g (PolyRaw.snd_snd.natAdd (PolyRaw.const 1))
    exact (poly_fork (poly_port g PolyRaw.snd_snd) (PolyRaw.snd_fst.comp PolyRaw.fst)
      pn (PolyRaw.snd_fst.comp PolyRaw.snd)).cons (poly_wire pn (PolyRaw.const 0)).singleton
  · exact (poly_fork (poly_port hq (z.natAdd (hd.comp PolyRaw.length))) z z z).singleton

private theorem poly_vertex {v : α → ℕ} (hv : PolyRaw v) : PolyRaw (fun x => vertex (v x)) :=
  ((PolyRaw.const 6).natMul hv).natAdd (PolyRaw.const 3)

private theorem poly_edge {e : α → Pair} {k : α → ℕ} (he : PolyRaw e) (hk : PolyRaw k) :
    PolyRaw (fun x => edge (e x) (k x)) :=
  ((PolyRaw.const 6).natMul (poly_pairing (poly_pairing (he.comp PolyRaw.fst)
    (he.comp PolyRaw.snd)) hk)).natAdd (PolyRaw.const 6)

private theorem poly_offers {es : α → Edges} {q : α → Pair} (he : PolyRaw es) (hq : PolyRaw q) :
    PolyRaw (fun x => offers (es x) (q x)) := by
  unfold offers
  refine ((poly_vertex (hq.comp PolyRaw.fst)).pair (PolyRaw.const 0)).cons
    (PolyRaw.listMap he (PolyRaw.pair (PolyRaw.const 0) ?_))
  have v : PolyRaw (fun p : α × Pair => (q p.1).1) := PolyRaw.fst.comp (hq.comp PolyRaw.fst)
  have test := PolyRaw.boolOp (· || ·) ((v.pair PolyRaw.snd_fst).comp PolyRaw.natEq)
    ((v.pair PolyRaw.snd_snd).comp PolyRaw.natEq)
  simpa only [Bool.or_eq_true, decide_eq_true_eq] using test.ite
    (poly_edge PolyRaw.snd (PolyRaw.fst.comp (hq.comp PolyRaw.snd))) (PolyRaw.const 0)

private theorem poly_puzzle {l : α → List Bool} {es : α → Edges} (hl : PolyRaw l)
    (he : PolyRaw es) : PolyRaw (fun x => puzzle (l x).length (es x)) := by
  have vs : PolyRaw (fun x => bits (l x).length) :=
    PolyRaw.listFlatMap (f := fun _ v => (List.range 3).map fun k => (v, k))
      (hl.comp PolyRaw.rangeLength) (PolyRaw.listMap (PolyRaw.const (List.range 3))
        ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))
  have ds : PolyRaw (fun x => demands (l x).length (es x)) := by
    unfold demands
    refine (PolyRaw.listMap (hl.comp PolyRaw.rangeLength) (poly_vertex PolyRaw.snd)).append
      (PolyRaw.listFlatMap he (PolyRaw.listMap (PolyRaw.const (List.range 3)) ?_))
    exact poly_edge (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd
  have ts : PolyRaw (fun x => tiles (offers (es x)) (bits (l x).length)
      (demands (l x).length (es x))) := by
    unfold tiles blocks
    exact (PolyRaw.const (wire 1 0)).cons ((PolyRaw.const (wire 0 2)).cons
      ((PolyRaw.listMap ds (poly_wire PolyRaw.snd PolyRaw.snd)).append
        (PolyRaw.listFlatMap vs (poly_block PolyRaw.snd
          (poly_offers (PolyRaw.fst.comp he) PolyRaw.snd)))))
  exact ts.pair ((PolyRaw.const 1).pair (ts.comp PolyRaw.length))

end Polynomial

open GraphColoring.Hardness GraphColoring.Transducer
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- Reuse the graph encoder. Two copies of the unary input provide enough indices
-- for all the vertices in its output; the extra vertices are isolated.
private def padded (g : List Bool × GraphColoring.GraphColoringInstance) :=
  puzzle (g.1 ++ g.1).length g.2.2.1

private theorem poly_padded : PolyRaw padded :=
  poly_puzzle (PolyRaw.fst.append PolyRaw.fst) (PolyRaw.snd_snd.comp PolyRaw.fst)

private theorem padded_iff {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      edgeMatchingPuzzleDec (bitEncode (padded (encodeE n es, target n es))) := by
  have bound : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hsz : 2 * es.length ≤ (edgeBits es).length := by
    clear hb bound
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil] at ih ⊢
      omega
  have hle : n + 3 * es.length ≤ (encodeE n es ++ encodeE n es).length := by
    simp [encodeE_eq]
    omega
  have hg := (gad_good n es n le_rfl bound).2
  have good (m : ℕ) (hm : n + 3 * es.length ≤ m) :
      ∀ e ∈ gad n es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨_, hu, hv, hne, _⟩ := hg e he
    exact ⟨hu.trans_le hm, hv.trans_le hm, hne⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [edgeMatchingPuzzleDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hw : WellFormed (padded (encodeE n es, target n es)) :=
    ⟨Nat.zero_lt_one, Nat.zero_lt_succ _⟩
  rw [and_iff_right bound, and_iff_right hw, ← colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔
    EdgeMatchingPuzzleFeasible (puzzle _ (gad n es))
  rw [puzzle_iff (good _ hle), colorable_iff_exists_colProper (good _ le_rfl),
    colorable_iff_exists_colProper (good _ hle)]

/-- **SAT reduces to EDGE-MATCHING PUZZLE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Demaine and Demaine (2007), Theorem 3. -/
public theorem satDec_polyManyOneRed_edgeMatchingPuzzle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec edgeMatchingPuzzleDec := by
  obtain ⟨f, hf, henc⟩ := poly_padded
  let g := fun x : List Bool => delimit (bitEncode x) ++ convF x
  have hg : IsPolyTime g := StreamScan.polyAppend (polyEncode.comp StreamScan.polyDelimit)
    isPolyTime_convF
  refine ⟨f ∘ g ∘ reduceCol, isPolyTime_reduceCol.comp (hg.comp hf), fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he]
  have h : g (encodeE n es) = bitEncode (encodeE n es, target n es) := by
    rw [PolyRaw.encode_pair, ← convF_encodeE]
  rw [h, henc]
  exact padded_iff hb

end MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle
