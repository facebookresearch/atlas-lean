/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PointToPointConnectionDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# POINT-TO-POINT CONNECTION is NP-complete

`MetaMathlibExt.Complexity.NPComplete.PointToPointConnection.pointToPointConnection_npComplete`
uses a certificate including selected edges, their running costs and a path for each demand.
For hardness, a VERTEX-COVER instance gives one terminal per edge. A connected component
containing the root and all terminals has at most one more vertex than edge. The original
vertices in that component form the cover.

P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition
(2000), section Graph Theory, problem MINIMUM POINT-TO-POINT CONNECTION (decision version).
C.-L. Li, S. T. McCormick and D. Simchi-Levi, "The point-to-point delivery and connection
problems: complexity and algorithms", Discrete Appl. Math. 36 (1992), 267-292.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PointToPointConnection

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyEncode polyDecode)
open MinimumEquivalentDigraph
  (Arc arc_iff walkOk walkOk_of_chain walkOk_reflTransGen length_encode_list_le size_decodeNat_le)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

local notation "Edge" => ℕ × ℕ × ℕ
local notation "Pair" => ℕ × ℕ
local notation "Entry" => Edge × ℕ
private abbrev Certificate := List Entry × List Pair × List (List ℕ)

private def ends : Edge → Pair := Prod.map id Prod.fst

private def weight (e : Edge) : ℕ := e.2.2

private def cost (es : List Edge) : ℕ := (es.map weight).sum

private def graph (n : ℕ) (es : List Edge) : SimpleGraph (Fin n) :=
  edgeGraph n (es.map ends)

private theorem adj_iff {n : ℕ} {es : List Edge} {u v : Fin n} :
    (graph n es).Adj u v ↔ u ≠ v ∧
      ((u.val, v.val) ∈ es.map ends ∨ (v.val, u.val) ∈ es.map ends) := by
  simp only [graph, edgeGraph, SimpleGraph.fromRel_adj]

private def arcs (es : List Edge) : List Pair :=
  es.map ends ++ es.map (Prod.swap ∘ ends)

private theorem mem_arcs {es : List Edge} {a b : ℕ} :
    (a, b) ∈ arcs es ↔ (a, b) ∈ es.map ends ∨ (b, a) ∈ es.map ends := by
  have swap (e : Edge) : (ends e).swap = (a, b) ↔ ends e = (b, a) := by
    obtain ⟨x, y, w⟩ := e
    simp [ends, Prod.map, and_comm]
  simp only [arcs, List.mem_append, List.mem_map, Function.comp_apply, swap]

private theorem reach_of_arcs {n : ℕ} {es : List Edge} {D : List Pair}
    (hD : D ⊆ arcs es) (hb : ∀ p ∈ D, p.1 < n ∧ p.2 < n)
    {u v : ℕ} (hu : u < n) (hv : v < n) (h : Relation.ReflTransGen (Arc D) u v) :
    (graph n es).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl => exact .rfl
  | @tail b c _ hbc ih =>
    have hm := arc_iff.mp hbc
    have hbl := (hb (b, c) hm).1
    refine (ih hbl).trans ?_
    by_cases heq : b = c
    · subst c
      exact .rfl
    · exact (adj_iff.mpr ⟨fun he => heq (congrArg Fin.val he), mem_arcs.mp (hD hm)⟩).reachable

private theorem arcs_of_reach {n : ℕ} {es : List Edge} {u v : Fin n}
    (h : (graph n es).Reachable u v) : Relation.ReflTransGen (Arc (arcs es)) u.val v.val := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail (arc_iff.mpr (mem_arcs.mpr (adj_iff.mp hadj).2))

private def bill : List Edge → List Entry
  | [] => []
  | e :: es => (e, cost (e :: es)) :: bill es

private theorem bill_edges (es : List Edge) : (bill es).map Prod.fst = es := by
  induction es <;> simp_all [bill]

private theorem bill_head (es : List Edge) :
    ((bill es).headD ((0, 0, 0), 0)).2 = cost es := by
  cases es <;> rfl

private theorem bill_mem {es : List Edge} {a : Entry} (ha : a ∈ bill es) :
    a.1 ∈ es ∧ a.2 ≤ cost es := by
  induction es with
  | nil => simp [bill] at ha
  | cons e es ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · simp
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,
        (ih h).2.trans (by simp [cost])⟩

private abbrev billStep (a b : Entry) : Prop := weight a.1 + b.2 = a.2

private def CorrectBill (B : ℕ) (bs : List Entry) : Prop :=
  (bs.headD ((0, 0, 0), 0)).2 ≤ B ∧
    ∀ p ∈ bs.zip (bs.tail ++ [((0, 0, 0), 0)]), billStep p.1 p.2

private theorem bill_correct (es : List Edge) {B : ℕ} (h : cost es ≤ B) :
    CorrectBill B (bill es) := by
  refine ⟨(bill_head es).trans_le h, ?_⟩
  induction es with
  | nil => simp [bill]
  | cons e es ih =>
    have tail := ih (le_trans (by simp [cost]) h)
    cases es with
    | nil => simp [bill, billStep, cost]
    | cons f fs =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | ht
      · rfl
      · exact tail p ht

private theorem cost_of_bill {bs : List Entry} {B : ℕ} (h : CorrectBill B bs) :
    cost (bs.map Prod.fst) ≤ B := by
  have eqCost (cs : List Entry)
      (steps : ∀ p ∈ cs.zip (cs.tail ++ [((0, 0, 0), 0)]), billStep p.1 p.2) :
      cost (cs.map Prod.fst) = (cs.headD ((0, 0, 0), 0)).2 := by
    induction cs with
    | nil => rfl
    | cons a cs ih =>
      cases cs with
      | nil => simpa [billStep, cost] using steps (a, ((0, 0, 0), 0)) (by simp)
      | cons b cs =>
        have ha := steps (a, b) (by simp)
        have ht := ih (fun p hp => steps p (List.mem_cons_of_mem _ hp))
        change weight a.1 + cost ((b :: cs).map Prod.fst) = a.2
        rw [ht]
        exact ha
  exact (eqCost bs h.2).trans_le h.1

private def ValidCertificate (i : PointToPointConnectionInstance) (c : Certificate) : Prop :=
  (∀ a ∈ c.1, a.1 ∈ i.2.1) ∧ CorrectBill i.2.2.2 c.1 ∧
  c.2.1 ⊆ arcs (c.1.map Prod.fst) ∧ c.2.2.length = i.2.2.1.length ∧
  ∀ p ∈ i.2.2.1.zip c.2.2, walkOk c.2.1 p.1 p.2 = true

private theorem valid_sound {i : PointToPointConnectionInstance} (hw : WellFormed i)
    {c : Certificate} (h : ValidCertificate i c) : PointToPointConnectionFeasible i := by
  classical
  let F := c.1.map Prod.fst
  let keep := i.2.1.filter (· ∈ F)
  have mem_keep (e : Edge) : e ∈ keep ↔ e ∈ F := by
    simp only [keep, List.mem_filter, decide_eq_true_eq]
    refine and_iff_right_of_imp fun he => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact h.1 a ha
  have hn := (List.Nodup.of_map ends hw.1.1).filter (fun e => decide (e ∈ F))
  have hp : keep.Subperm F := hn.subperm fun e he => (mem_keep e).mp he
  obtain ⟨ys, hys, hsub⟩ := List.subperm_iff.mp hp
  refine ⟨keep, List.filter_sublist, ?_, ?_⟩
  · have hc := (hsub.map weight).sum_le_sum fun _ _ => Nat.zero_le _
    rw [(hys.map weight).sum_eq] at hc
    exact hc.trans (cost_of_bill h.2.1)
  · intro q hq hs hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hj' : j < c.2.2.length := h.2.2.2.1.symm ▸ hj
    have hz : j < (i.2.2.1.zip c.2.2).length := by simp [hj, hj']
    have hm : (i.2.2.1.zip c.2.2)[j] ∈ i.2.2.1.zip c.2.2 := List.getElem_mem hz
    have hw' := h.2.2.2.2 _ hm
    rw [List.getElem_zip] at hw'
    have hD : c.2.1 ⊆ arcs keep := by
      rintro ⟨a, b⟩ hab
      apply mem_arcs.mpr
      have sub : F.map ends ⊆ keep.map ends := List.map_subset _ (fun e he => (mem_keep e).mpr he)
      exact (mem_arcs.mp (h.2.2.1 hab)).imp (fun he => sub he) (fun he => sub he)
    have hb : ∀ p ∈ c.2.1, p.1 < i.1 ∧ p.2 < i.1 := by
      rintro ⟨a, b⟩ hp
      rcases mem_arcs.mp (hD hp) with ha | ha <;>
        obtain ⟨e, he, heq⟩ := List.mem_map.mp ha <;>
        have := hw.1.2 e (List.filter_sublist.subset he) <;>
        simp only [ends, Prod.map, id_eq, Prod.mk.injEq] at heq <;> omega
    exact reach_of_arcs hD hb hs hd (walkOk_reflTransGen hw')

private theorem short_walk {i : PointToPointConnectionInstance} {F : List Edge}
    (hw : WellFormed i) (hF : F.Sublist i.2.1) {q : Pair} (hq : q ∈ i.2.2.1)
    (hr : (graph i.1 F).Reachable ⟨q.1, (hw.2.1 q hq).1⟩ ⟨q.2, (hw.2.1 q hq).2⟩) :
    ∃ W, walkOk (arcs F) q W = true ∧ W.length ≤ 2 * F.length + 1 ∧
      ∀ u ∈ W, u < i.1 := by
  obtain ⟨l, hn, hchain, hfirst, hlast⟩ :=
    List.exists_isChain_ne_nil_of_relationReflTransGen (arcs_of_reach hr)
  obtain ⟨W, hW, hnd⟩ :=
    (⟨hchain, hn, hfirst, hlast⟩ : l.IsChainFromTo (Arc (arcs F)) q.1 q.2).exists_nodup
  refine ⟨W, walkOk_of_chain hW, ?_, MinimumEquivalentDigraph.lt_of_mem_chain ?_ hW
    (hw.2.1 q hq).1⟩
  · have hsub : W ⊆ q.1 :: (arcs F).map Prod.snd := by
      refine hW.isChain.induction _ W ?_ ?_
      · intro a b hab _
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, b), arc_iff.mp hab, rfl⟩)
      · intro _
        simp [hW.head_eq]
    simpa [arcs, two_mul, Nat.add_comm] using (hnd.subperm hsub).length_le
  · rintro ⟨a, b⟩ hab
    rcases mem_arcs.mp hab with he | he <;>
      obtain ⟨e, he, heq⟩ := List.mem_map.mp he <;>
      have := hw.1.2 e (hF.subset he) <;>
      simp only [ends, Prod.map, id_eq, Prod.mk.injEq] at heq <;> omega

private abbrev Witness := List Pair × Certificate

private theorem witness_exists {x : List Bool} {i : PointToPointConnectionInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : PointToPointConnectionFeasible i) :
    ∃ c : Witness, c.1 = i.2.1.map ends ∧ ValidCertificate i c.2 ∧
      (∀ a ∈ c.2.1, a.2 ≤ i.2.2.2) ∧
      (bitEncode c).length ≤ 256 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨F, hF, hcost, hreach⟩ := hf
  have short (q : Pair) (hq : q ∈ i.2.2.1) :=
    short_walk hw hF hq (hreach q hq _ _)
  let W := i.2.2.1.attach.map fun q => Classical.choose (short q.val q.property)
  have hW : ∀ l ∈ W, l.length ≤ 2 * F.length + 1 ∧ ∀ v ∈ l, v < i.1 := by
    intro l hl
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hl
    exact (Classical.choose_spec (short q.val q.property)).2
  have hlen : W.length = i.2.2.1.length := by simp [W]
  refine ⟨(i.2.1.map ends, bill F, arcs F, W), rfl, ⟨?_, bill_correct F hcost, ?_, hlen, ?_⟩,
    ?_, ?_⟩
  · exact fun a ha => hF.subset (bill_mem ha).1
  · rw [bill_edges]
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hjq : j < i.2.2.1.length := (Nat.lt_min.mp (List.length_zip .. ▸ hj)).1
    rw [List.getElem_zip]
    simpa [W] using (Classical.choose_spec
      (short i.2.2.1[j] (List.getElem_mem hjq))).1
  · exact fun a ha => (bill_mem ha).2.trans hcost
  · obtain ⟨n, E, Q, B⟩ := i
    obtain ⟨nr, r₁, rfl, hn, hr₁⟩ := decoded_pair_parts hx
    obtain ⟨er, r₂, rfl, he, hr₂⟩ := decoded_pair_parts hr₁
    obtain ⟨qr, br, rfl, hq, hb⟩ := decoded_pair_parts hr₂
    let X := (delimit nr ++ (delimit er ++ (delimit qr ++ br))).length + 1
    have hX : 1 ≤ X := by dsimp [X]; omega
    have hE : E.length ≤ X := (decoded_list_length_le he).trans (by
      simp only [X, List.length_append, length_delimit]
      omega)
    have hQ : Q.length ≤ X := (decoded_list_length_le hq).trans (by
      simp only [X, List.length_append, length_delimit]
      omega)
    have hn' : n.size ≤ X := (Option.some.inj hn ▸ size_decodeNat_le nr).trans (by
      simp only [X, List.length_append, length_delimit]
      omega)
    have hb' : B.size ≤ X := (Option.some.inj hb ▸ size_decodeNat_le br).trans (by
      simp only [X, List.length_append, length_delimit]
      omega)
    have hFlen : F.length ≤ X := hF.length_le.trans hE
    have pairSize (p : Pair) (hp : p.1 < n ∧ p.2 < n) :
        (bitEncode p).length ≤ 3 * X + 1 := by
      have h₁ := (Nat.size_le_size hp.1.le).trans hn'
      have h₂ := (Nat.size_le_size hp.2.le).trans hn'
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    have keySize : (bitEncode (E.map ends)).length ≤ X * (6 * X + 3) := by
      refine (length_encode_list_le _ (3 * X + 1) ?_).trans ?_
      · intro p hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        exact pairSize _ ⟨(hw.1.2 e he).1, (hw.1.2 e he).2.1⟩
      · exact Nat.mul_le_mul (by simpa using hE) (by omega)
    have arcSize : (bitEncode (arcs F)).length ≤ (2 * X) * (6 * X + 3) := by
      refine (length_encode_list_le _ (3 * X + 1) ?_).trans ?_
      · rintro ⟨u, v⟩ hm
        rcases mem_arcs.mp hm with hu | hu <;>
          obtain ⟨e, he, heq⟩ := List.mem_map.mp hu <;>
          have := hw.1.2 e (hF.subset he) <;>
          simp only [ends, Prod.map, id_eq, Prod.mk.injEq] at heq <;>
          apply pairSize <;> dsimp only <;> omega
      · exact Nat.mul_le_mul (by simp [arcs]; omega) (by omega)
    have billSize : (bitEncode (bill F)).length ≤ X * (24 * X + 15) := by
      refine (length_encode_list_le _ (12 * X + 7) ?_).trans ?_
      · intro a ha
        obtain ⟨hm, hn⟩ := bill_mem ha
        have hr := hw.1.2 _ (hF.subset hm)
        have s₁ := (Nat.size_le_size hr.1.le).trans hn'
        have s₂ := (Nat.size_le_size hr.2.1.le).trans hn'
        have hweight : weight a.1 ≤ cost F := by
          apply List.le_sum_of_mem
          exact List.mem_map.mpr ⟨_, hm, rfl⟩
        have s₃ := (Nat.size_le_size (hweight.trans hcost)).trans hb'
        have s₄ := (Nat.size_le_size (hn.trans hcost)).trans hb'
        change (delimit (delimit (bitEncode a.1.1) ++
          (delimit (bitEncode a.1.2.1) ++ bitEncode a.1.2.2)) ++ bitEncode a.2).length ≤ _
        simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
        change a.1.2.2.size ≤ X at s₃
        omega
      · have hl : (bill F).length ≤ X := by
          have := congrArg List.length (bill_edges F)
          simpa using this.trans_le hFlen
        exact Nat.mul_le_mul hl (by omega)
    have pathsSize : (bitEncode W).length ≤ X * (2 * ((2 * X + 1) * (2 * X + 1)) + 1) := by
      refine (length_encode_list_le _ ((2 * X + 1) * (2 * X + 1)) ?_).trans ?_
      · intro l hl
        obtain ⟨hl', hv⟩ := hW l hl
        exact (list_nat_encode_length_le l X
          (fun v hv' => (Nat.size_le_size (hv v hv').le).trans hn')).trans
          (Nat.mul_le_mul_right _ (hl'.trans (by omega)))
      · exact Nat.mul_le_mul (hlen.trans_le hQ) le_rfl
    change (delimit (bitEncode (E.map ends)) ++ (delimit (bitEncode (bill F)) ++
      (delimit (bitEncode (arcs F)) ++ bitEncode W))).length ≤ 256 * X ^ 3
    simp only [List.length_append, length_delimit]
    have hx₂ : X ≤ X ^ 2 := by nlinarith
    have hx₃ : X ^ 2 ≤ X ^ 3 := by nlinarith [Nat.mul_le_mul_left (X ^ 2) hX]
    nlinarith

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)

open MinimumEquivalentDigraph (pairEqRaw arcOkRaw)
private def endpointKey (e : Bits) : Bits :=
  delimit (firstFrame e) ++ firstFrame (afterFrame e)

private def edgeEq (p q : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    pairEqRaw (afterFrame p) (afterFrame q)

private def endpointEq (_ e p : Bits) : Bool := pairEqRaw p (endpointKey e)

private def edgeOk (s e : Bits) : Bool :=
  let rev := delimit (firstFrame (afterFrame e)) ++ firstFrame e
  arcOkRaw (firstFrame s) (endpointKey e) && !anyF pairEqRaw rev (afterFrame s)

private def pairBound (n p : Bits) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat n) && decide (decodeNat (afterFrame p) < decodeNat n)

private def linked (p a : Bits) : Bool :=
  let rev := delimit (afterFrame p) ++ firstFrame p
  endpointEq [] (firstFrame a) p || endpointEq [] (firstFrame a) rev

private def billRaw (_ a b : Bits) : Bool :=
  decide (decodeNat (afterFrame (afterFrame (firstFrame a))) + decodeNat (afterFrame b) =
    decodeNat (afterFrame a))

private def raw (nodup : Bits → Bool) (x w : Bits) : Bool :=
  let n := firstFrame x
  let es := firstFrame (afterFrame x)
  let qs := firstFrame (afterFrame (afterFrame x))
  let K := afterFrame (afterFrame (afterFrame x))
  let keys := firstFrame w
  let bs := firstFrame (afterFrame w)
  let ds := firstFrame (afterFrame (afterFrame w))
  let Ws := afterFrame (afterFrame (afterFrame w))
  all2 endpointEq [] es keys && nodup keys &&
    allF edgeOk (delimit n ++ keys) es && allF pairBound n qs && decide (0 < decodeNat K) &&
    allF (fun E a => anyF edgeEq (firstFrame a) E) es bs &&
    allF (fun k a => !decide (decodeNat k < decodeNat (afterFrame a))) K bs &&
    (bs.isEmpty ||
      all2 billRaw [] bs (afterFrame bs ++ bitEncode ([((0, 0, 0), 0)] : List Entry))) &&
    allF (fun B p => anyF linked p B) bs ds &&
    all2 (fun F q W => MinimumEquivalentDigraph.walkOkRaw F q W) ds qs Ws


open ResourceConstrainedScheduling (decodeNat_eq_of_decode)

private theorem pairParts {p : Bits} {q : Pair} (h : bitDecode p = some q) :
    decodeNat (firstFrame p) = q.1 ∧ decodeNat (afterFrame p) = q.2 := by
  rcases q with ⟨a, b⟩
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact ⟨decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hb⟩

private theorem edgeParts {p : Bits} {e : Edge} (h : bitDecode p = some e) :
    decodeNat (firstFrame p) = e.1 ∧ decodeNat (firstFrame (afterFrame p)) = e.2.1 ∧
      decodeNat (afterFrame (afterFrame p)) = e.2.2 := by
  rcases e with ⟨a, b, c⟩
  obtain ⟨ha, hr⟩ := decode_pair_fields h
  exact ⟨decodeNat_eq_of_decode ha, pairParts hr⟩

private theorem pairEq_decode {p q : Bits} {a b : Pair}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    pairEqRaw p q = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [pairEqRaw, (pairParts hp).1, (pairParts hp).2, (pairParts hq).1, (pairParts hq).2,
    Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
  exact and_congr eq_comm eq_comm

private theorem decode_cons_tail {α : Type} [BitstringEncoding α] {s : Bits} {as : List α}
    (h : bitDecode s = some as) (a : α) :
    bitDecode (afterFrame s ++ bitEncode [a]) = some (as.tail ++ [a]) := by
  obtain ⟨ps, rfl, hm⟩ := MinimumEquivalentDigraph.list_frames h
  have he : afterFrame (ps.map delimit).flatten ++ bitEncode [a] =
      ((ps.tail ++ [bitEncode a]).map delimit).flatten := by
    cases ps <;> simp [PolyRaw.encode_cons, PolyRaw.encode_nil]
  rw [he]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some]
  have snoc {ps : List Bits} {xs : List α}
      (ht : List.Forall₂ (fun p x => bitDecode p = some x) ps xs) :
      List.Forall₂ (fun p x => bitDecode p = some x) (ps ++ [bitEncode a]) (xs ++ [a]) := by
    induction ht with
    | nil => exact .cons (bitDecode_bitEncode a) .nil
    | cons hp _ ih => exact .cons hp ih
  apply List.mapM_eq_some_iff_forall₂.mpr
  cases hm with
  | nil => exact .cons (bitDecode_bitEncode a) .nil
  | cons _ ht => exact snoc ht

private theorem raw_spec {nodup : Bits → Bool}
    (hnd : ∀ r (ps : List Pair), bitDecode r = some ps → (nodup r = true ↔ ps.Nodup))
    {x w : Bits} {i : PointToPointConnectionInstance} {c : Witness}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    raw nodup x w = true ↔
      c.1 = i.2.1.map ends ∧ WellFormed i ∧ ValidCertificate i c.2 ∧
        ∀ a ∈ c.2.1, a.2 ≤ i.2.2.2 := by
  obtain ⟨n, E, Q, K⟩ := i
  obtain ⟨P, B, D, W⟩ := c
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hx''⟩ := decode_pair_fields hx'
  obtain ⟨hq, hk⟩ := decode_pair_fields hx''
  obtain ⟨hp, hw'⟩ := decode_pair_fields hw
  obtain ⟨hb, hw''⟩ := decode_pair_fields hw'
  obtain ⟨hd, hW⟩ := decode_pair_fields hw''
  have endpoints {e p : Bits} {a : Edge} {b : Pair}
      (he : bitDecode e = some a) (hp : bitDecode p = some b) :
      ∀ z, endpointEq z e p = decide (ends a = b) := by
    intro z
    apply Bool.eq_iff_iff.mpr
    simp [endpointEq, endpointKey, pairEqRaw, ends, (edgeParts he).1, (edgeParts he).2.1,
      (pairParts hp).1, (pairParts hp).2, Prod.ext_iff]
  have pairsMatch := all2_decode he hp (P := endpointEq) (c := [])
    (fun _ _ _ _ h₁ h₂ => endpoints h₁ h₂ _)
  have edgeTest := allF_decode he (P := edgeOk)
    (c := delimit (firstFrame x) ++ firstFrame w)
    (Q := fun e => decide (e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1 ∧
      (e.2.1, e.1) ∉ P)) (by
    intro r a ha
    obtain ⟨h₁, h₂, -⟩ := edgeParts ha
    simp only [edgeOk, arcOkRaw, endpointKey, firstFrame_delimit, afterFrame_delimit,
      h₁, h₂, decodeNat_eq_of_decode hn]
    have key : bitDecode (delimit (firstFrame (afterFrame r)) ++ firstFrame r) =
        some (a.2.1, a.1) := by
      simp only [NatPair.decode_pair_nat, undelimit_delimit, Option.map_some, h₁, h₂]
    rw [anyF_decode hp (fun _ _ h => pairEq_decode key h)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      List.any_eq_false, ne_eq]
    grind)
  have requests := allF_decode hq (P := pairBound) (c := firstFrame x)
    (Q := fun p => decide (p.1 < n ∧ p.2 < n)) (by
      intro _ _ h
      apply Bool.eq_iff_iff.mpr
      simp [pairBound, (pairParts h).1, (pairParts h).2, decodeNat_eq_of_decode hn])
  have itemMem := allF_decode hb (P := fun es a => anyF edgeEq (firstFrame a) es)
    (c := firstFrame (afterFrame x)) (Q := fun a => decide (a.1 ∈ E)) (by
      intro r a ha
      obtain ⟨e, b⟩ := a
      obtain ⟨h₁, -⟩ := decode_pair_fields ha
      rw [anyF_decode he (Q := fun f => decide (e = f)) (by
        intro s f hf
        obtain ⟨h₁', h₂', h₃'⟩ := edgeParts h₁
        obtain ⟨hf₁, hf₂, hf₃⟩ := edgeParts hf
        apply Bool.eq_iff_iff.mpr
        simp [edgeEq, pairEqRaw, h₁', h₂', h₃', hf₁, hf₂, hf₃, Prod.ext_iff]
        grind)]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨f, hf, h⟩ => h.symm ▸ hf, fun h => ⟨e, h, rfl⟩⟩)
  have billLimit := allF_decode hb
    (P := fun k a => !decide (decodeNat k < decodeNat (afterFrame a)))
    (c := afterFrame (afterFrame (afterFrame x))) (Q := fun a => decide (a.2 ≤ K)) (by
      rintro r ⟨e, b⟩ ha
      obtain ⟨-, hn'⟩ := decode_pair_fields ha
      apply Bool.eq_iff_iff.mpr
      simp [decodeNat_eq_of_decode hn', decodeNat_eq_of_decode hk])
  have sums := all2_decode hb (decode_cons_tail hb ((0, 0, 0), 0))
    (P := billRaw) (c := []) (Q := fun a b => decide (billStep a b)) (by
      rintro r s ⟨e, a⟩ ⟨f, b⟩ ha hb
      obtain ⟨he, ha⟩ := decode_pair_fields ha
      obtain ⟨-, hb⟩ := decode_pair_fields hb
      apply Bool.eq_iff_iff.mpr
      refine (decide_eq_true_iff).trans (Iff.trans ?_ decide_eq_true_iff.symm)
      change (decodeNat (afterFrame (afterFrame (firstFrame r))) + decodeNat (afterFrame s) =
        decodeNat (afterFrame r)) ↔ e.2.2 + b = a
      rw [(edgeParts he).2.2, decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hb])
  have arcsMatch := allF_decode hd (P := fun bs p => anyF linked p bs)
    (c := firstFrame (afterFrame w)) (Q := fun p => decide (p ∈ arcs (B.map Prod.fst))) (by
      rintro r ⟨u, v⟩ hr
      rw [anyF_decode hb (Q := fun a => decide (ends a.1 = (u, v) ∨
          ends a.1 = (v, u))) (by
        rintro s ⟨e, cost⟩ hs
        obtain ⟨he, -⟩ := decode_pair_fields hs
        apply Bool.eq_iff_iff.mpr
        simp [linked, endpointEq, endpointKey, pairEqRaw, (edgeParts he).1, (edgeParts he).2.1,
          (pairParts hr).1, (pairParts hr).2, ends, Prod.map, decide_eq_true_eq])]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, decide_eq_true_eq, mem_arcs, List.mem_map]
      constructor
      · rintro ⟨a, ha, h | h⟩
        · exact .inl ⟨_, ⟨a, ha, rfl⟩, h⟩
        · exact .inr ⟨_, ⟨a, ha, rfl⟩, h⟩
      · rintro (⟨e, ⟨a, ha, rfl⟩, he⟩ | ⟨e, ⟨a, ha, rfl⟩, he⟩)
        · exact ⟨a, ha, .inl he⟩
        · exact ⟨a, ha, .inr he⟩)
  have paths := all2_decode hq hW (P := MinimumEquivalentDigraph.walkOkRaw)
    (c := firstFrame (afterFrame (afterFrame w))) (fun _ _ _ _ h₁ h₂ =>
      MinimumEquivalentDigraph.walkOkRaw_eq hd h₁ h₂)
  have hpairs : (E.length = P.length ∧ ∀ p ∈ E.zip P, ends p.1 = p.2) ↔
      P = E.map ends := by
    constructor
    · rintro ⟨hl, h⟩
      apply List.ext_getElem (by simpa using hl.symm)
      intro j hj hj'
      have hzip : j < (E.zip P).length := by simp [hl, hj]
      simpa [List.getElem_zip] using (h _ (List.getElem_mem hzip)).symm
    · rintro rfl
      refine ⟨by simp, fun p hp => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      simp [List.getElem_zip]
  have hempty : (firstFrame (afterFrame w)).isEmpty = B.isEmpty := by
    obtain ⟨ps, hps, hm⟩ := MinimumEquivalentDigraph.list_frames hb
    rw [hps]
    cases hm with
    | nil => rfl
    | @cons p _ _ _ _ _ => cases p <;> rfl
  have hsteps : (B.isEmpty = true ∨ (B.length = B.tail.length + 1 ∧
      ∀ p ∈ B.zip (B.tail ++ [((0, 0, 0), 0)]), billStep p.1 p.2)) ↔
        ∀ p ∈ B.zip (B.tail ++ [((0, 0, 0), 0)]), billStep p.1 p.2 := by
    cases B <;> simp
  have hlimit (h : ∀ a ∈ B, a.2 ≤ K) : (B.headD ((0, 0, 0), 0)).2 ≤ K := by
    cases B with
    | nil => exact Nat.zero_le _
    | cons a bs => exact h a (by simp)
  simp only [raw, pairsMatch, edgeTest, requests, itemMem, billLimit, sums, arcsMatch, paths,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hnd _ _ hp, decodeNat_eq_of_decode hk,
    List.length_append, List.length_singleton, Bool.or_eq_true, hempty, hsteps,
    WellFormed, ValidCertificate, CorrectBill]
  rw [eq_comm (a := Q.length) (b := W.length)]
  constructor
  · intro h
    have hEq := hpairs.mp ⟨by tauto, by tauto⟩
    subst P
    have hl : (B.headD ((0, 0, 0), 0)).2 ≤ K := hlimit (by tauto)
    tauto
  · rintro ⟨rfl, h⟩
    have hEq := hpairs.mpr rfl
    tauto

private theorem poly_raw {nodup : Bits → Bool} (hnodup : IsPolyTime nodup)
    {X W : Bits → Bits} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => raw nodup (X s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have aa := a.comp a
  have af := a.comp f
  have aaf := aa.comp f
  have n := hX.comp f
  have es := hX.comp af
  have qs := hX.comp aaf
  have k := hX.comp (aa.comp a)
  have keys := hW.comp f
  have bs := hW.comp af
  have ds := hW.comp aaf
  have paths := hW.comp (aa.comp a)
  have z := polyConst []
  have eqPair {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
      IsPolyTime (fun s => pairEqRaw (p s) (q s)) :=
    combine Bool.and (polyNatEq (hq.comp f) (hp.comp f)) (polyNatEq (hq.comp a) (hp.comp a))
  have heq := eqPair f a
  have hedge : IsPolyTime fun s => edgeEq (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) af) (eqPair (f.comp a) aa)
  have key {p : Bits → Bits} (hp : IsPolyTime p) : IsPolyTime (fun s => endpointKey (p s)) :=
    polyPack (hp.comp f) (hp.comp af)
  have hkeys := polyAll2 (P := endpointEq) (eqPair aa (key af)) z es keys
  have hcheckE : IsPolyTime fun s => edgeOk (firstFrame s) (afterFrame s) := by
    have h := combine Bool.and
      (combine Bool.and (combine Bool.and (polyNatLt af (f.comp f))
        (polyNatLt aaf (f.comp f))) (polyNotB (polyNatEq af aaf)))
      (polyNotB (polyAnyF heq (polyPack aaf af) (f.comp a)))
    simpa only [edgeOk, arcOkRaw, endpointKey, Function.comp_apply, firstFrame_delimit,
      afterFrame_delimit, Bool.and_assoc] using h
  have hcheckQ := polyAllF (P := pairBound)
    (combine Bool.and (polyNatLt af f) (polyNatLt aa f)) n qs
  have hmem := polyAllF (P := fun E r => anyF edgeEq (firstFrame r) E)
    (polyAnyF hedge af f) es bs
  have hlimit := polyAllF (P := fun K r => !decide (decodeNat K < decodeNat (afterFrame r)))
    (polyNotB (polyNatLt f aa)) k bs
  have hsum := polyAll2 (P := billRaw)
    (ResourceConstrainedScheduling.polyAddEq (af.comp (f.comp aa))
      ((aa.comp a)) (af.comp a))
    z bs (polyAppend (bs.comp a) (polyConst (bitEncode ([((0, 0, 0), 0)] : List Entry))))
  have harc : IsPolyTime fun s => linked (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (eqPair f (key af)) (eqPair (polyPack (f.comp a) (f.comp f)) (key af))
  have harcs := polyAllF (P := fun B p => anyF linked p B) (polyAnyF harc a f) bs ds
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    hkeys (keys.comp hnodup)) (polyAllF hcheckE (polyPack n keys) es)) hcheckQ)
    (polyNatLt z k)) hmem) hlimit) (combine Bool.or (bs.comp polyIsEmpty) hsum)) harcs)
    (polyAll2 MinimumEquivalentDigraph.polyWalkOkRaw ds qs paths)

private def verify (nodup : Bits → Bool) (c : Bits × Bits) : Bool :=
  (bitDecode (α := PointToPointConnectionInstance) c.1).isSome &&
    (bitDecode (α := Witness) c.2).isSome && raw nodup c.1 c.2

private theorem poly_verify {nodup : Bits → Bool} (hnodup : IsPolyTime nodup) :
    IsPolyTime (verify nodup) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hf := polyFirstFrame.comp hu
  have ha := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have he := polyDecodable_prod hn hp
  have hi : PolyDecodable PointToPointConnectionInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list he)
      (polyDecodable_prod (polyDecodable_list hp) hn))
  have hw : PolyDecodable Witness := polyDecodable_prod (polyDecodable_list hp)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod he hn))
      (polyDecodable_prod (polyDecodable_list hp) (polyDecodable_list (polyDecodable_list hn))))
  refine polyFromRaw
    (combine Bool.and (combine Bool.and (hi _ hf) (hw _ ha)) (poly_raw hnodup hf ha)) ?_
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem memNP : pointToPointConnectionDec ∈ NP := by
  obtain ⟨nodup, hpoly, hnodup⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  refine ⟨Polynomial.C 256 * (Polynomial.X + 1) ^ 3, verify nodup, poly_verify hpoly, fun x => ?_⟩
  cases hx : bitDecode (α := PointToPointConnectionInstance) x with
  | none => simp [pointToPointConnectionDec, verify, hx]
  | some i =>
    simp only [pointToPointConnectionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, he, hc, ha, hl⟩ := witness_exists hx hw hf
      exact ⟨bitEncode c, by simpa using hl, by
        simpa [verify, hx, bitDecode_bitEncode] using
          (raw_spec hnodup hx (bitDecode_bitEncode c)).mpr ⟨he, hw, hc, ha⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Witness) w with
      | none => simp [verify, hw] at hv
      | some c =>
        have hr : raw nodup x w = true := by simpa [verify, hx, hw] using hv
        obtain ⟨-, h, hc, -⟩ := (raw_spec hnodup hx hw).mp hr
        exact ⟨h, valid_sound h hc⟩


/-! ### The vertex-cover construction -/

private def terminal (n j : ℕ) : ℕ := n + 1 + j

private def incidence (n : ℕ) (p : Pair) (j : ℕ) : List Edge :=
  [(p.1, terminal n j, 2), (p.2, terminal n j, 2)]

private def atPair (es : List Pair) (j : ℕ) : Pair := es.getD j (0, 0)

private def gadget (n k : ℕ) (es : List Pair) : PointToPointConnectionInstance :=
  (terminal n es.length,
    (List.range n).map (fun v => (v, n, 2)) ++
      (List.range es.length).flatMap (fun j => incidence n (atPair es j) j),
    (List.range es.length).map (fun j => (n, terminal n j)),
    2 * (k + es.length) + 1)

private def OrderedPairs (n : ℕ) (es : List Pair) : Prop :=
  ∀ p ∈ es, p.1 < p.2 ∧ p.2 < n

private theorem atPair_ordered {n : ℕ} {es : List Pair} (h : OrderedPairs n es)
    {j : ℕ} (hj : j < es.length) :
    (atPair es j).1 < (atPair es j).2 ∧ (atPair es j).2 < n := by
  apply h
  simp [atPair, List.getD_eq_getElem?_getD, hj]

private theorem mem_gadget_edge {n k : ℕ} {es : List Pair} {e : Edge} :
    e ∈ (gadget n k es).2.1 ↔
      (∃ v < n, e = (v, n, 2)) ∨
        ∃ j < es.length, e ∈ incidence n (atPair es j) j := by
  simp only [gadget, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
  simp only [eq_comm (a := e)]

private theorem gadget_edge_data {n k : ℕ} {es : List Pair} (h : OrderedPairs n es)
    {e : Edge} (he : e ∈ (gadget n k es).2.1) :
    e.1 < n ∧ n ≤ e.2.1 ∧ e.2.1 < terminal n es.length ∧ weight e = 2 := by
  rcases mem_gadget_edge.mp he with ⟨v, hv, rfl⟩ | ⟨j, hj, hmem⟩
  · exact ⟨hv, le_rfl, by dsimp [terminal]; omega, rfl⟩
  · have ho := atPair_ordered h hj
    simp only [incidence, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> dsimp [weight, terminal] <;> omega

private theorem gadget_wf {n k : ℕ} {es : List Pair} (ho : OrderedPairs n es) :
    WellFormed (gadget n k es) := by
  have incEnds (j : ℕ) :
      (incidence n (atPair es j) j).map ends =
      [((atPair es j).1, terminal n j), ((atPair es j).2, terminal n j)] := rfl
  have incRight (j : ℕ) {p : Pair} (h : p ∈ (incidence n (atPair es j) j).map ends) :
      p.2 = terminal n j := by
    rw [incEnds] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  refine ⟨⟨?_, ?_⟩, ?_, by simp [gadget]⟩
  · change ((gadget n k es).2.1.map ends).Nodup
    simp only [gadget, List.map_append, List.map_map, List.map_flatMap]
    rw [List.nodup_append, List.nodup_flatMap]
    refine ⟨List.nodup_range.map (fun a b h => congrArg Prod.fst h), ⟨?_, ?_⟩, ?_⟩
    · intro j hj
      rw [incEnds]
      have h := atPair_ordered ho (List.mem_range.mp hj)
      simp [ne_of_lt h.1]
    · refine List.nodup_range.imp fun {i j} h p hi hj => h ?_
      have hi' := incRight i hi
      have hj' := incRight j hj
      simp only [terminal] at hi' hj'
      omega
    · rintro p hp q hq rfl
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hq
      have := incRight j hj
      change n = terminal n j at this
      simp only [terminal] at this
      omega
  · intro e he
    obtain ⟨h₁, h₂, h₃, -⟩ := gadget_edge_data ho he
    change e.1 < terminal n es.length ∧ _
    refine ⟨h₁.trans_le (h₂.trans h₃.le), h₃, by omega, ?_⟩
    intro hmem
    obtain ⟨f, hf, heq⟩ := List.mem_map.mp hmem
    have h := (gadget_edge_data ho hf).1
    simp only [Prod.mk.injEq] at heq
    omega
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp hj
    change n < terminal n es.length ∧ terminal n j < terminal n es.length
    unfold terminal
    omega

private theorem gadget_cost {n k : ℕ} {es : List Pair} (ho : OrderedPairs n es)
    {F : List Edge} (hF : F ⊆ (gadget n k es).2.1) :
    cost F = 2 * F.length := by
  unfold cost
  rw [List.map_congr_left (g := Function.const Edge 2)
    (fun e he => (gadget_edge_data ho (hF he)).2.2.2), List.map_const, List.sum_replicate,
    smul_eq_mul, mul_comm]

private theorem edge_reach {n : ℕ} {F : List Edge} {a b : Fin n}
    (hne : a ≠ b) (he : (a.val, b.val, 2) ∈ F) : (graph n F).Reachable a b :=
  (adj_iff.mpr ⟨hne, Or.inl (List.mem_map.mpr ⟨_, he, rfl⟩)⟩).reachable

private theorem gadget_forward {n k : ℕ} {es : List Pair} (ho : OrderedPairs n es)
    {S : Finset (Fin n)} (hs : S.card ≤ k)
    (hc : ∀ j (hj : j < es.length),
      ⟨(atPair es j).1, ((atPair_ordered ho hj).1.trans (atPair_ordered ho hj).2)⟩ ∈ S ∨
      ⟨(atPair es j).2, (atPair_ordered ho hj).2⟩ ∈ S) :
    PointToPointConnectionFeasible (gadget n k es) := by
  classical
  let V := S.image Fin.val
  let chooseVertex (j : ℕ) := if (atPair es j).1 ∈ V then (atPair es j).1 else (atPair es j).2
  let R := (List.range n).filter (· ∈ V)
  let L := (List.range es.length).map (fun j => (chooseVertex j, terminal n j, 2))
  let F := (R.map fun v => (v, n, 2)) ++ L
  have hR (v : ℕ) : v ∈ R ↔ v ∈ V := by
    simp only [R, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine and_iff_right_of_imp fun hv => ?_
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv
    exact u.isLt
  have hsub : F.Sublist (gadget n k es).2.1 := by
    apply (List.filter_sublist.map _).append
    have aux (J : List ℕ) :
        (J.map fun j => (chooseVertex j, terminal n j, 2)).Sublist
          (J.flatMap fun j => incidence n (atPair es j) j) := by
      induction J with
      | nil => simp
      | cons j J ih =>
        apply List.Sublist.append (l₁ := [(chooseVertex j, terminal n j, 2)]) _ ih
        unfold chooseVertex incidence
        split <;> simp
    exact aux _
  refine ⟨F, hsub, ?_, ?_⟩
  · have hVR : R.toFinset = V := by ext v; simp [hR]
    have hl : R.length = S.card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), hVR,
        Finset.card_image_of_injective _ Fin.val_injective]
    change cost F ≤ 2 * (k + es.length) + 1
    rw [gadget_cost ho hsub.subset]
    simp only [F, L, List.length_append, List.length_map, List.length_range, hl]
    omega
  · intro q hq hroot hterm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hj' := List.mem_range.mp hj
    have hchoose : chooseVertex j ∈ V := by
      dsimp only [chooseVertex]
      split
      · assumption
      · rename_i no
        rcases hc j hj' with h | h
        · exact (no (Finset.mem_image.mpr ⟨_, h, rfl⟩)).elim
        · exact Finset.mem_image.mpr ⟨_, h, rfl⟩
    have hv : chooseVertex j < n := by
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hchoose
      exact hv ▸ v.isLt
    let u : Fin (terminal n es.length) := ⟨chooseVertex j, by
      simp only [terminal]
      omega⟩
    have he : (chooseVertex j, n, 2) ∈ F :=
      List.mem_append_left _ (List.mem_map.mpr ⟨_, (hR _).mpr hchoose, rfl⟩)
    have hf : (chooseVertex j, terminal n j, 2) ∈ F :=
      List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩)
    have r₁ : (graph (terminal n es.length) F).Reachable u ⟨n, hroot⟩ :=
      edge_reach (fun h => (Nat.ne_of_lt hv) (congrArg Fin.val h)) he
    have r₂ : (graph (terminal n es.length) F).Reachable u ⟨terminal n j, hterm⟩ :=
      edge_reach (fun h => by have := congrArg Fin.val h; simp [u, terminal] at this; omega) hf
    exact r₁.symm.trans r₂

private theorem edge_count {n : ℕ} (hn : 0 < n) (F : List Edge) :
    (graph n F).edgeSet.ncard ≤ F.length := by
  classical
  let edgeOf (e : Edge) : Sym2 (Fin n) :=
    s(⟨e.1 % n, Nat.mod_lt _ hn⟩, ⟨e.2.1 % n, Nat.mod_lt _ hn⟩)
  have sub : (graph n F).edgeSet ⊆ edgeOf '' (F.toFinset : Set Edge) := by
    intro z
    induction z using Sym2.ind with
    | _ a b =>
      intro hab
      change (graph n F).Adj a b at hab
      rcases (adj_iff.mp hab).2 with hab | hba
      · obtain ⟨e, he, h⟩ := List.mem_map.mp hab
        refine ⟨e, by simpa using he, ?_⟩
        simp only [ends, Prod.map, id_eq, Prod.mk.injEq] at h
        simp [edgeOf, h.1, h.2, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
      · obtain ⟨e, he, h⟩ := List.mem_map.mp hba
        refine ⟨e, by simpa using he, ?_⟩
        simp only [ends, Prod.map, id_eq, Prod.mk.injEq] at h
        rw [Sym2.eq_swap]
        simp [edgeOf, h.1, h.2, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le (Set.toFinite _)).trans
    (by rw [Set.ncard_coe_finset]; exact List.toFinset_card_le F))

private theorem component_count {n : ℕ} (F : List Edge) (r : Fin n) :
    ((graph n F).connectedComponentMk r).supp.ncard ≤ F.length + 1 := by
  classical
  let G := graph n F
  let C := G.connectedComponentMk r
  let H := G.induce C.supp
  let e : C.supp ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : H.map e ≤ G := SimpleGraph.map_le_iff_le_comap.mpr le_rfl
  have hcard := Finset.card_le_card (SimpleGraph.edgeFinset_mono hmap)
  rw [SimpleGraph.card_edgeFinset_map] at hcard
  have hh : H.Connected := C.connected_toSimpleGraph
  have hb := hh.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card'] at hb
  change C.supp.ncard ≤ _
  have hg := edge_count (Nat.zero_lt_of_lt r.isLt) F
  rw [Set.ncard_eq_toFinset_card'] at hg
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hb
  rw [Set.ncard_eq_toFinset_card']
  exact hb.trans (Nat.add_le_add_right (hcard.trans hg) 1)

private theorem gadget_backward {n k : ℕ} {es : List Pair} (ho : OrderedPairs n es)
    (hf : PointToPointConnectionFeasible (gadget n k es)) :
    ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ j (hj : j < es.length),
      ⟨(atPair es j).1, ((atPair_ordered ho hj).1.trans (atPair_ordered ho hj).2)⟩ ∈ S ∨
      ⟨(atPair es j).2, (atPair_ordered ho hj).2⟩ ∈ S := by
  classical
  obtain ⟨F, hF, hcost, hreach⟩ := hf
  let N := terminal n es.length
  let r : Fin N := ⟨n, by dsimp [N, terminal]; omega⟩
  let t (j : Fin es.length) : Fin N := ⟨terminal n j, by
    simp [N, terminal]⟩
  let incl : Fin n ↪ Fin N := ⟨fun v => ⟨v.val, v.isLt.trans r.isLt⟩,
    fun _ _ hh => Fin.ext (congrArg (Fin.val (n := N)) hh)⟩
  let G := graph N F
  let C := G.connectedComponentMk r
  let S := (Finset.univ : Finset (Fin n)).filter (fun v => incl v ∈ C.supp)
  have ht (j : Fin es.length) : G.Reachable r (t j) := by
    exact hreach (n, terminal n j) (List.mem_map.mpr ⟨j, List.mem_range.mpr j.isLt, rfl⟩) _ _
  have inComp (v : Fin N) : v ∈ C.supp ↔ G.Reachable r v := by
    simp only [C, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]
  have hsize : S.card + es.length + 1 ≤ C.supp.ncard := by
    let A := S.map incl
    let T := (Finset.univ : Finset (Fin es.length)).image t
    have t_inj : Function.Injective t := by
      intro a b h
      apply Fin.ext
      have := congrArg Fin.val h
      dsimp [t, terminal] at this
      omega
    have hAT : Disjoint A T := by
      refine Finset.disjoint_left.mpr fun v hv ht' => ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨j, -, hh⟩ := Finset.mem_image.mp ht'
      have hval : terminal n j = a.val := congrArg Fin.val hh
      have := a.isLt
      simp only [terminal] at hval
      omega
    have hroot : r ∉ A ∪ T := by
      intro hr
      rcases Finset.mem_union.mp hr with hr | hr
      · obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hr
        exact (Nat.ne_of_lt a.isLt) (congrArg Fin.val ha)
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hr
        have h : terminal n j = n := congrArg Fin.val hj
        simp only [terminal] at h
        omega
    have hsub : insert r (A ∪ T) ⊆ C.supp.toFinset := by
      intro v hv
      rw [Set.mem_toFinset]
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (inComp r).mpr .rfl
      · rcases Finset.mem_union.mp hv with ha | hj
        · obtain ⟨a, haS, rfl⟩ := Finset.mem_map.mp (show v ∈ S.map incl from ha)
          exact (Finset.mem_filter.mp haS).2
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hj
          exact (inComp _).mpr (ht j)
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hroot, Finset.card_union_of_disjoint hAT,
      Finset.card_map, Finset.card_image_of_injective _ t_inj, Finset.card_univ,
      Fintype.card_fin, ← Set.ncard_eq_toFinset_card'] at hcard
  have hbudget : F.length ≤ k + es.length := by
    change cost F ≤ 2 * (k + es.length) + 1 at hcost
    rw [gadget_cost ho hF.subset] at hcost
    omega
  have hs := hsize.trans (component_count F r)
  refine ⟨S, by omega, fun j hj => ?_⟩
  let z := t ⟨j, hj⟩
  have hz : z ≠ r := by
    intro h
    have hval : terminal n j = n := congrArg Fin.val h
    simp only [terminal] at hval
    omega
  obtain ⟨w⟩ := (ht ⟨j, hj⟩).symm
  have hadj := w.adj_snd (SimpleGraph.Walk.not_nil_of_ne hz)
  have hreach' : G.Reachable r w.snd := (ht ⟨j, hj⟩).trans hadj.reachable
  have hsource (u : Fin N) (hu : (z.val, u.val) ∈ F.map ends) : False := by
    obtain ⟨e, he, h⟩ := List.mem_map.mp hu
    have hv := (gadget_edge_data ho (hF.subset he)).1
    have heq : e.1 = terminal n j := congrArg Prod.fst h
    simp only [terminal] at heq
    omega
  rcases (adj_iff.mp hadj).2 with ha | ha
  · exact (hsource _ ha).elim
  · obtain ⟨e, he, h⟩ := List.mem_map.mp ha
    have he₂ : e.2.1 = terminal n j := congrArg Prod.snd h
    rcases mem_gadget_edge.mp (hF.subset he) with ⟨v, hv, rfl⟩ | ⟨i, hi, hm⟩
    · simp only [terminal] at he₂
      omega
    · simp only [incidence, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · have hij : i = j := by simp only [terminal] at he₂; omega
        subst i
        left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inComp _).mpr ?_⟩
        have hb := atPair_ordered ho hj
        have heq : incl ⟨(atPair es j).1, hb.1.trans hb.2⟩ = w.snd :=
          Fin.ext (congrArg Prod.fst h)
        exact heq ▸ hreach'
      · have hij : i = j := by simp only [terminal] at he₂; omega
        subst i
        right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inComp _).mpr ?_⟩
        have heq : incl ⟨(atPair es j).2, (atPair_ordered ho hj).2⟩ = w.snd :=
          Fin.ext (congrArg Prod.fst h)
        exact heq ▸ hreach'


open Cslib.Complexity.Karp
  (pairs pairs_nodup mem_pairs adjBits adjBits_eq_getElem adjBits_comm toGraph
    encodeKG decodeKG vertexCoverDec)
open Cslib.CookLevin (readUnaryLength PolyManyOneRed)

private def active (n : ℕ) (bits : Bits) : List Pair :=
  ((pairs n).zip bits).flatMap fun p => if p.2 then [p.1] else []

private theorem mem_active {n : ℕ} {bits : Bits} {p : Pair} :
    p ∈ active n bits ↔ (p, true) ∈ (pairs n).zip bits := by
  simp only [active, List.mem_flatMap]
  constructor
  · rintro ⟨⟨q, b⟩, h, hp⟩
    cases b <;> simp_all
  · exact fun h => ⟨(p, true), h, by simp⟩

private theorem active_ordered (n : ℕ) (bits : Bits) : OrderedPairs n (active n bits) := by
  rintro ⟨a, b⟩ h
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem (mem_active.mp h)
  rw [List.getElem_zip] at he
  have hj' : j < (pairs n).length := by
    have h := hj
    simp only [List.length_zip, Nat.lt_min] at h
    exact h.1
  have he' : (pairs n)[j] = (a, b) := congrArg Prod.fst he
  exact mem_pairs.mp (he' ▸ List.getElem_mem hj')

private theorem active_adj {n : ℕ} {bits : Bits} {a b : ℕ}
    (hlen : bits.length = (pairs n).length) (hab : a < b) (hb : b < n) :
    (a, b) ∈ active n bits ↔ adjBits n bits a b = true := by
  let j := (pairs n).idxOf (a, b)
  have hj : j < (pairs n).length := List.idxOf_lt_length_of_mem (mem_pairs.mpr ⟨hab, hb⟩)
  have hkey : (pairs n)[j] = (a, b) := List.getElem_idxOf hj
  rw [mem_active, adjBits_eq_getElem hlen hab hb]
  constructor
  · intro hm
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    rw [List.getElem_zip] at he
    have hij := (pairs_nodup n).getElem_inj_iff.mp ((congrArg Prod.fst he).trans hkey.symm)
    subst i
    exact congrArg Prod.snd he
  · intro h
    have hzip : j < ((pairs n).zip bits).length := by simp [hlen, hj]
    have hz := List.getElem_mem hzip
    rw [List.getElem_zip, hkey, h] at hz
    exact hz

private theorem cover_iff_gadget {n k : ℕ} {bits : Bits}
    (hkn : k ≤ n) (hlen : bits.length = (pairs n).length) :
    (∃ S : Finset (Fin n), S.card = k ∧ (toGraph n bits).IsVertexCover (S : Set (Fin n))) ↔
      PointToPointConnectionFeasible (gadget n k (active n bits)) := by
  let es := active n bits
  have ho : OrderedPairs n es := active_ordered n bits
  have mu (j : ℕ) (hj : j < es.length) : atPair es j ∈ es := by
    simp [atPair, List.getD_eq_getElem?_getD, hj]
  constructor
  · rintro ⟨S, hS, hcover⟩
    apply gadget_forward ho hS.le
    intro j hj
    have ⟨hab, hb⟩ := ho _ (mu j hj)
    have hadj := (active_adj hlen hab hb).mp (mu j hj)
    apply hcover
    exact ⟨fun h => (ne_of_lt hab) (congrArg Fin.val h), hadj⟩
  · intro h
    obtain ⟨S, hS, hcover⟩ := gadget_backward ho h
    obtain ⟨U, hSU, hU⟩ := Finset.exists_superset_card_eq hS (by simpa using hkn)
    refine ⟨U, hU, ?_⟩
    have ordered {a b : Fin n} (hab : a.val < b.val) (hadj : (toGraph n bits).Adj a b) :
        a ∈ U ∨ b ∈ U := by
      have hm : (a.val, b.val) ∈ es := (active_adj hlen hab b.isLt).mpr hadj.2
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
      have hpair : atPair es j = (a.val, b.val) := by
        simpa [atPair, List.getD_eq_getElem?_getD, hj] using he
      have hord := ho _ (mu j hj)
      rcases hcover j hj with hu | hu
      · left
        have heq : (⟨(atPair es j).1, hord.1.trans hord.2⟩ : Fin n) = a :=
          Fin.ext (congrArg Prod.fst hpair)
        exact hSU (heq ▸ hu)
      · right
        have heq : (⟨(atPair es j).2, hord.2⟩ : Fin n) = b :=
          Fin.ext (congrArg Prod.snd hpair)
        exact hSU (heq ▸ hu)
    intro a b hadj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj.ne) with hab | hba
    · exact ordered hab hadj
    · exact (ordered hba hadj.symm).symm

/-! ### Polynomial-time construction on bitstrings -/

open PolyRaw in
private theorem poly_pairs : PolyRaw (fun u : Bits => pairs u.length) := by
  have hJ : PolyRaw (fun p : Bits × ℕ => List.range p.1.length) := fst.comp rangeLength
  have hN : PolyRaw (fun p : (Bits × ℕ) × ℕ => p.1.1.length) :=
    (fst.comp fst).comp length
  have hI : PolyRaw (fun p : (Bits × ℕ) × ℕ => p.1.2) := fst.comp snd
  have hD := PolyRaw.natSub hN (PolyRaw.snd.comp PolyRaw.succ)
  let row (u : Bits) (i : ℕ) := (List.range u.length).flatMap fun j =>
    let d := u.length - (j + 1)
    if decide (i < d) then [(i, d)] else []
  have hr : PolyRaw (fun p : Bits × ℕ => row p.1 p.2) :=
    PolyRaw.listFlatMap (f := fun p j => if decide (p.2 < p.1.length - (j + 1))
      then [(p.2, p.1.length - (j + 1))] else []) hJ
      (PolyRaw.ite ((PolyRaw.pair hI hD).comp PolyRaw.natLt)
        (PolyRaw.singleton (PolyRaw.pair hI hD)) PolyRaw.nil)
  refine (PolyRaw.listFlatMap (f := row) PolyRaw.rangeLength hr).congr fun u => ?_
  have hrev : ((List.range u.length).map fun j => u.length - (j + 1)) =
      (List.range u.length).reverse := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp [List.getElem_reverse, Nat.sub_sub, Nat.add_comm]
  unfold pairs
  apply List.flatMap_congr
  intro i hi
  unfold row
  rw [← hrev]
  generalize (List.range u.length) = J
  induction J with
  | nil => rfl
  | cons j J ih =>
    simp only [List.flatMap_cons, List.map_cons, List.filter_cons]
    split <;> simp_all

private abbrev CoverInput := Bits × Bits × Bits

open PolyRaw in
private theorem poly_active : PolyRaw (fun p : CoverInput => active p.2.1.length p.2.2) := by
  exact listFlatMap ((pair (snd_fst.comp poly_pairs) snd_snd).comp zip)
    (ite snd_snd (singleton (snd.comp fst)) nil)

set_option maxHeartbeats 1200000 in
-- Elaborating the composed list maps for root edges and incidence edges exceeds the default.
private theorem poly_gadget :
    PolyRaw (fun p : CoverInput => gadget p.2.1.length p.1.length (active p.2.1.length p.2.2)) := by
  have hN : PolyRaw (fun s : CoverInput => s.2.1.length) := PolyRaw.snd_fst.comp PolyRaw.length
  have hK : PolyRaw (fun s : CoverInput => s.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hM := poly_active.comp PolyRaw.length
  have hR : PolyRaw (fun s : CoverInput => List.range s.2.1.length) :=
    PolyRaw.snd_fst.comp PolyRaw.rangeLength
  have hJ := poly_active.comp PolyRaw.rangeLength
  have ht {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun s => terminal (f s) (g s)) :=
    PolyRaw.natAdd (hf.comp PolyRaw.succ) hg
  have hr : PolyRaw (fun s : CoverInput × ℕ => (s.2, s.1.2.1.length, 2)) :=
    PolyRaw.pair PolyRaw.snd (PolyRaw.pair (PolyRaw.fst.comp hN) (PolyRaw.const 2))
  have hroot := PolyRaw.listMap (f := fun p v => (v, p.2.1.length, 2)) hR hr
  have hq : PolyRaw (fun s : CoverInput × ℕ => (s.1.2.1.length, terminal s.1.2.1.length s.2)) :=
    PolyRaw.pair (PolyRaw.fst.comp hN) (ht (PolyRaw.fst.comp hN) PolyRaw.snd)
  have hi : PolyRaw (fun s : CoverInput × Pair × ℕ =>
      incidence s.1.2.1.length s.2.1 s.2.2) := by
    have hn := (PolyRaw.fst : PolyRaw (fun s : CoverInput × Pair × ℕ => s.1)).comp hN
    have hend := PolyRaw.pair (ht hn PolyRaw.snd_snd) (PolyRaw.const 2)
    exact PolyRaw.cons (PolyRaw.pair (PolyRaw.snd_fst.comp PolyRaw.fst) hend)
      (PolyRaw.singleton (PolyRaw.pair (PolyRaw.snd_fst.comp PolyRaw.snd) hend))
  have hin := PolyRaw.listFlatMapIdx
    (f := fun p ej => incidence p.2.1.length ej.1 ej.2) poly_active hi
  have hb := (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.natAdd hK hM)).comp PolyRaw.succ
  have hdem := PolyRaw.listMap (f := fun p j => (p.2.1.length, terminal p.2.1.length j)) hJ hq
  refine (PolyRaw.pair (ht hN hM) (PolyRaw.pair (PolyRaw.append hroot hin)
    (PolyRaw.pair hdem hb))).congr fun p => ?_
  let es := active p.2.1.length p.2.2
  have he : es.zipIdx = (List.range es.length).map (fun j => (atPair es j, j)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      have hil : i < es.length := by simpa using hi
      simp [List.getElem_zipIdx, atPair, List.getD_eq_getElem?_getD, hil]
  change (_, _ ++ es.zipIdx.flatMap _, _, _) = gadget _ _ es
  rw [he]
  simp [es, gadget, List.flatMap_map]

private def bad : PointToPointConnectionInstance := (0, [], [], 0)

private theorem bad_rejected : pointToPointConnectionDec (bitEncode bad) = false := by
  simp [pointToPointConnectionDec, bitDecode_bitEncode, bad, WellFormed]

private def validCover (p : CoverInput) : Bool :=
  !decide (p.2.1.length < p.1.length) && decide (p.2.2.length = (pairs p.2.1.length).length)

private def payload (p : CoverInput) : PointToPointConnectionInstance :=
  if validCover p then gadget p.2.1.length p.1.length (active p.2.1.length p.2.2) else bad

private theorem poly_payload : IsPolyTime payload := by
  have hn : PolyRaw (fun p : CoverInput => p.2.1.length) :=
    PolyRaw.snd_fst.comp PolyRaw.length
  have hk : PolyRaw (fun p : CoverInput => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hB : PolyRaw (fun p : CoverInput => p.2.2.length) := PolyRaw.snd_snd.comp PolyRaw.length
  have hP : PolyRaw (fun p : CoverInput => (pairs p.2.1.length).length) :=
    (PolyRaw.snd_fst.comp poly_pairs).comp PolyRaw.length
  have hp : PolyRaw validCover := PolyRaw.boolOp (fun a b => !a && b)
    ((PolyRaw.pair hn hk).comp PolyRaw.natLt) ((PolyRaw.pair hB hP).comp PolyRaw.natEq)
  exact (PolyRaw.ite hp poly_gadget (PolyRaw.const bad)).isPolyTime

private def unaryPrefix : Bits → Bits :=
  scan (fun q b => (q && b, if q && b then [false] else [])) (fun _ => []) true

private def unaryTail : Bits → Bits :=
  scan (fun past b => (past || !b, if past then [b] else [])) (fun _ => []) false

private def separator : Bits → Bool :=
  fun s => (scan (fun q b => (q && b, [])) (fun q => [!q]) true s).headD false

private theorem unary_prefix (k : ℕ) (r : Bits) :
    unaryPrefix (List.replicate k true ++ false :: r) = List.replicate k false ∧
      unaryTail (List.replicate k true ++ false :: r) = r ∧
      separator (List.replicate k true ++ false :: r) = true := by
  have p (s : Bits) : scan (fun q b => (q && b, if q && b then [false] else []))
      (fun _ => []) false s = [] := by
    induction s <;> simp_all [scan]
  have t (s : Bits) : scan (fun past b => (past || !b, if past then [b] else []))
      (fun _ => []) true s = s := by
    induction s <;> simp_all [scan]
  have z (s : Bits) : scan (fun q b => (q && b, []))
      (fun q => [!q]) false s = [true] := by
    induction s <;> simp_all [scan]
  induction k with
  | zero => exact ⟨p r, t r, congrArg (fun s : Bits => s.headD false) (z r)⟩
  | succ k ih =>
    simpa [unaryPrefix, unaryTail, separator, List.replicate_succ, scan] using ih

private theorem separator_iff (s : Bits) : separator s = true ↔ (readUnaryLength s).isSome := by
  have z (s : Bits) : scan (fun q b => (q && b, []))
      (fun q => [!q]) false s = [true] := by
    induction s <;> simp_all [scan]
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a
    · simp [separator, scan, readUnaryLength, z]
    · simpa [separator, scan, readUnaryLength] using ih

private def coverFields (s : Bits) : CoverInput :=
  (unaryPrefix s, unaryPrefix (unaryTail s), unaryTail (unaryTail s))

private def reduction (s : Bits) : Bits :=
  bitEncode (if separator s && separator (unaryTail s) then payload (coverFields s) else bad)

private theorem poly_reduction : IsPolyTime reduction := by
  have hp : IsPolyTime unaryPrefix := polyScan _ _ _
  have ht : IsPolyTime unaryTail := polyScan _ _ _
  have hs : IsPolyTime separator := polyHead (polyScan _ _ _)
  have hf : IsPolyTime coverFields := polyDecode
    (polyPack (hp.comp polyEncode) (polyPack ((ht.comp hp).comp polyEncode)
      ((ht.comp ht).comp polyEncode)))
  unfold reduction
  simp_rw [apply_ite bitEncode]
  exact polyIte (combine Bool.and hs (ht.comp hs))
    ((hf.comp poly_payload).comp polyEncode)
    (polyConst _)

private theorem reduction_correct (s : Bits) :
    vertexCoverDec s = pointToPointConnectionDec (reduction s) := by
  cases h : decodeKG s with
  | none =>
    rw [vertexCoverDec, Cslib.Complexity.Karp.kgDec_of_decodeKG_eq_none h]
    have invalid : (separator s && separator (unaryTail s)) = false := by
      rw [Bool.eq_false_iff]
      intro hh
      simp only [Bool.and_eq_true] at hh
      obtain ⟨hk, hn⟩ := hh
      obtain ⟨⟨k, r⟩, hr⟩ := Option.isSome_iff_exists.mp ((separator_iff _).mp hk)
      have he := (Cslib.CookLevin.readUnaryLength_eq_some_iff _ _ _).mp hr
      rw [he, (unary_prefix k r).2.1] at hn
      have hn' := (separator_iff _).mp hn
      simp only [decodeKG, hr] at h
      cases h' : readUnaryLength r <;> simp_all
    simp only [reduction, invalid, Bool.false_eq_true, ite_false, bad_rejected]
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    obtain rfl := Cslib.Complexity.Karp.decodeKG_eq_some_iff.mp h
    have hk := unary_prefix k (List.replicate n true ++ false :: bits)
    have hn := unary_prefix n bits
    have r : reduction (encodeKG k n bits) = bitEncode
        (payload (List.replicate k false, List.replicate n false, bits)) := by
      simp [reduction, coverFields, encodeKG, hk.1, hk.2.1, hk.2.2, hn.1, hn.2.1, hn.2.2]
    rw [r, Bool.eq_iff_iff, vertexCoverDec, Cslib.Complexity.Karp.kgDec_encodeKG_eq_true]
    by_cases hkn : k ≤ n
    · by_cases hl : bits.length = (pairs n).length
      · simp only [hl, true_and, payload, validCover, List.length_replicate, Nat.not_lt.mpr hkn,
          decide_false, Bool.not_false, decide_true, Bool.and_self, ↓reduceIte,
          pointToPointConnectionDec, bitDecode_bitEncode, decide_eq_true_eq]
        exact (cover_iff_gadget hkn hl).trans
          (and_iff_right (gadget_wf (active_ordered n bits))).symm
      · simp [payload, validCover, hl, bad_rejected]
    · have hlt : n < k := Nat.lt_of_not_ge hkn
      simp only [payload, validCover, List.length_replicate, hlt, decide_true, Bool.not_true,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, bad_rejected]
      rw [iff_false]
      rintro ⟨-, S, hS, -⟩
      exact hkn (hS ▸ (by simpa using Finset.card_le_univ S : S.card ≤ n))

/-- **POINT-TO-POINT CONNECTION is NP-complete.** Source: Crescenzi and Kann, MINIMUM
POINT-TO-POINT CONNECTION; Li, McCormick and Simchi-Levi (1992). -/
public theorem pointToPointConnection_npComplete :
    pointToPointConnectionDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pointToPointConnectionDec
    := by
  refine ⟨memNP, ?_⟩
  exact Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.Karp.vertexCoverDec_npHard
    ⟨reduction, poly_reduction, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PointToPointConnection
