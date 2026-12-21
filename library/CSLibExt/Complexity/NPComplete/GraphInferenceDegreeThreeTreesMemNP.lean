/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.Color
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3 belongs to NP

The certificate gives the directed steps of the walk, not the colors: two steps on the same
unordered pair must have the same color in the input. An edge list of length `m - 1` covers the
steps, and a table with one row per vertex lists at most three neighbors covering its incident
steps. The graph is built from the steps alone. The walk visits every vertex, so connectivity
forces the edge bound to be tight and the graph to be a tree. Neither cover needs a uniqueness
check. The final vertex is recorded separately, including for a walk with no steps.

All loops range over frames of the input or certificate, never over a binary integer's value.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le touches)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Step := ℕ × ℕ
private abbrev Row := ℕ × List ℕ
private abbrev Certificate := ℕ × ℕ × List Step × List Row × List Step

private def edge (e : Step) : Sym2 ℕ := s(e.1, e.2)

/-- The vertex is visited, and its list covers all the neighbors used by the walk. -/
private def RowOK (b : ℕ) (W : List Step) (r : Row) : Prop :=
  r.2.length ≤ 3 ∧ (r.1 = b ∨ ∃ e ∈ W, touches r.1 e = true) ∧
    ∀ e ∈ W, (e.1 = r.1 → e.2 ∈ r.2) ∧ (e.2 = r.1 → e.1 ∈ r.2)

/-- Walk steps and the input word agree on the color of each undirected edge. -/
private def Consistent (W : List Step) (X : List ℕ) : Prop :=
  W.length = X.length ∧ ∀ p ∈ W.zip X, ∀ q ∈ W.zip X, edge p.1 = edge q.1 → p.2 = q.2

/-- The decoded checks: vertex count `m`, endpoint `b`, edge cover `T`, rows `R` and steps `W`. -/
private def Pass (X : List ℕ) (K m b : ℕ) (T : List Step) (R : List Row) (W : List Step) : Prop :=
  0 < K ∧ b < m ∧ T.length + 1 = m ∧ T.length ≤ K ∧ R.length = m ∧
    ascending Prod.fst R (m, []) = true ∧ (∀ r ∈ R, RowOK b W r) ∧
    (∀ e ∈ W, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 ∧ ∃ f ∈ T, edge e = edge f) ∧
    (W ++ [(b, 0)]).IsChain (fun e f : Step => e.2 = f.1) ∧ Consistent W X

private theorem consistent_iff {W : List Step} {X : List ℕ} :
    Consistent W X ↔ ∃ c : Sym2 ℕ → ℕ, (W.map edge).map c = X := by
  classical
  constructor
  · rintro ⟨hl, h⟩
    let P (s : Sym2 ℕ) (k : ℕ) := ∃ e, (e, k) ∈ W.zip X ∧ edge e = s
    let c (s : Sym2 ℕ) := if hs : ∃ k, P s k then hs.choose else 0
    refine ⟨c, ?_⟩
    rw [List.map_map, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
    refine ⟨hl, fun {e k} he => ?_⟩
    have hs : ∃ j, P (edge e) j := ⟨k, e, he, rfl⟩
    obtain ⟨f, hf, hfe⟩ := hs.choose_spec
    simpa only [Function.comp_apply, c, dite_eq_left hs] using h _ hf _ he hfe
  · rintro ⟨c, rfl⟩
    have hc : ∀ p ∈ W.zip ((W.map edge).map c), c (edge p.1) = p.2 := by
      intro p hp
      have h : List.Forall₂ (fun e k => c (edge e) = k) W ((W.map edge).map c) := by
        rw [← List.forall₂_map_left_iff (f := fun e => c (edge e)) (R := Eq),
          List.forall₂_eq_eq_eq, List.map_map]
        rfl
      exact (List.forall₂_iff_zip.mp h).2 hp
    exact ⟨by simp, fun p hp q hq he => (hc p hp).symm.trans ((congrArg c he).trans (hc q hq))⟩

/-- Join consecutive steps, ending at `b`. The extra pair supplies only its first coordinate. -/
private theorem realize {m : ℕ} {G : SimpleGraph (Fin m)} (b : Fin m) (W : List Step)
    (hstep : ∀ e ∈ W, ∃ u v : Fin m, G.Adj u v ∧ e = (u.val, v.val))
    (hchain : (W ++ [(b.val, 0)]).IsChain (fun e f : Step => e.2 = f.1)) :
    ∃ a : Fin m, ∃ w : G.Walk a b, a.val = (W.headD (b.val, 0)).1 ∧
      w.edges.map (Sym2.map Fin.val) = W.map edge := by
  induction W with
  | nil => exact ⟨b, .nil, rfl, rfl⟩
  | cons e W ih =>
    obtain ⟨u, v, huv, rfl⟩ := hstep e (by simp)
    have hj : v.val = (W.headD (b.val, 0)).1 ∧
        (W ++ [(b.val, 0)]).IsChain (fun e f : Step => e.2 = f.1) := by
      cases W <;> exact List.isChain_cons_cons.mp hchain
    obtain ⟨a, w, ha, hw⟩ := ih (fun f hf => hstep f (List.mem_cons_of_mem _ hf)) hj.2
    have : v = a := Fin.ext (hj.1.trans ha.symm)
    subst a
    exact ⟨u, .cons huv w, rfl, by simp [hw, edge]⟩

/-- All edges in the graph of the steps occur in the mapped edge list. -/
private theorem covers {m : ℕ} {W : List Step} {e : Sym2 (Fin m)}
    (he : e ∈ (edgeGraph m W).edgeSet) : Sym2.map Fin.val e ∈ W.map edge := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj] at he
    rcases he.2 with h | h
    · exact List.mem_map.mpr ⟨_, h, rfl⟩
    · exact List.mem_map.mpr ⟨_, h, Sym2.eq_swap⟩

private theorem sound {X : List ℕ} {K m b : ℕ} {T W : List Step} {R : List Row}
    (h : Pass X K m b T R W) : WellFormed (X, K) ∧ GraphInferenceFeasible (X, K) := by
  classical
  obtain ⟨hK, hb, hT, hTK, hR, ha, hr, hs, hchain, hc⟩ := h
  let G := edgeGraph m W
  let z : Fin m := ⟨b, hb⟩
  have inst : Nonempty (Fin m) := ⟨z⟩
  have hstep : ∀ e ∈ W, ∃ u v : Fin m, G.Adj u v ∧ e = (u.val, v.val) := by
    intro e he
    obtain ⟨hu, hv, hn, -⟩ := hs e he
    refine ⟨⟨e.1, hu⟩, ⟨e.2, hv⟩, ?_, rfl⟩
    rw [show G = edgeGraph m W from rfl, edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => hn (congrArg Fin.val h), Or.inl he⟩
  obtain ⟨a, w, -, hw⟩ := realize z W hstep hchain
  have hrow : ∀ v : Fin m, ∃ L, RowOK b W (v.val, L) := by
    intro v
    obtain ⟨-, hp, hl⟩ := ascending_iff.mp ha
    have hm := mem_of_pairwise hp (List.forall_mem_map.mpr hl) (by simp [hR]) v.isLt
    obtain ⟨⟨u, L⟩, hu, he⟩ := List.mem_map.mp hm
    change u = v.val at he
    subst u
    exact ⟨L, hr _ hu⟩
  have hall : ∀ e ∈ G.edgeSet, e ∈ w.edges := by
    intro e he
    have hm := covers he
    rw [← hw] at hm
    obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hm
    exact Sym2.map.injective Fin.val_injective hfe ▸ hf
  have hconn : G.Connected := by
    have reach : ∀ v : Fin m, G.Reachable v z := by
      intro v
      obtain ⟨L, -, hv, -⟩ := hrow v
      rcases hv with hv | ⟨e, he, ht⟩
      · exact (show v = z from Fin.ext hv) ▸ SimpleGraph.Reachable.rfl
      obtain ⟨p, q, hpq, rfl⟩ := hstep e he
      have hmem := hall s(p, q) ((G.mem_edgeSet).mpr hpq)
      simp only [touches, Bool.or_eq_true, decide_eq_true_eq] at ht
      rcases ht with h | h
      · exact ⟨w.dropUntil v (Fin.ext h ▸ w.fst_mem_support_of_mem_edges hmem)⟩
      · exact ⟨w.dropUntil v (Fin.ext h ▸ w.snd_mem_support_of_mem_edges hmem)⟩
    exact ⟨fun u v => (reach u).trans (reach v).symm⟩
  have hcard : G.edgeSet.ncard ≤ T.length := by
    rw [← Set.ncard_image_of_injective G.edgeSet (Sym2.map.injective Fin.val_injective)]
    have hsub : Sym2.map Fin.val '' G.edgeSet ⊆ ↑(T.map edge).toFinset := by
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨p, hp, hp'⟩ := List.mem_map.mp (covers he)
      obtain ⟨f, hf, hf'⟩ := (hs p hp).2.2.2
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hf, hf'.symm.trans hp'⟩)
    refine (Set.ncard_le_ncard hsub).trans ?_
    rw [Set.ncard_coe_finset]
    simpa only [List.length_map] using (T.map edge).toFinset_card_le
  have htree : G.IsTree := by
    refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, le_antisymm ?_
      hconn.card_vert_le_card_edgeSet_add_one⟩
    rw [Nat.card_fin]
    exact (Nat.add_le_add_right hcard 1).trans_eq hT
  obtain ⟨c, hcolor⟩ := consistent_iff.mp hc
  refine ⟨hK, m, G, c ∘ Sym2.map Fin.val, htree, ?_, hcard.trans hTK, a, z, w, hall, ?_⟩
  · intro v
    obtain ⟨L, hlen, -, hneigh⟩ := hrow v
    have hsub : (G.neighborFinset v).map Fin.valEmbedding ⊆ L.toFinset := by
      intro k hk
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hk
      rw [SimpleGraph.mem_neighborFinset, show G = edgeGraph m W from rfl,
        edgeGraph, SimpleGraph.fromRel_adj] at hu
      apply List.mem_toFinset.mpr
      rcases hu.2 with h | h
      · exact (hneigh _ h).1 rfl
      · exact (hneigh _ h).2 rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding]
    exact (Finset.card_le_card hsub).trans (L.toFinset_card_le.trans hlen)
  · rw [← List.map_map, hw, hcolor]

/-! ### Extracting a short certificate -/

private def steps {m : ℕ} {G : SimpleGraph (Fin m)} {a b : Fin m} (w : G.Walk a b) : List Step :=
  w.darts.map fun d => (d.fst.val, d.snd.val)

private theorem steps_chain {m : ℕ} {G : SimpleGraph (Fin m)} {a b : Fin m} (w : G.Walk a b) :
    (steps w ++ [(b.val, 0)]).IsChain (fun e f : Step => e.2 = f.1) := by
  induction w with
  | nil => exact List.isChain_singleton _
  | cons h w ih =>
    cases w <;> exact List.isChain_cons_cons.mpr ⟨rfl, ih⟩

private theorem short {x : List Bool} {X : List ℕ} {K m b : ℕ} {T W : List Step} {R : List Row}
    (hx : bitDecode x = some (X, K)) (hb : b < m) (ht : T.length + 1 = m)
    (hm : m ≤ X.length + 1) (hl : W.length = X.length) (hr : R.length = m)
    (hT : ∀ e ∈ T, e.1 < m ∧ e.2 < m) (hW : ∀ e ∈ W, e.1 < m ∧ e.2 < m)
    (hR : ∀ r ∈ R, r.1 < m ∧ r.2.length ≤ 3 ∧ ∀ n ∈ r.2, n < m) :
    (bitEncode (m, b, T, R, W)).length ≤ 100 * (x.length + 1) ^ 2 := by
  have hxlen := decoded_fst_list_length_le hx
  have hsize : ∀ n ≤ m, n.size ≤ m := fun n hn => Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  have t := GraphColoring.Verification.witness_length_le T m hT
  have w := GraphColoring.Verification.witness_length_le W m hW
  have r : (bitEncode R).length ≤ R.length * (2 * (8 * m + 4) + 1) := by
    apply length_encode_list_le
    intro p hp
    obtain ⟨hv, hn, hL⟩ := hR p hp
    have he := (list_nat_encode_length_le p.2 m (fun n h => hsize n (hL n h).le)).trans
      (Nat.mul_le_mul_right _ hn)
    change (delimit (bitEncode p.1) ++ bitEncode p.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := hsize _ hv.le
    omega
  change (delimit (bitEncode m) ++ (delimit (bitEncode b) ++ (delimit (bitEncode T) ++
    (delimit (bitEncode R) ++ bitEncode W)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hm' : m ≤ x.length + 1 := by omega
  have ht' := t.trans (Nat.mul_le_mul (show T.length ≤ x.length + 1 by omega)
    (show 6 * m + 3 ≤ 9 * (x.length + 1) by omega))
  have hw' := w.trans (Nat.mul_le_mul (show W.length ≤ x.length + 1 by omega)
    (show 6 * m + 3 ≤ 9 * (x.length + 1) by omega))
  have hr' := r.trans (Nat.mul_le_mul (show R.length ≤ x.length + 1 by omega)
    (show 2 * (8 * m + 4) + 1 ≤ 25 * (x.length + 1) by omega))
  nlinarith [hsize b hb.le, hsize m le_rfl]

private theorem complete {x : List Bool} {X : List ℕ} {K : ℕ} (hx : bitDecode x = some (X, K))
    (hK : WellFormed (X, K)) (hf : GraphInferenceFeasible (X, K)) :
    ∃ (m b : ℕ) (T : List Step) (R : List Row) (W : List Step), Pass X K m b T R W ∧
      (bitEncode (m, b, T, R, W)).length ≤ 100 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨m, G, c, htree, hd, hk, a, b, w, hall, hw⟩ := hf
  change w.edges.map c = X at hw
  change G.edgeSet.ncard ≤ K at hk
  let W := steps w
  let rep (e : Sym2 (Fin m)) : Step := (e.out.1.val, e.out.2.val)
  let T := G.edgeFinset.toList.map rep
  let row (v : Fin m) : Row := (v.val, (G.neighborFinset v).toList.map Fin.val)
  let R := (List.finRange m).map row
  have hE : W.map edge = w.edges.map (Sym2.map Fin.val) := by
    simp only [W, steps, SimpleGraph.Walk.edges_eq_map_darts, List.map_map]
    rfl
  have hsteps : ∀ e ∈ W, ∃ u v : Fin m, G.Adj u v ∧ e = (u.val, v.val) := by
    intro e he
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp he
    exact ⟨_, _, d.adj, rfl⟩
  have hT : T.length + 1 = m := by simpa [T] using htree.card_edgeFinset
  have hR : R.length = m := by simp [R]
  have hkeys : R.map Prod.fst = List.range m := by
    rw [show R = (List.finRange m).map row from rfl, List.map_map]
    exact List.map_coe_finRange_eq_range
  have hrow : ∀ v, (row v).2.length ≤ 3 := by
    intro v
    simpa [row] using hd v
  refine ⟨m, b.val, T, R, W, ?_, ?_⟩
  · have heq := htree.ncard_edgeSet_add_one
    rw [Nat.card_fin] at heq
    refine ⟨hK, b.isLt, hT, by omega, hR, ascending_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_,
      steps_chain w, consistent_iff.mpr ?_⟩
    · intro he
      rw [he, List.length_nil] at hR
      omega
    · rw [hkeys]
      exact List.pairwise_lt_range
    · intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact v.isLt
    · intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      refine ⟨hrow v, ?_, ?_⟩
      · by_cases h : v = b
        · exact Or.inl (congrArg Fin.val h)
        right
        obtain ⟨p⟩ := htree.connected v b
        have hadj := p.adj_snd (p.not_nil_of_ne h)
        have hm := List.mem_map_of_mem (f := Sym2.map Fin.val)
          (hall s(v, p.snd) (G.mem_edgeSet.mpr hadj))
        rw [← hE] at hm
        obtain ⟨e, he, heq'⟩ := List.mem_map.mp hm
        refine ⟨e, he, ?_⟩
        rw [edge, Sym2.map_mk, Sym2.eq_iff] at heq'
        simp only [touches, Bool.or_eq_true, decide_eq_true_eq]
        exact heq'.imp And.left And.right
      · intro e he
        obtain ⟨u, z, huz, rfl⟩ := hsteps e he
        constructor
        · intro hu
          have : u = v := Fin.ext hu
          subst u
          exact List.mem_map.mpr ⟨z, by simp [huz], rfl⟩
        · intro hz
          have : z = v := Fin.ext hz
          subst z
          exact List.mem_map.mpr ⟨u, by simp [huz.symm], rfl⟩
    · intro e he
      obtain ⟨u, v, huv, rfl⟩ := hsteps e he
      refine ⟨u.isLt, v.isLt, fun h => huv.ne (Fin.ext h), rep s(u, v), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨s(u, v), by simp [huv], rfl⟩
      · exact congrArg (Sym2.map Fin.val) (Sym2.mk_fst_out_snd_out s(u, v)).symm
    · refine ⟨Function.extend (Sym2.map Fin.val) c (fun _ => 0), ?_⟩
      rw [hE, List.map_map, ← hw]
      exact List.map_congr_left fun e _ =>
        (Sym2.map.injective Fin.val_injective).extend_apply c _ e
  · have hlen : w.edges.length = X.length := by
      simpa only [List.length_map] using congrArg List.length hw
    have hs : G.edgeFinset ⊆ w.edges.toFinset := fun e he =>
      List.mem_toFinset.mpr (hall e (SimpleGraph.mem_edgeFinset.mp he))
    have hm := (Finset.card_le_card hs).trans w.edges.toFinset_card_le
    have hcard := htree.card_edgeFinset
    rw [Fintype.card_fin] at hcard
    have hl : W.length = w.edges.length := by
      simpa only [List.length_map] using congrArg List.length hE
    refine short hx b.isLt hT (by omega) (hl.trans hlen) hR ?_ ?_ ?_
    · intro e he
      obtain ⟨f, -, rfl⟩ := List.mem_map.mp he
      exact ⟨f.out.1.isLt, f.out.2.isLt⟩
    · intro e he
      obtain ⟨u, v, -, rfl⟩ := hsteps e he
      exact ⟨u.isLt, v.isLt⟩
    · intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      refine ⟨v.isLt, hrow v, ?_⟩
      intro n hn
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hn
      exact u.isLt

/-! ### Tests on raw frames -/

private abbrev Bits := List Bool

private def pairAt (e : Bits) : Step := (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def same (e f : Bits) : Bool := decide (edge (pairAt e) = edge (pairAt f))

private def member (v L : Bits) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) v L

private def neighbors (r e : Bits) : Bool :=
  (!decide ((pairAt e).1 = decodeNat (firstFrame r)) || member (afterFrame e) (afterFrame r)) &&
  (!decide ((pairAt e).2 = decodeNat (firstFrame r)) || member (firstFrame e) (afterFrame r))

private def rowTest (context r : Bits) : Bool :=
  !frameLt (bitEncode (3 : ℕ)) (afterFrame r) &&
    (decide (decodeNat (firstFrame r) = decodeNat (firstFrame context)) ||
      anyF (fun v e => touches (decodeNat v) (pairAt e)) (firstFrame r) (afterFrame context)) &&
    allF neighbors r (afterFrame context)

private def stepTest (context e : Bits) : Bool :=
  decide ((pairAt e).1 < decodeNat (firstFrame context)) &&
    decide ((pairAt e).2 < decodeNat (firstFrame context)) &&
    !decide ((pairAt e).1 = (pairAt e).2) && anyF same e (afterFrame context)

/-- Compare one occurrence (step and color packed together) to another. -/
private def agree (p f y : Bits) : Bool :=
  !same (firstFrame p) f || decide (decodeNat (afterFrame p) = decodeNat y)

private def compareAll (context e x : Bits) : Bool :=
  all2 agree (delimit e ++ x) (firstFrame context) (afterFrame context)

private def colorTest (W X : Bits) : Bool := all2 compareAll (delimit W ++ X) W X

/-- Compare successive frames, ending with the frame of `(n, [])` or `(n, 0)`. -/
private def successive (P : Bits → ℕ → Bool) (L n : Bits) : Bool :=
  all2 (fun _ r s => P r (decodeNat (firstFrame s))) [] L (afterFrame L ++ delimit (delimit n))

private def increasing (r : Bits) (next : ℕ) : Bool := decide (decodeNat (firstFrame r) < next)

private def joins (e : Bits) (next : ℕ) : Bool := decide ((pairAt e).2 = next)

private def fields (X K M B T R W : Bits) : Bool :=
  decide (decodeNat [] < decodeNat K) && decide (decodeNat B < decodeNat M) &&
    frameCountEq M (delimit (delimit []) ++ T) && !frameLt K T && frameCountEq M R &&
    successive increasing R M && allF rowTest (delimit B ++ W) R &&
    allF stepTest (delimit M ++ T) W && (frameCountEq [] W || successive joins W B) &&
    colorTest W X

private def raw (x w : Bits) : Bool :=
  fields (firstFrame x) (afterFrame x) (firstFrame w) (firstFrame (afterFrame w))
    (firstFrame (afterFrame (afterFrame w))) (firstFrame (afterFrame (afterFrame (afterFrame w))))
    (afterFrame (afterFrame (afterFrame (afterFrame w))))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := GraphInferenceInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

private theorem pairAt_eq {e : Bits} {p : Step} (he : bitDecode e = some p) : pairAt e = p := by
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem member_eq {L : Bits} {l : List ℕ} (hl : bitDecode L = some l) (v : Bits) :
    member v L = decide (decodeNat v ∈ l) := by
  unfold member
  rw [anyF_decode (Q := fun a => decide (decodeNat v = a)) hl (fun b a h => by
    rw [Option.some.inj h])]
  rw [Bool.eq_iff_iff]
  simp

private theorem rowTest_eq {W r : Bits} {l : List Step} {p : Row}
    (hw : bitDecode W = some l) (hr : bitDecode r = some p) (B : Bits) :
    rowTest (delimit B ++ W) r = true ↔ RowOK (decodeNat B) l p := by
  obtain ⟨hv, hn⟩ := decode_pair_fields hr
  simp only [rowTest, firstFrame_delimit, afterFrame_delimit, frameLt_decode hn]
  rw [anyF_decode (Q := touches p.1) hw (fun e q he => by
        rw [pairAt_eq he, Option.some.inj hv]),
    allF_decode (Q := fun e => (!decide (e.1 = p.1) || decide (e.2 ∈ p.2)) &&
      (!decide (e.2 = p.1) || decide (e.1 ∈ p.2))) hw (fun e q he => by
        simp only [neighbors, pairAt_eq he, member_eq hn, Option.some.inj hv,
          Option.some.inj (decode_pair_fields he).1, Option.some.inj (decode_pair_fields he).2])]
  have h3 : decodeNat (bitEncode (3 : ℕ)) = 3 := rfl
  simp only [RowOK, h3, Option.some.inj hv, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.all_eq_true, ← imp_iff_not_or, and_assoc]

private theorem stepTest_eq {T e : Bits} {l : List Step} {p : Step}
    (ht : bitDecode T = some l) (he : bitDecode e = some p) (M : Bits) :
    stepTest (delimit M ++ T) e = true ↔
      p.1 < decodeNat M ∧ p.2 < decodeNat M ∧ p.1 ≠ p.2 ∧ ∃ f ∈ l, edge p = edge f := by
  simp only [stepTest, firstFrame_delimit, afterFrame_delimit, pairAt_eq he]
  rw [anyF_decode (Q := fun f => decide (edge p = edge f)) ht (fun f q hf => by
    rw [same, pairAt_eq he, pairAt_eq hf])]
  simp [and_assoc]

private theorem colorTest_eq {W X : Bits} {l : List Step} {xs : List ℕ}
    (hw : bitDecode W = some l) (hx : bitDecode X = some xs) :
    colorTest W X = true ↔ Consistent l xs := by
  let test (e : Step) (x : ℕ) (f : Step) (y : ℕ) := !decide (edge e = edge f) || decide (x = y)
  let each (e : Step) (x : ℕ) := decide (l.length = xs.length) &&
    (l.zip xs).all fun q => test e x q.1 q.2
  unfold colorTest
  rw [all2_decode (Q := each) hw hx (fun e x p a he ha => by
    simp only [compareAll, firstFrame_delimit, afterFrame_delimit]
    refine all2_decode (Q := test p a) hw hx fun f y q b hf hb => ?_
    simp only [agree, firstFrame_delimit, afterFrame_delimit, same, pairAt_eq he, pairAt_eq hf,
      Option.some.inj ha, Option.some.inj hb, test])]
  simp only [Consistent, each, test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or]
  exact ⟨fun h => ⟨h.1, fun p hp => (h.2 p hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨h.1, h.2 p hp⟩⟩⟩

/-- Compare adjacent elements without demanding canonical codes for their fields. -/
private theorem successive_eq {α : Type} [BitstringEncoding α] {L n : Bits} {l : List α} {z : α}
    {P : Bits → ℕ → Bool} {Q : α → α → Bool}
    (hl : bitDecode L = some l) (hz : bitDecode (delimit n) = some z)
    (hp : ∀ r s a b, bitDecode r = some a → bitDecode s = some b →
      P r (decodeNat (firstFrame s)) = Q a b) :
    successive P L n = (decide (l.length = (l.tail ++ [z]).length) &&
      (l.zip (l.tail ++ [z])).all fun p => Q p.1 p.2) := by
  refine all2_decode (P := fun _ r s => P r (decodeNat (firstFrame s))) (c := []) hl ?_ hp
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hl
  have htail : bs.tail.mapM bitDecode = some l.tail := by
    cases List.mapM_eq_some_iff_forall₂.mp hm with
    | nil => rfl
    | cons _ ht => exact List.mapM_eq_some_iff_forall₂.mpr ht
  have he : afterFrame L = (bs.tail.map delimit).flatten := by
    rw [blocks_decode_sound hb]
    cases bs <;> simp [afterFrame_delimit]
  change (undelimitBlocks (afterFrame L ++ delimit (delimit n))).bind (List.mapM bitDecode) = _
  rw [he, show delimit (delimit n) = ([delimit n].map delimit).flatten by simp,
    ← List.flatten_append, ← List.map_append, undelimitBlocks_flatten_delimit, Option.bind_some,
    List.mapM_append, htail]
  simp [List.mapM_cons, hz]

private theorem chain_eq {W : Bits} {l : List Step} (hw : bitDecode W = some l) (B : Bits) :
    (frameCountEq [] W || successive joins W B) = true ↔
      (l ++ [(decodeNat B, 0)]).IsChain (fun e f : Step => e.2 = f.1) := by
  have hz : bitDecode (α := Step) (delimit B) = some (decodeNat B, 0) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, ← List.append_nil (delimit B),
      undelimit_delimit]
    rfl
  rw [frameCountEq_decode hw, successive_eq (P := joins) (Q := fun e f => decide (e.2 = f.1)) hw hz
    (fun e f p q he hf => by rw [joins, pairAt_eq he, Option.some.inj (decode_pair_fields hf).1])]
  cases l with
  | nil => simp [show decodeNat [] = 0 by rfl]
  | cons e l =>
    rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp [show decodeNat [] = 0 by rfl]

private theorem table_eq {R : Bits} {l : List Row} (hr : bitDecode R = some l) (M : Bits) :
    successive increasing R M = ascending Prod.fst l (decodeNat M, []) := by
  have hz : bitDecode (α := Row) (delimit M) = some (decodeNat M, []) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, ← List.append_nil (delimit M),
      undelimit_delimit]
    rfl
  refine successive_eq (Q := fun r s => decide (r.1 < s.1)) hr hz ?_
  intro r s a b ha hb
  rw [increasing, Option.some.inj (decode_pair_fields ha).1,
    Option.some.inj (decode_pair_fields hb).1]

private theorem allFrames_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c L : Bits} {l : List α} (hl : bitDecode L = some l)
    (h : ∀ r a, bitDecode r = some a → (P c r = true ↔ Q a)) :
    allF P c L = true ↔ ∀ a ∈ l, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hl (fun r a hr => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h r a hr])]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem raw_eq {x w : Bits} {X : List ℕ} {K m b : ℕ} {T W : List Step} {R : List Row}
    (hx : bitDecode x = some (X, K)) (hw : bitDecode w = some (m, b, T, R, W)) :
    raw x w = true ↔ Pass X K m b T R W := by
  obtain ⟨hX, hK⟩ := decode_pair_fields hx
  obtain ⟨hM, h₁⟩ := decode_pair_fields hw
  obtain ⟨hB, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hT, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hR, hW⟩ := decode_pair_fields h₃
  have hcons : bitDecode (α := List Step) (delimit (delimit []) ++ firstFrame
      (afterFrame (afterFrame w))) = some ((0, 0) :: T) := by
    rw [decode_list_delimit, hT]
    rfl
  simp only [raw, fields, Bool.and_eq_true, frameCountEq_decode hcons, frameLt_decode hT,
    frameCountEq_decode hR, table_eq hR, chain_eq hW, colorTest_eq hW hX]
  rw [allFrames_iff hR (fun _ _ hr => rowTest_eq hW hr _),
    allFrames_iff hW (fun _ _ he => stepTest_eq hT he _)]
  simp only [Pass, Option.some.inj hK, Option.some.inj hM, Option.some.inj hB,
    show decodeNat [] = 0 by rfl, List.length_cons, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, and_assoc]

/-! ### Polynomial running time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open StreamScan (polyDelimit polyAppend unframeBits)

private theorem polySame {e f : Bits → Bits} (he : IsPolyTime e) (hf : IsPolyTime f) :
    IsPolyTime fun x => same (e x) (f x) := by
  simp only [same, edge, pairAt, Sym2.eq_iff, Bool.decide_or, Bool.decide_and]
  have eu := he.comp polyFirstFrame
  have ev := he.comp polyAfterFrame
  have fu := hf.comp polyFirstFrame
  have fv := hf.comp polyAfterFrame
  exact combine Bool.or (combine Bool.and (polyNatEq eu fu) (polyNatEq ev fv))
    (combine Bool.and (polyNatEq eu fv) (polyNatEq ev fu))

private theorem polyMember {v L : Bits → Bits} (hv : IsPolyTime v) (hl : IsPolyTime L) :
    IsPolyTime fun x => member (v x) (L x) := by
  unfold member
  exact polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hv hl

private theorem polyRowTest : IsPolyTime fun s => rowTest (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := a.comp f
  have v := a.comp a
  have key := f.comp f
  have ns : IsPolyTime fun s => neighbors (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.or (polyNotB (polyNatEq u key)) (polyMember v (f.comp a)))
      (combine Bool.or (polyNotB (polyNatEq v key)) (polyMember u (f.comp a)))
  have hit : IsPolyTime fun s => touches (decodeNat (firstFrame s)) (pairAt (afterFrame s)) :=
    combine Bool.or (polyNatEq u f) (polyNatEq v f)
  exact combine Bool.and (combine Bool.and
    (polyNotB (polyFrameLt (polyConst (bitEncode (3 : ℕ))) v))
    (combine Bool.or (polyNatEq u key) (polyAnyF (P := fun x e => touches (decodeNat x) (pairAt e))
      hit u (f.comp a)))) (polyAllF ns a (f.comp a))

private theorem polyStepTest : IsPolyTime fun s => stepTest (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := a.comp f
  have v := a.comp a
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt u (f.comp f))
    (polyNatLt v (f.comp f))) (polyNotB (polyNatEq u v)))
    (polyAnyF (P := same) (polySame f a) a (f.comp a))

private theorem polyColorTest {W X : Bits → Bits} (hw : IsPolyTime W) (hx : IsPolyTime X) :
    IsPolyTime fun s => colorTest (W s) (X s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have inner : IsPolyTime fun s => agree (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := combine Bool.or
    (polyNotB (polySame (f.comp f) (a.comp f))) (polyNatEq (f.comp a) (a.comp a))
  have outer : IsPolyTime fun s => compareAll (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 inner (polyPack (a.comp f) (a.comp a)) (f.comp f) (f.comp a)
  exact polyAll2 outer (polyPack hw hx) hw hx

private theorem polySuccessive {P : Bits → ℕ → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (decodeNat (firstFrame (afterFrame s))))
    {L n : Bits → Bits} (hl : IsPolyTime L) (hn : IsPolyTime n) :
    IsPolyTime fun s => successive P (L s) (n s) :=
  polyAll2 (P := fun _ r s => P r (decodeNat (firstFrame s))) (polyAfterFrame.comp hp)
    (polyConst []) hl (polyAppend (hl.comp polyAfterFrame) ((hn.comp polyDelimit).comp polyDelimit))

private theorem polyFields {X K M B T R W : Bits → Bits} (hx : IsPolyTime X) (hk : IsPolyTime K)
    (hm : IsPolyTime M) (hb : IsPolyTime B) (ht : IsPolyTime T) (hr : IsPolyTime R)
    (hw : IsPolyTime W) :
    IsPolyTime fun s => fields (X s) (K s) (M s) (B s) (T s) (R s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have inc : IsPolyTime fun s =>
      increasing (firstFrame s) (decodeNat (firstFrame (afterFrame s))) :=
    polyNatLt (f.comp f) (a.comp f)
  have join : IsPolyTime fun s => joins (firstFrame s) (decodeNat (firstFrame (afterFrame s))) :=
    polyNatEq (f.comp a) (a.comp f)
  have counts := combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (polyConst []) hk) (polyNatLt hb hm))
    (polyFrameCountEq hm (polyPack (polyConst (delimit [])) ht))) (polyNotB (polyFrameLt hk ht))
  have table := combine Bool.and (combine Bool.and (combine Bool.and counts
    (polyFrameCountEq hm hr)) (polySuccessive inc hr hm)) (polyAllF polyRowTest (polyPack hb hw) hr)
  have walk := combine Bool.and (combine Bool.and table (polyAllF polyStepTest (polyPack hm ht) hw))
    (combine Bool.or (polyFrameCountEq (polyConst []) hw) (polySuccessive join hw hb))
  exact combine Bool.and walk (polyColorTest hw hx)

private theorem polyVerify : IsPolyTime verify := by
  have hbits : IsPolyTime unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp hbits
  have w := polyAfterFrame.comp hbits
  have f := polyFirstFrame
  have a := polyAfterFrame
  have rest := (w.comp a).comp a
  have lists := polyDecodable_list polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat lists)
  have input : PolyDecodable GraphInferenceInstance := polyDecodable_prod lists polyDecodable_nat
  have cert : PolyDecodable Certificate := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod pairs (polyDecodable_prod rows pairs)))
  have check := polyFields (x.comp f) (x.comp a) (w.comp f) ((w.comp a).comp f) (rest.comp f)
    ((rest.comp a).comp f) ((rest.comp a).comp a)
  have hraw : IsPolyTime fun s => verify (unframeBits (firstFrame s), unframeBits (afterFrame s)) :=
    combine Bool.and (combine Bool.and (input _ x) (cert _ w)) check
  apply polyFromRaw hraw
  rintro ⟨u, v⟩
  change verify (unframeBits (firstFrame (delimit (bitEncode u) ++ bitEncode v)),
    unframeBits (afterFrame (delimit (bitEncode u) ++ bitEncode v))) = _
  rw [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    StreamScan.unframeBits_encode]

/-- **GRAPH INFERENCE FROM A WALK FOR TREES OF DEGREE AT MOST 3 belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem graphInferenceDegreeThreeTrees_mem_NP :
    graphInferenceDegreeThreeTreesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphInferenceInstance) x with
  | none => simp [graphInferenceDegreeThreeTreesDec, hx, verify]
  | some i =>
    obtain ⟨X, K⟩ := i
    simp only [graphInferenceDegreeThreeTreesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hK, hf⟩
      obtain ⟨m, b, T, R, W, hp, hl⟩ := complete hx hK hf
      refine ⟨bitEncode (m, b, T, R, W), by simpa using hl, ?_⟩
      have hw := bitDecode_bitEncode (m, b, T, R, W)
      simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
      exact (raw_eq hx hw).mpr hp
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hc⟩, hr⟩ := hv
      obtain ⟨⟨m, b, T, R, W⟩, hw⟩ := Option.isSome_iff_exists.mp hc
      exact sound ((raw_eq hx hw).mp hr)

end MetaMathlibExt.Complexity.NPComplete.GraphInferenceDegreeThreeTrees
