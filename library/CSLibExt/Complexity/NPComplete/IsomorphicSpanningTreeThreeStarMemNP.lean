/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ISOMORPHIC SPANNING TREE for 3-stars belongs to NP

For each graph, give the centre and a list of triples describing the legs. The slots in
this description must cover the vertices, and there must be exactly as many slots as
vertices. This certifies a bijection without assuming any particular labelling of either
graph. In the second graph a count of the edges rules out any extra edges. Its explicit
edge list also bounds the vertex count, even though that count is encoded in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar

open IsomorphicSpanningTree MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise gcInst gcCheck_eq
  decode_shift frameCountEq_cons_nil length_encode_list_le)
open GraphColoring.Verification (ok gcCheck)
open SimpleGraph

private abbrev Edges := List (ℕ × ℕ)
private abbrev Leg := ℕ × ℕ × ℕ
private abbrev Layout := ℕ × List Leg
private abbrev Certificate := List ℕ × Layout × Layout

/-! ### Simple edge lists -/

-- Use each vertex as its own color, so the edge list itself is the color certificate.
open GraphColoring.Verification in
private theorem identity_colors {n : ℕ} {E : Edges} (h : GraphColoring.WellFormed (n, E, n)) :
    ok n n E E = true := by
  have hr := recs_map E id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, allPairs_iff, List.pairwise_map, id_eq]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, fun e he => ?_⟩, ?_⟩
  · obtain ⟨ha, hb, hab, -⟩ := h.2 e he
    exact (single_iff _ _ _).2 ⟨ha, hb, ha, hb, hab, hab⟩
  · apply List.Pairwise.imp_of_mem _ h.1
    intro a b ha hb hab
    apply (pairOk_iff _ _).2
    refine ⟨fun he => hab (Prod.ext he.1 he.2), fun he => ?_, id, id, id, id⟩
    apply (h.2 a ha).2.2.2
    rwa [show (a.2, a.1) = b from Prod.ext he.2 he.1]

private theorem edge_count {n : ℕ} {E : Edges} (h : GraphColoring.WellFormed (n, E, n)) :
    Nat.card (edgeGraph n E).edgeSet = E.length := by
  let f : ℕ × ℕ → Sym2 ℕ := fun e => s(e.1, e.2)
  have hd : (E.map f).Nodup := by
    refine h.1.map_on fun a ha b hb he => ?_
    rcases Sym2.eq_iff.mp he with h' | h'
    · exact Prod.ext h'.1 h'.2
    · apply False.elim
      apply (h.2 a ha).2.2.2
      rwa [show (a.2, a.1) = b from Prod.ext h'.2 h'.1]
  have hi : Sym2.map Fin.val '' (edgeGraph n E).edgeSet = ↑(E.map f).toFinset := by
    ext e
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      induction p using Sym2.ind with
      | _ a b =>
        change a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E) at hp
        rcases hp.2 with he | he
        · exact ⟨_, he, rfl⟩
        · exact ⟨_, he, Sym2.eq_swap⟩
    · rintro ⟨⟨a, b⟩, he, rfl⟩
      obtain ⟨ha, hb, hn, -⟩ := h.2 _ he
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨fun heq => hn (congrArg Fin.val heq), Or.inl he⟩, rfl⟩
  change (edgeGraph n E).edgeSet.ncard = _
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective), hi,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hd, List.length_map]

/-! ### The slots of the canonical star -/

private abbrev V (k : ℕ) := Fin (3 * k + 1)
private def u {k : ℕ} (i : Fin k) : V k := ⟨3 * i + 1, by omega⟩
private def v {k : ℕ} (i : Fin k) : V k := ⟨3 * i + 2, by omega⟩
private def w {k : ℕ} (i : Fin k) : V k := ⟨3 * i + 3, by omega⟩

private theorem slots {k : ℕ} (a : V k) :
    a = 0 ∨ ∃ i : Fin k, a = u i ∨ a = v i ∨ a = w i := by
  by_cases h : a.val = 0
  · exact Or.inl (Fin.ext h)
  · refine Or.inr ⟨⟨(a.val - 1) / 3, by omega⟩, ?_⟩
    simp only [u, v, w, Fin.ext_iff]
    omega

private theorem leg_edges {k : ℕ} (i : Fin k) :
    (threeStar k).Adj 0 (u i) ∧ (threeStar k).Adj (u i) (v i) ∧
      (threeStar k).Adj (v i) (w i) := by
  simp only [threeStar, edgeGraph, fromRel_adj, ne_eq, Fin.ext_iff, u, v, w, Fin.val_zero,
    threeStarEdges, List.mem_flatMap, List.mem_range]
  refine ⟨⟨by omega, Or.inl ⟨i, i.isLt, by simp⟩⟩, ⟨by omega, Or.inl ⟨i, i.isLt, by simp⟩⟩,
    ⟨by omega, Or.inl ⟨i, i.isLt, by simp⟩⟩⟩

private theorem connected_star (k : ℕ) : (threeStar k).Connected := by
  have hr : ∀ a : V k, (threeStar k).Reachable 0 a := by
    intro a
    rcases slots a with rfl | ⟨i, h⟩
    · exact Reachable.rfl
    obtain ⟨ha, hb, hc⟩ := leg_edges i
    rcases h with rfl | rfl | rfl
    · exact ha.reachable
    · exact ha.reachable.trans hb.reachable
    · exact (ha.reachable.trans hb.reachable).trans hc.reachable
  exact ⟨fun a b => (hr a).symm.trans (hr b)⟩

private theorem of_edges {k n : ℕ} {G : SimpleGraph (Fin n)} (p : V k ≃ Fin n)
    (h : ∀ i : Fin k, G.Adj (p 0) (p (u i)) ∧ G.Adj (p (u i)) (p (v i)) ∧
      G.Adj (p (v i)) (p (w i))) : (threeStar k).map p ≤ G := by
  have aux : ∀ a b : V k, (a.val, b.val) ∈ threeStarEdges k → G.Adj (p a) (p b) := by
    intro a b he
    simp only [threeStarEdges, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at he
    obtain ⟨i, hi, he⟩ := he
    let j : Fin k := ⟨i, hi⟩
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [show a = 0 from Fin.ext ha, show b = u j from Fin.ext hb]
      exact (h j).1
    · rw [show a = u j from Fin.ext ha, show b = v j from Fin.ext hb]
      exact (h j).2.1
    · rw [show a = v j from Fin.ext ha, show b = w j from Fin.ext hb]
      exact (h j).2.2
  intro x y hxy
  obtain ⟨-, a, b, hab, rfl, rfl⟩ := (map_adj' _ _ _ _).mp hxy
  change a ≠ b ∧ ((a.val, b.val) ∈ threeStarEdges k ∨ (b.val, a.val) ∈ threeStarEdges k) at hab
  exact hab.2.elim (aux a b) fun h' => (aux b a h').symm

/-! ### The decoded verifier -/

private def joined (E : Edges) (a b : ℕ) : Bool :=
  E.any fun e => (decide (a = e.1) && decide (b = e.2)) ||
    (decide (a = e.2) && decide (b = e.1))

private theorem joined_iff {n : ℕ} {E : Edges} {a b : Fin n} (hne : a ≠ b) :
    joined E a b = true ↔ (edgeGraph n E).Adj a b := by
  simp only [joined, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    edgeGraph, fromRel_adj, ne_eq, hne, not_false_eq_true, true_and]
  constructor
  · rintro ⟨⟨x, y⟩, he, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (he | he)
    · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, he, Or.inr ⟨rfl, rfl⟩⟩

private def follows (E : Edges) (r : ℕ) (t : Leg) : Bool :=
  joined E r t.1 && joined E t.1 t.2.1 && joined E t.2.1 t.2.2

private def covers (l : Layout) (x : ℕ) : Bool :=
  decide (x = l.1) || l.2.any fun t =>
    decide (x = t.1) || decide (x = t.2.1) || decide (x = t.2.2)

private def fits (n : ℕ) (E : Edges) (xs : List ℕ) (l : Layout) : Bool :=
  decide (3 * l.2.length + 1 = n) && xs.all (covers l) && l.2.all (follows E l.1)

private def check (i : IsomorphicSpanningTreeInstance) (c : Certificate) : Bool :=
  decide (i.1 = i.2.2.1) && ok i.1 i.1 i.2.1 i.2.1 && ok i.2.2.1 i.2.2.1 i.2.2.2 i.2.2.2 &&
    decide (i.2.2.2.length + 1 = i.2.2.1) && decide (c.1.length = i.1) &&
    ascending id c.1 i.1 && fits i.1 i.2.1 c.1 c.2.1 && fits i.2.2.1 i.2.2.2 c.1 c.2.2

-- Read the slot labels as a function to ℕ. Coverage and the cardinality test below
-- force all these labels to lie in range, even before we check the edges.
private def label (r : ℕ) (L : List Leg) (j : V L.length) : ℕ :=
  let t := L.getD ((j.val - 1) / 3) (0, 0, 0)
  if j.val = 0 then r else if j.val % 3 = 1 then t.1
  else if j.val % 3 = 2 then t.2.1 else t.2.2

private theorem labels (r : ℕ) (L : List Leg) (i : Fin L.length) :
    label r L (u i) = (L.get i).1 ∧ label r L (v i) = (L.get i).2.1 ∧
      label r L (w i) = (L.get i).2.2 := by
  have h (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 3) : (3 * i.val + a - 1) / 3 = i.val := by omega
  simp only [label, u, v, w, h 1 (by decide) (by decide), h 2 (by decide) (by decide),
    h 3 (by decide) (by decide), List.getD, List.getElem?_eq_getElem i.isLt,
    Option.getD_some, List.get_eq_getElem]
  simp [Nat.add_mod]

private theorem fits_sound {n : ℕ} {E : Edges} {xs : List ℕ} {l : Layout}
    (hx : ∀ a : Fin n, a.val ∈ xs) (hf : fits n E xs l = true) :
    3 * l.2.length + 1 = n ∧
    ∃ H : SimpleGraph (Fin n), H ≤ edgeGraph n E ∧ Nonempty (threeStar l.2.length ≃g H) := by
  obtain ⟨r, L⟩ := l
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨hn, hc⟩, he⟩ := hf
  have hs : ∀ x : Fin n, ∃ j : V L.length, label r L j = x.val := by
    intro x
    have h := hc _ (hx x)
    simp only [covers, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h | ⟨t, ht, h⟩
    · exact ⟨0, h.symm⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
    obtain ⟨hu, hv, hw⟩ := labels r L i
    rcases h with (h | h) | h
    · exact ⟨u i, hu.trans h.symm⟩
    · exact ⟨v i, hv.trans h.symm⟩
    · exact ⟨w i, hw.trans h.symm⟩
  choose g hg using hs
  have hb : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).2 ⟨?_, by simp [V, hn]⟩
    intro a b hab
    exact Fin.ext ((hg a).symm.trans ((congrArg (label r L) hab).trans (hg b)))
  let p := (Equiv.ofBijective g hb).symm
  have hp (j : V L.length) : (p j).val = label r L j := by
    rw [← hg, show g (p j) = j from p.symm_apply_apply j]
  refine ⟨hn, _, of_edges p ?_, ⟨Iso.map p _⟩⟩
  intro i
  obtain ⟨ha, hb, hc⟩ := leg_edges i
  rw [← joined_iff (p.injective.ne ha.ne), ← joined_iff (p.injective.ne hb.ne),
    ← joined_iff (p.injective.ne hc.ne), hp, hp, hp, hp, (labels r L i).1,
    (labels r L i).2.1, (labels r L i).2.2]
  have h := he _ (List.get_mem L i)
  rw [show label r L 0 = r from rfl]
  simpa only [follows, Bool.and_eq_true, and_assoc] using h

private theorem check_sound {i : IsomorphicSpanningTreeInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ IsomorphicSpanningTreeFeasible i := by
  obtain ⟨n, E, m, T⟩ := i
  obtain ⟨xs, a, b⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, he⟩, ht⟩, hl⟩, hx⟩, hasc⟩, ha⟩, hb⟩ := h
  have ht' := (GraphColoring.Verification.sound ht).1
  have hr : ∀ x : Fin n, x.val ∈ xs := fun x =>
    mem_of_pairwise (by simpa using (ascending_iff.mp hasc).2.1)
      (ascending_iff.mp hasc).2.2 hx x.isLt
  obtain ⟨hka, H, hH, ⟨p⟩⟩ := fits_sound hr ha
  obtain ⟨hkb, F, hF, ⟨q⟩⟩ := fits_sound hr hb
  have hconn := q.connected_iff.mp (connected_star _)
  -- The star in T connects it, and the edge count leaves no room for extra edges.
  have htree : (edgeGraph n T).IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨hconn.mono hF, ?_⟩
    rwa [edge_count ht', Nat.card_fin]
  have hEq := le_antisymm hF ((isTree_iff_minimal_connected.mp htree).2 hconn hF)
  subst F
  have hs : Nonempty (H ≃g edgeGraph n T) := by
    rw [show a.2.length = b.2.length by omega] at p
    exact ⟨p.symm.trans q⟩
  obtain ⟨s⟩ := hs
  exact ⟨⟨⟨(GraphColoring.Verification.sound he).1, ht', htree⟩, _, ⟨q.symm⟩⟩,
    H, hH, s.isTree_iff.mpr htree, ⟨s⟩⟩

private theorem layout_of_iso {n k : ℕ} {E : Edges} {H : SimpleGraph (Fin n)}
    (hH : H ≤ edgeGraph n E) (p : threeStar k ≃g H) :
    3 * k + 1 = n ∧ ∃ l : Layout, fits n E (List.range n) l = true ∧
      (bitEncode l).length ≤ 12 * (n + 1) ^ 2 := by
  have hn : 3 * k + 1 = n := by simpa using Fintype.card_congr p.toEquiv
  let triple : Fin k → Leg := fun i => ((p (u i)).val, (p (v i)).val, (p (w i)).val)
  let L := List.ofFn triple
  refine ⟨hn, ((p 0).val, L), ?_, ?_⟩
  · simp only [fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
    refine ⟨⟨by simpa [L] using hn, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨a, ha⟩ := p.surjective ⟨x, hx⟩
      have he : x = (p a).val := congrArg Fin.val ha.symm
      simp only [covers, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      rcases slots a with rfl | ⟨i, hi⟩
      · exact Or.inl he
      refine Or.inr ⟨triple i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
      rcases hi with rfl | rfl | rfl
      · exact Or.inl (Or.inl he)
      · exact Or.inl (Or.inr he)
      · exact Or.inr he
    · intro t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      obtain ⟨h₁, h₂, h₃⟩ := leg_edges i
      have hj {a b : V k} (h : (threeStar k).Adj a b) : joined E (p a) (p b) = true := by
        have hadj := hH (p.map_adj_iff.mpr h)
        exact (joined_iff hadj.ne).mpr hadj
      simp only [follows, Bool.and_eq_true]
      exact ⟨⟨hj h₁, hj h₂⟩, hj h₃⟩
  · have hb (a : Fin n) : (bitEncode a.val).length ≤ n := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr (a.isLt.trans Nat.lt_two_pow_self)
    have hL : (bitEncode L).length ≤ L.length * (2 * (5 * n + 2) + 1) := by
      apply length_encode_list_le
      intro t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      change (delimit (bitEncode (p (u i)).val) ++
        (delimit (bitEncode (p (v i)).val) ++ bitEncode (p (w i)).val)).length ≤ _
      simp only [List.length_append, length_delimit]
      have := hb (p (u i))
      have := hb (p (v i))
      have := hb (p (w i))
      omega
    change (delimit (bitEncode (p 0).val) ++ bitEncode L).length ≤ _
    rw [List.length_append, length_delimit]
    have hl : L.length ≤ n := by simp only [L, List.length_ofFn]; omega
    have := hL.trans (Nat.mul_le_mul_right _ hl)
    nlinarith [hb (p 0)]

private theorem check_complete {x : List Bool} {i : IsomorphicSpanningTreeInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : IsomorphicSpanningTreeFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 50 * (x.length + 2) ^ 2 := by
  obtain ⟨n, E, m, T⟩ := i
  obtain ⟨⟨he, ht, tree⟩, k, ⟨q⟩⟩ := hw
  obtain ⟨H, hH, -, ⟨s⟩⟩ := hf
  obtain ⟨hn, a, ha, hla⟩ := layout_of_iso (E := E) hH (q.symm.trans s.symm)
  obtain ⟨hm, b, hb, hlb⟩ := layout_of_iso (E := T) le_rfl q.symm
  change 3 * k + 1 = n at hn
  change 3 * k + 1 = m at hm
  have hnm := hn.symm.trans hm
  subst hnm
  have hT : T.length + 1 = n := by
    have hc := (isTree_iff_connected_and_card.mp tree).2
    change Nat.card (edgeGraph n T).edgeSet + 1 = Nat.card (Fin n) at hc
    rwa [edge_count (n := n) (E := T) ht, Nat.card_fin] at hc
  refine ⟨(List.range n, a, b), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨trivial, identity_colors he⟩, identity_colors ht⟩, hT⟩,
      List.length_range⟩, ascending_iff.mpr ?_⟩, ha⟩, hb⟩
    refine ⟨fun h => ?_, by simpa using (List.pairwise_lt_range (n := n)),
      fun _ h => List.mem_range.mp h⟩
    have := congrArg List.length h
    simp only [List.length_range, List.length_nil] at this
    omega
  · have hlen := decoded_snd_list_length_le (decode_pair_fields (decode_pair_fields hx).2).2
    have h₁ := length_afterFrame_le x
    have h₂ := length_afterFrame_le (afterFrame x)
    have hn' : n + 1 ≤ x.length + 2 := by omega
    have hr := bounded_nat_list_encode_length_le (List.range n) n (by simp)
      (fun _ h => List.mem_range.mp h)
    change (delimit (bitEncode (List.range n)) ++ (delimit (bitEncode a) ++ bitEncode b)).length ≤ _
    simp only [List.length_append, length_delimit]
    change (bitEncode a).length ≤ 12 * (n + 1) ^ 2 at hla
    change (bitEncode b).length ≤ 12 * (n + 1) ^ 2 at hlb
    nlinarith [Nat.pow_le_pow_left hn' 2]

/-! ### Checking the original strings, including noncanonical number encodings -/

private abbrev Bits := List Bool

private def sameEdge (ab e : Bits) : Bool :=
  (decide (decodeNat (firstFrame ab) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame ab) = decodeNat (afterFrame e))) ||
  (decide (decodeNat (firstFrame ab) = decodeNat (afterFrame e)) &&
    decide (decodeNat (afterFrame ab) = decodeNat (firstFrame e)))

private def joinedRaw (E a b : Bits) : Bool := anyF sameEdge (delimit a ++ b) E

private def followsRaw (c t : Bits) : Bool :=
  joinedRaw (afterFrame c) (firstFrame c) (firstFrame t) &&
  joinedRaw (afterFrame c) (firstFrame t) (firstFrame (afterFrame t)) &&
  joinedRaw (afterFrame c) (firstFrame (afterFrame t)) (afterFrame (afterFrame t))

private def onLeg (x t : Bits) : Bool :=
  decide (decodeNat x = decodeNat (firstFrame t)) ||
  decide (decodeNat x = decodeNat (firstFrame (afterFrame t))) ||
  decide (decodeNat x = decodeNat (afterFrame (afterFrame t)))

private def coversRaw (l x : Bits) : Bool :=
  decide (decodeNat x = decodeNat (firstFrame l)) || anyF onLeg x (afterFrame l)

private def fitsRaw (N E X l : Bits) : Bool :=
  let L := afterFrame l
  frameCountEq N (delimit [] ++ (L ++ L ++ L)) && allF coversRaw l X &&
    allF followsRaw (delimit (firstFrame l) ++ E) L

private def ordered (N X : Bits) : Bool :=
  all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] X (afterFrame X ++ delimit N)

private def checkRaw (x y : Bits) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let M := firstFrame (afterFrame (afterFrame x))
  let T := afterFrame (afterFrame (afterFrame x))
  let X := firstFrame y
  decide (decodeNat N = decodeNat M) && gcCheck (gcInst N E) E && gcCheck (gcInst M T) T &&
    frameCountEq M (delimit [] ++ T) && frameCountEq N X && ordered N X &&
    fitsRaw N E X (firstFrame (afterFrame y)) && fitsRaw M T X (afterFrame (afterFrame y))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := IsomorphicSpanningTreeInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem joinedRaw_eq {E A B : Bits} {es : Edges} {a b : ℕ}
    (he : bitDecode E = some es) (ha : bitDecode A = some a) (hb : bitDecode B = some b) :
    joinedRaw E A B = joined es a b := by
  refine anyF_decode he fun e p hp => ?_
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  simp only [sameEdge, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
    Option.some.inj hb, Option.some.inj hp₁, Option.some.inj hp₂]

-- Counting three copies of the leg frames plus a centre frame avoids binary arithmetic.
private theorem slots_count {L : Bits} {l : List Leg} (hl : bitDecode L = some l) (N : Bits) :
    frameCountEq N (delimit [] ++ (L ++ L ++ L)) = decide (3 * l.length + 1 = decodeNat N) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hl
  have hlen := length_eq_of_mapM_eq_some _ hm
  have he : delimit [] ++ (L ++ L ++ L) = ((([] :: (bs ++ bs ++ bs)).map delimit).flatten) := by
    rw [blocks_decode_sound hb]
    simp
  rw [he, frameCountEq, undelimitBlocks_flatten_delimit]
  simp only [List.length_cons, List.length_append, hlen]
  congr 2
  omega

private theorem fitsRaw_eq {N E X l : Bits} {n : ℕ} {es : Edges} {xs : List ℕ} {a : Layout}
    (hn : bitDecode N = some n) (he : bitDecode E = some es) (hx : bitDecode X = some xs)
    (ha : bitDecode l = some a) : fitsRaw N E X l = fits n es xs a := by
  obtain ⟨r, L⟩ := a
  obtain ⟨hr, hl⟩ := decode_pair_fields ha
  have hc : allF coversRaw l X = xs.all (covers (r, L)) := by
    refine allF_decode hx fun x v hv => ?_
    simp only [coversRaw, covers, Option.some.inj hv, Option.some.inj hr]
    congr 1
    refine anyF_decode hl fun t z hz => ?_
    obtain ⟨hz₁, hz₂⟩ := decode_pair_fields hz
    obtain ⟨hz₂, hz₃⟩ := decode_pair_fields hz₂
    simp only [onLeg, Option.some.inj hv, Option.some.inj hz₁, Option.some.inj hz₂,
      Option.some.inj hz₃]
  simp only [fitsRaw, fits, slots_count hl, Option.some.inj hn, hc]
  congr 1
  refine allF_decode hl fun t z hz => ?_
  obtain ⟨hz₁, hz₂⟩ := decode_pair_fields hz
  obtain ⟨hz₂, hz₃⟩ := decode_pair_fields hz₂
  simp only [followsRaw, follows, firstFrame_delimit, afterFrame_delimit, joinedRaw_eq he hr hz₁,
    joinedRaw_eq he hz₁ hz₂, joinedRaw_eq he hz₂ hz₃]

private theorem ordered_eq {N X : Bits} {n : ℕ} {xs : List ℕ}
    (hn : bitDecode N = some n) (hx : bitDecode X = some xs) :
    ordered N X = ascending id xs n := by
  refine all2_decode (Q := fun a b => decide (a < b)) hx (decode_shift hx hn) ?_
  intro a b i j hi hj
  simp only [Option.some.inj hi, Option.some.inj hj]

private theorem checkRaw_eq {x y : Bits} {i : IsomorphicSpanningTreeInstance} {c : Certificate}
    (hi : bitDecode x = some i) (hc : bitDecode y = some c) : checkRaw x y = check i c := by
  obtain ⟨n, E, m, T⟩ := i
  obtain ⟨xs, a, b⟩ := c
  obtain ⟨hn, hi⟩ := decode_pair_fields hi
  obtain ⟨he, hi⟩ := decode_pair_fields hi
  obtain ⟨hm, ht⟩ := decode_pair_fields hi
  obtain ⟨hx, hc⟩ := decode_pair_fields hc
  obtain ⟨ha, hb⟩ := decode_pair_fields hc
  simp only [checkRaw, check, gcCheck_eq hn he he, gcCheck_eq hm ht ht,
    frameCountEq_cons_nil ht, frameCountEq_decode hx, ordered_eq hn hx,
    fitsRaw_eq hn he hx ha, fitsRaw_eq hm ht hx hb, Option.some.inj hn, Option.some.inj hm]

/-! ### Polynomial time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyPair)

private theorem polyFits {N E X l : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hx : IsPolyTime X) (hl : IsPolyTime l) :
    IsPolyTime fun s => fitsRaw (N s) (E s) (X s) (l s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have a := g.comp f
  have b := (g.comp g).comp f
  have c := (g.comp g).comp g
  have hslot : IsPolyTime fun s => onLeg (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNatEq f a) (polyNatEq f b)) (polyNatEq f c)
  have hcover : IsPolyTime fun s => coversRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq g (f.comp f)) (polyAnyF hslot g (f.comp g))
  have hedge : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (f.comp f) a) (polyNatEq (f.comp g) (g.comp g)))
      (combine Bool.and (polyNatEq (f.comp f) (g.comp g)) (polyNatEq (f.comp g) a))
  have hlegs : IsPolyTime fun s => followsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (polyAnyF hedge (polyPack (f.comp f) a) (f.comp g))
      (polyAnyF hedge (polyPack a b) (f.comp g))) (polyAnyF hedge (polyPack b c) (f.comp g))
  have hL := hl.comp g
  have hcount := polyFrameCountEq hn (polyPack (polyConst []) (polyAppend (polyAppend hL hL) hL))
  exact combine Bool.and (combine Bool.and hcount (polyAllF hcover hl hx))
    (polyAllF hlegs (polyPack (hl.comp f) he) hL)

private theorem polyCheck {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => checkRaw (x s) (y s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hn := hx.comp f
  have he := (hx.comp g).comp f
  have hm := ((hx.comp g).comp g).comp f
  have ht := ((hx.comp g).comp g).comp g
  have hxs := hy.comp f
  have hgc {N E : Bits → Bits} (hN : IsPolyTime N) (hE : IsPolyTime E) :
      IsPolyTime fun s => gcCheck (gcInst (N s) (E s)) (E s) :=
    (polyPair (polyAppend (polyAppend (hN.comp polyDelimit) (hE.comp polyDelimit)) hN) hE).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hs := combine Bool.and (combine Bool.and (polyNatEq hn hm) (hgc hn he)) (hgc hm ht)
  have hc := combine Bool.and hs (polyFrameCountEq hm (polyPack (polyConst []) ht))
  have ho := polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b))
    (polyNatLt (g.comp f) (g.comp g)) (polyConst []) hxs
    (polyAppend (hxs.comp g) (hn.comp polyDelimit))
  have hr := combine Bool.and (combine Bool.and hc (polyFrameCountEq hn hxs)) ho
  exact combine Bool.and (combine Bool.and hr (polyFits hn he hxs ((hy.comp g).comp f)))
    (polyFits hm ht hxs ((hy.comp g).comp g))

private theorem polyVerify : IsPolyTime verify := by
  have hE := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hI : PolyDecodable IsomorphicSpanningTreeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hE (polyDecodable_prod
      polyDecodable_nat hE))
  have hL : PolyDecodable Layout := polyDecodable_prod polyDecodable_nat (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hC : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod hL hL)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hy := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (hI _ hx) (hC _ hy))
    (polyCheck hx hy)) ?_
  rintro ⟨x, y⟩
  rw [show bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y from rfl]
  simp only [verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

/-- **ISOMORPHIC SPANNING TREE belongs to NP for 3-stars.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem isomorphicSpanningTreeThreeStar_mem_NP :
    isomorphicSpanningTreeThreeStarDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 50 * (Polynomial.X + Polynomial.C 2) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hi : bitDecode (α := IsomorphicSpanningTreeInstance) x with
  | none => simp [isomorphicSpanningTreeThreeStarDec, verify, hi]
  | some i =>
    simp only [isomorphicSpanningTreeThreeStarDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hi hw hf
      exact ⟨bitEncode c, by simpa using hl, by
        simp [verify, hi, bitDecode_bitEncode, checkRaw_eq hi (bitDecode_bitEncode c), hc]⟩
    · rintro ⟨y, -, h⟩
      cases hy : bitDecode (α := Certificate) y with
      | none => simp [verify, hy] at h
      | some c =>
        apply check_sound (c := c)
        simpa [verify, hi, hy, checkRaw_eq hi hy] using h

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar
