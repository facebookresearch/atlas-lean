/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ConnectedTransitiveSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Sort

/-!
# CONNECTED TRANSITIVE SUBGRAPH belongs to NP

The witness lists the input arcs in strict lexicographic order, the retained arcs in the same
order, and the vertices in increasing order with a rank for each. The first list certifies that
the input has no repeated arc, even when different bit strings decode to the same endpoint.
For each composable pair of retained arcs the verifier looks for the shortcut. Every nonzero
vertex must have a neighbour of lower rank in the underlying undirected graph. Distances from
zero supply such ranks, and connectivity bounds the number of vertices by twice the number of
input arcs plus one, even though the vertex count is binary.

`Reads` and `Checks` compose the frame loops on the original encodings. In particular, strict
order is checked by pairing each frame with its successor, not by sorting on the machine.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory TransitiveSubgraph
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open DecodedInputTests

private abbrev Row := ℕ × ℕ
private abbrev Rows := List Row
private abbrev Cert := Rows × Rows × Rows
private abbrev Input := TransitiveSubgraphInstance × Cert

/-- The final row bounds the keys and lets the machine compare adjacent frames in lockstep. -/
private def ordered {δ : Type} [LinearOrder δ] (key : Row → δ) (l : Rows) (n : ℕ) : Prop :=
  ((l ++ [(n, 0)]).map key).Pairwise (· < ·)

private theorem ordered_iff {δ : Type} [LinearOrder δ] {key : Row → δ} {l : Rows} {n : ℕ} :
    ordered key l n ↔ l.Pairwise (fun a b => key a < key b) ∧ ∀ a ∈ l, key a < key (n, 0) := by
  rw [ordered, List.pairwise_map, List.pairwise_append]
  simp only [List.pairwise_singleton, true_and, List.mem_singleton, forall_eq]

/-- `s` certifies distinctness of the input, `f` lists the subgraph, `r` certifies connectivity. -/
private def accepts (q : Input) : Prop :=
  let n := q.1.1
  let e := q.1.2.1
  let k := q.1.2.2
  let s := q.2.1
  let f := q.2.2.1
  let r := q.2.2.2
  (∀ a ∈ e, a.1 < n ∧ a.2 < n ∧ a.1 ≠ a.2) ∧
  0 < k ∧ ordered toLex s n ∧ s.length = e.length ∧ (∀ a ∈ s, a ∈ e) ∧
  ordered toLex f n ∧ (∀ a ∈ f, a ∈ e) ∧ k ≤ f.length ∧
  (∀ a ∈ f, ∀ b ∈ f, a.2 ≠ b.1 ∨ (a.1, b.2) ∈ f) ∧
  r.length = n ∧ ordered Prod.fst r n ∧
  ∀ a ∈ r, a.1 = 0 ∨ ∃ b ∈ r, b.2 < a.2 ∧ ((a.1, b.1) ∈ f ∨ (b.1, a.1) ∈ f)

/-! ### Decoded predicates implemented by polynomial-time operations on raw frames -/

section Frames

variable {α : Type} [BitstringEncoding α]

/-- Shift by one frame after adjoining the upper bound. This works also on the empty list. -/
private theorem Reads.shift {l : α → Rows} {n : α → ℕ} (hl : Reads l) (hn : Reads n) :
    Reads (fun x => (l x ++ [(n x, 0)]).tail) := by
  obtain ⟨a, ha, h⟩ := hl
  obtain ⟨b, hb, k⟩ := hn.pair (Reads.const (0 : ℕ))
  refine ⟨_, (polyAppend ha (hb.comp polyDelimit)).comp polyAfterFrame, ?_⟩
  intro u x hu
  have hx := h hu
  change (undelimitBlocks (a u)).bind (List.mapM bitDecode) = some (l x) at hx
  obtain ⟨ps, hps, hmap⟩ := Option.bind_eq_some_iff.mp hx
  have hraw : a u ++ delimit (b u) = ((ps ++ [b u]).map delimit).flatten := by
    simp [blocks_decode_sound hps]
  have ht (ws : List (List Bool)) :
      afterFrame (ws.map delimit).flatten = (ws.tail.map delimit).flatten := by cases ws <;> simp
  change (undelimitBlocks (afterFrame (a u ++ delimit (b u)))).bind (List.mapM bitDecode) = _
  rw [hraw, ht, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂]
  simp only [← List.drop_one]
  exact List.forall₂_drop 1 (List.rel_append (List.mapM_eq_some_iff_forall₂.mp hmap)
    (.cons (k hu) .nil))

private theorem Checks.order {δ : Type} [LinearOrder δ] (key : Row → δ)
    {l : α → Rows} {n : α → ℕ} (hl : Reads l) (hn : Reads n)
    (ht : Checks (fun a : Row × Row => key a.1 < key a.2)) :
    Checks (fun x => ordered key (l x) (n x)) := by
  classical
  obtain ⟨_, hb, k⟩ := Reads.shift hl hn
  obtain ⟨_, ha, h⟩ := hl
  obtain ⟨g, hg, t⟩ := Decoded.Tests.pair ht
  let test := fun (_ u v : List Bool) => g (delimit u ++ v)
  have hp := (polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)).comp hg
  refine ⟨_, polyAll2 (P := test) hp (PolyTime.const []) ha hb, ?_⟩
  intro u x hu
  rw [all2_decode (Q := fun a b => decide (key a < key b)) (h hu) (k hu) (fun _ _ _ _ hv hw =>
    Bool.eq_iff_iff.mpr ((t hv hw).trans decide_eq_true_iff.symm))]
  simp only [ordered, ← List.isChain_iff_pairwise, List.isChain_map]
  simp only [List.isChain_iff_forall₂, List.dropLast_concat]
  simp [List.forall₂_iff_zip, Prod.forall]

end Frames

private theorem tests_accepts : Checks accepts := by
  have x := Reads.self (α := Input)
  have n := x.fst.fst
  have e := x.fst.snd.fst
  have k := x.fst.snd.snd
  have s := x.snd.fst
  have f := x.snd.snd.fst
  have r := x.snd.snd.snd
  have u := (Reads.self (α := Row × Row)).fst
  have v := (Reads.self (α := Row × Row)).snd
  have first := Checks.lt u.fst v.fst
  have lex : Checks (fun q : Row × Row => toLex q.1 < toLex q.2) := by
    simpa only [Prod.Lex.toLex_lt_toLex] using
      first.or ((Checks.eq u.fst v.fst).and (Checks.lt u.snd v.snd))
  have a := (Reads.self (α := Input × Row)).snd
  have b := (Reads.self (α := (Input × Row) × Row)).snd
  unfold accepts
  apply Checks.and
  · apply Checks.all e
    exact (Checks.lt a.fst n.lift).and ((Checks.lt a.snd n.lift).and (Checks.eq a.fst a.snd).not)
  apply Checks.and (Checks.lt (Reads.const 0) k)
  apply Checks.and (Checks.order toLex s n lex)
  apply Checks.and (Checks.lengthEq s (Decoded.Readable.len e))
  apply Checks.and
  · apply Checks.all s
    exact Checks.edge e.lift a.fst a.snd
  apply Checks.and (Checks.order toLex f n lex)
  apply Checks.and
  · apply Checks.all f
    exact Checks.edge e.lift a.fst a.snd
  apply Checks.and (Decoded.Test.le k (Decoded.Readable.len f))
  apply Checks.and
  · apply Checks.all f
    apply Checks.all f.lift
    exact (Checks.eq a.snd.lift b.fst).not.or (Checks.edge f.lift.lift a.fst.lift b.snd)
  apply Checks.and (Checks.lengthEq r n)
  apply Checks.and (Checks.order Prod.fst r n first)
  apply Checks.all r
  apply Checks.or (Checks.eq a.fst (Reads.const 0))
  apply Checks.any r.lift
  exact (Checks.lt b.snd a.snd.lift).and ((Checks.edge f.lift.lift a.fst.lift b.fst).or
    (Checks.edge f.lift.lift b.fst a.fst.lift))

/-! ### From rows to a subdigraph -/

/-- Forget the endpoint bounds without identifying any two arcs. -/
private def arcs {n : ℕ} (H : Digraph (Fin n)) : Set Row :=
  (fun p : Fin n × Fin n => (p.1.val, p.2.val)) '' {p | H.Adj p.1 p.2}

private theorem arcs_card {n : ℕ} (H : Digraph (Fin n)) :
    (arcs H).ncard = {p : Fin n × Fin n | H.Adj p.1 p.2}.ncard := by
  apply Set.ncard_image_of_injective
  exact fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem arcs_mem {n : ℕ} {H : Digraph (Fin n)} {v w : Fin n} :
    (v.val, w.val) ∈ arcs H ↔ H.Adj v w := by
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    have ha : a = v := Fin.ext (congrArg Prod.fst he)
    have hb : b = w := Fin.ext (congrArg Prod.snd he)
    subst a b
    exact hab
  · exact fun h => ⟨(v, w), h, rfl⟩

private theorem distinct {l : Rows} {n : ℕ} (h : ordered toLex l n) : l.Nodup :=
  (ordered_iff.mp h).1.imp fun hlt he => (ne_of_lt hlt) (congrArg toLex he)

/-- The ranks cover all vertices. Descent in the ranks then reaches the root from every vertex. -/
private theorem connected_of_ranks {n : ℕ} {f r : Rows} (hn : 0 < n)
    (hloop : ∀ a ∈ f, a.1 ≠ a.2) (hlen : r.length = n) (hord : ordered Prod.fst r n)
    (hstep : ∀ a ∈ r, a.1 = 0 ∨ ∃ b ∈ r, b.2 < a.2 ∧ ((a.1, b.1) ∈ f ∨ (b.1, a.1) ∈ f)) :
    (Graph (n, f, 0)).toSimpleGraphInclusive.Connected := by
  let G : SimpleGraph (Fin n) := (Graph (n, f, 0)).toSimpleGraphInclusive
  let root : Fin n := ⟨0, hn⟩
  obtain ⟨hp, hb⟩ := ordered_iff.mp hord
  have hnd : (r.map Prod.fst).Nodup := List.pairwise_map.mpr (hp.imp ne_of_lt)
  have hsub : r.map Prod.fst ⊆ List.range n := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (hb a ha)
  have hperm := (hnd.subperm hsub).perm_of_length_le (by simp [hlen])
  have descend (d : ℕ) : ∀ a ∈ r, a.2 = d → ∀ v : Fin n, v.val = a.1 → G.Reachable v root := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a ha hd v hv
      rcases hstep a ha with h | ⟨b, hb', hlt, he⟩
      · have : v = root := Fin.ext (hv.trans h)
        rw [this]
      let w : Fin n := ⟨b.1, hb b hb'⟩
      have hadj : G.Adj v w := by
        change (SimpleGraph.fromRel (Graph (n, f, 0)).Adj).Adj v w
        rw [SimpleGraph.fromRel_adj]
        have hne : a.1 ≠ b.1 := he.elim (fun h => hloop _ h) (fun h => (hloop _ h).symm)
        refine ⟨fun eq => hne (hv.symm.trans (congrArg Fin.val eq)), ?_⟩
        change (v.val, b.1) ∈ f ∨ (b.1, v.val) ∈ f
        rwa [hv]
      exact hadj.reachable.trans (ih b.2 (hlt.trans_eq hd) b hb' rfl w rfl)
  have reach (v : Fin n) : G.Reachable v root := by
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (hperm.mem_iff.mpr (List.mem_range.mpr v.isLt))
    exact descend a.2 a ha rfl v he.symm
  let : Nonempty (Fin n) := ⟨root⟩
  exact ⟨fun v w => (reach v).trans (reach w).symm⟩

private theorem sound {i : TransitiveSubgraphInstance} {c : Cert} (h : accepts (i, c)) :
    WellFormed i ∧ ConnectedTransitiveSubgraphFeasible i := by
  obtain ⟨n, e, k⟩ := i
  obtain ⟨s, f, r⟩ := c
  obtain ⟨hb, hk, hs, hlen, hse, hf, hfe, hkf, ht, hr, ho, hstep⟩ := h
  have hnd := ((distinct hs).subperm (show s ⊆ e from fun _ ha => hse _ ha)).perm_of_length_le
    hlen.ge
  have hfle := ((distinct hf).subperm (show f ⊆ e from fun _ ha => hfe _ ha)).length_le
  have hke := hkf.trans hfle
  have hn : 0 < n := by
    have he := List.length_pos_iff.mp (hk.trans_le hke)
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil e he
    exact Nat.zero_lt_of_lt (hb a ha).1
  let H := Graph (n, f, 0)
  have harcs : arcs H = (f.toFinset : Set Row) := by
    ext a
    rw [Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨b, h, rfl⟩
      exact h
    · intro ha
      obtain ⟨h₁, h₂, -⟩ := hb _ (hfe _ ha)
      exact ⟨(⟨a.1, h₁⟩, ⟨a.2, h₂⟩), ha, rfl⟩
  refine ⟨⟨⟨hnd.nodup (distinct hs), hb⟩, hk, hke⟩, H, fun _ _ h => hfe _ h, ?_, ?_,
    connected_of_ranks hn (fun a ha => (hb a (hfe a ha)).2.2) hr ho hstep⟩
  · rw [← arcs_card, harcs, Set.ncard_coe_finset, List.toFinset_card_of_nodup (distinct hf)]
    exact hkf
  · exact ⟨fun a b d hab hbd => (ht (a.val, b.val) hab (b.val, d.val) hbd).resolve_left
      (not_not.mpr rfl)⟩

/-! ### Constructing a short certificate -/

private theorem sorted_rows {n : ℕ} (s : Finset Row) (h : ∀ a ∈ s, a.1 < n) :
    ∃ l : Rows, ordered toLex l n ∧ l.length = s.card ∧ ∀ a, a ∈ l ↔ a ∈ s := by
  let t := s.image toLex
  let l := (t.sort (· ≤ ·)).map ofLex
  have hm (a : Row) : a ∈ l ↔ a ∈ s := by
    simp only [l, t, List.mem_map, Finset.mem_sort, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact hb
    · exact fun ha => ⟨toLex a, ⟨a, ha, rfl⟩, rfl⟩
  refine ⟨l, ordered_iff.mpr ⟨?_, fun a ha => Prod.Lex.toLex_lt_toLex.mpr
    (Or.inl (h a ((hm a).mp ha)))⟩, ?_, hm⟩
  · exact List.pairwise_map.mpr t.sortedLT_sort.pairwise
  · simp [l, t, Finset.card_image_of_injective _ toLex.injective]

/-- Ranks are actual distances, so each has value less than the number of vertices. Each nonroot
vertex is incident to an input arc, which also bounds the number of rows in the table. -/
private theorem rank_table {n : ℕ} {f : Rows} (hn : 0 < n) {H : Digraph (Fin n)}
    (hc : H.toSimpleGraphInclusive.Connected) (hm : ∀ a, a ∈ f ↔ a ∈ arcs H) :
    n ≤ 2 * f.length + 1 ∧ ∃ r : Rows, r.length = n ∧ ordered Prod.fst r n ∧
      (∀ a ∈ r, a.1 < n ∧ a.2 < n) ∧
      ∀ a ∈ r, a.1 = 0 ∨ ∃ b ∈ r, b.2 < a.2 ∧ ((a.1, b.1) ∈ f ∨ (b.1, a.1) ∈ f) := by
  let root : Fin n := ⟨0, hn⟩
  let d := H.toSimpleGraphInclusive.dist root
  let row := fun v : Fin n => (v.val, d v)
  let r := (List.finRange n).map row
  have hr (v : Fin n) : row v ∈ r := List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
  have step (v : Fin n) (hv : v ≠ root) :
      ∃ w : Fin n, d w < d v ∧ ((v.val, w.val) ∈ f ∨ (w.val, v.val) ∈ f) := by
    obtain ⟨w, hw, hd⟩ := SimpleGraph.exists_parent hc hv
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hw
    exact ⟨w, Nat.lt_of_succ_le hd.le, by rw [hm, hm, arcs_mem, arcs_mem]; exact hw.2⟩
  constructor
  · have hsub : List.range n ⊆ 0 :: (f.map Prod.fst ++ f.map Prod.snd) := by
      intro a ha
      let v : Fin n := ⟨a, List.mem_range.mp ha⟩
      by_cases hv : v = root
      · exact List.mem_cons.mpr (.inl (congrArg Fin.val hv))
      obtain ⟨w, -, h⟩ := step v hv
      apply List.mem_cons_of_mem
      rw [List.mem_append]
      exact h.imp (fun h => List.mem_map.mpr ⟨_, h, rfl⟩) (fun h => List.mem_map.mpr ⟨_, h, rfl⟩)
    have := (List.nodup_range.subperm hsub).length_le
    simp only [List.length_range, List.length_cons, List.length_append, List.length_map] at this
    omega
  refine ⟨r, by simp [r], ordered_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · exact List.pairwise_map.mpr (List.sortedLT_finRange n).pairwise
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨p, hp, hd⟩ := hc.exists_path_of_dist root v
    refine ⟨v.isLt, ?_⟩
    change H.toSimpleGraphInclusive.dist root v < n
    simpa [hd] using hp.length_lt
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    by_cases hv : v = root
    · exact .inl (congrArg Fin.val hv)
    obtain ⟨w, hw⟩ := step v hv
    exact .inr ⟨row w, hr w, hw⟩

private theorem short_rows {m : ℕ} {l : Rows} (hl : l.length ≤ 2 * m + 1)
    (hb : ∀ a ∈ l, a.1 < 2 * m + 1 ∧ a.2 < 2 * m + 1) :
    (bitEncode l).length ≤ (2 * m + 1) * (12 * m + 9) := by
  rw [show 12 * m + 9 = 2 * (6 * m + 4) + 1 by omega]
  refine Decoded.list_bound (a := 6 * m + 4) hl fun a ha => ?_
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  have := hb a ha
  have h₁ := Cslib.Complexity.PolyTimeKit.size_le_self a.1
  have h₂ := Cslib.Complexity.PolyTimeKit.size_le_self a.2
  omega

private theorem complete {x : List Bool} {i : TransitiveSubgraphInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : ConnectedTransitiveSubgraphFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ 128 * (x.length + 1) ^ 2 ∧ accepts (i, c) := by
  classical
  obtain ⟨n, e, k⟩ := i
  obtain ⟨⟨hnd, hb⟩, hk, -⟩ := hw
  obtain ⟨H, hH, hcard, ht, hc⟩ := hf
  dsimp only at hnd hb hk H hH hcard ht hc
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr hc.nonempty
  have he : e.length ≤ x.length := decoded_middle_list_length_le hx
  have hsub : ∀ a ∈ arcs H, a ∈ e := by
    rintro _ ⟨_, ha, rfl⟩
    exact hH ha
  have fin : (arcs H).Finite := (Set.toFinite {p : Fin n × Fin n | H.Adj p.1 p.2}).image _
  obtain ⟨f, of', lf, mf⟩ := sorted_rows (n := n) fin.toFinset fun a ha =>
    (hb a (hsub a (fin.mem_toFinset.mp ha))).1
  simp only [Set.Finite.mem_toFinset] at mf
  have hfe : f ⊆ e := fun a ha => hsub a ((mf a).mp ha)
  have fle := ((distinct of').subperm hfe).length_le
  have hfk : k ≤ f.length := by
    rw [lf, ← Set.ncard_eq_toFinset_card _ fin, arcs_card]
    exact hcard
  obtain ⟨s, os, ls, ms⟩ := sorted_rows (n := n) e.toFinset fun a ha =>
    (hb a (List.mem_toFinset.mp ha)).1
  rw [List.toFinset_card_of_nodup hnd] at ls
  simp only [List.mem_toFinset] at ms
  obtain ⟨hnf, r, lr, hr, br, step⟩ := rank_table hn hc mf
  have hn' : n ≤ 2 * x.length + 1 := by omega
  have bounded (a : Row) (ha : a ∈ e) : a.1 < 2 * x.length + 1 ∧ a.2 < 2 * x.length + 1 :=
    ⟨(hb a ha).1.trans_le hn', (hb a ha).2.1.trans_le hn'⟩
  refine ⟨(s, f, r), ?_, hb, hk, os, ls, fun a ha => (ms a).mp ha, of', fun _ ha => hfe ha,
    hfk, ?_, lr, hr, step⟩
  · have hs := short_rows (m := x.length) (l := s) (by omega) fun a ha => bounded a ((ms a).mp ha)
    have hf' := short_rows (m := x.length) (l := f) (by omega) fun a ha => bounded a (hfe ha)
    have hr' := short_rows (m := x.length) (l := r) (by omega) fun a ha =>
      ⟨(br a ha).1.trans_le hn', (br a ha).2.trans_le hn'⟩
    change (delimit (bitEncode s) ++ (delimit (bitEncode f) ++ bitEncode r)).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith
  · intro a ha b hb'
    by_cases h : a.2 = b.1
    · right
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := (mf a).mp ha
      obtain ⟨⟨w, z⟩, hwz, rfl⟩ := (mf b).mp hb'
      have : v = w := Fin.ext h
      subst w
      exact (mf _).mpr ⟨(u, z), ht.trans u v z huv hwz, rfl⟩
    · exact .inl h

/-- **CONNECTED TRANSITIVE SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem connectedTransitiveSubgraph_mem_NP :
    connectedTransitiveSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod rows polyDecodable_nat)
  have cert := polyDecodable_prod rows (polyDecodable_prod rows rows)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ ConnectedTransitiveSubgraphFeasible i)
    (check := fun i c => accepts (i, c)) inst cert (Polynomial.C 128 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) tests_accepts (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := TransitiveSubgraphInstance) x <;>
      simp [connectedTransitiveSubgraphDec, hx]
  · obtain ⟨c, hl, hc⟩ := complete hx hg.1 hg.2
    exact ⟨c, hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph
